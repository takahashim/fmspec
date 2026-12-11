require "test_helper"
# fmspec のリポジトリの場所。環境変数 FMSPEC_DIR で指定する（native extension をビルド済みであること）。
FMSPEC_DIR = ENV.fetch("FMSPEC_DIR") { File.expand_path("~/git/fmspec") } unless defined?(FMSPEC_DIR)
$LOAD_PATH.unshift File.join(FMSPEC_DIR, "lib"), File.join(FMSPEC_DIR, "fmspec-rails/lib")
require "fmspec/rails"
require File.join(FMSPEC_DIR, "examples/campfire/notify")

# 仕様 examples/campfire/notify.rb と、Campfire の通知の実装との適合性検査。
class NotifyConformanceTest < ActiveSupport::TestCase
  self.use_transactional_tests = false
  self.fixture_table_names = [] if respond_to?(:fixture_table_names=)

  # Web Push のプール（WebPush::Pool）の代わり。queue の呼び出しを記録する。
  class FakePool
    attr_reader :queued

    def initialize = @queued = []
    def queue(payload, subscriptions) = @queued << [ payload, subscriptions.pluck(:user_id) ]
    def shutdown = nil
    def invalid_subscription_handler = nil
  end

  def build_binding(involvement:, mentioned:)
    # bind のブロックは、Binding を self として評価するので、補助はラムダにして持ち込む。
    membership = ->(c) { Membership.find_by!(room_id: c[:room_id], user_id: c[:receiver_id]) }
    mention_for = lambda do |user|
      content = ApplicationController.render partial: "users/mention", locals: { user: user }
      "<action-text-attachment sgid=\"#{user.attachable_sgid}\" content-type=\"application/vnd.campfire.mention\" " \
        "content=\"#{content.gsub('"', '&quot;')}\"></action-text-attachment>"
    end
    Fmspec::Rails.bind(@spec, records: :all, isolation: :deletion, time: false) do
      setup do |c|
        sender = User.create!(name: "Sender", email_address: "sender@example.com", password: "secret123456")
        receiver = User.create!(name: "Receiver", email_address: "receiver@example.com", password: "secret123456")
        room = Rooms::Closed.create_for({ name: "Room", creator: sender }, users: [ sender, receiver ])
        room.memberships.find_by!(user: receiver).update!(involvement: involvement.to_s)
        Push::Subscription.new(user: receiver, endpoint: "https://fcm.googleapis.com/fcm/send/x", p256dh_key: "p", auth_key: "a")
                          .save!(validate: false)
        c[:original_pool] = Rails.configuration.x.web_push_pool
        c[:pool] = Rails.configuration.x.web_push_pool = FakePool.new
        c[:room_id] = room.id
        c[:sender_id] = sender.id
        c[:receiver_id] = receiver.id
        c[:mentioned] = mentioned
        c[:connected_at_post] = false
        c[:job_queued] = false
      end

      teardown { |c| Rails.configuration.x.web_push_pool = c[:original_pool] }

      command(:connect) { |c| membership.(c).present }
      command(:disconnect) { |c| membership.(c).disconnected }
      command(:toggle_ban) { |c| User.find(c[:receiver_id]).then { |u| u.update!(status: u.active? ? :banned : :active) } }

      # メッセージの作成。unread_memberships はここで決まり、ジョブを積む push_later は、コミットのあとのステップに遅らせる。
      process :post do
        step(:create) do |i|
          c = i.context
          room = Room.find(c[:room_id])
          i[:pushes_later] = []
          later = i[:pushes_later]
          room.define_singleton_method(:push_later) { |message| later << message }
          c[:connected_at_post] = membership.(c).connected?
          body = c[:mentioned] ? "Hey #{mention_for.(User.find(c[:receiver_id]))}" : "Hello"
          i[:room] = room
          room.messages.create!(creator: User.find(c[:sender_id]), body: body, client_message_id: "m0")
        end
        step(:enqueue) { |i| i[:pushes_later].each { |m| Room.instance_method(:push_later).bind_call(i[:room], m) } }
        crash { |_i| }
      end

      process :job do
        step(:run) { |i| i.context.perform_next_job }
      end

      observe(:involvement) { |c| membership.(c).involvement.to_sym }
      observe(:mentioned) { |c| c[:mentioned] }
      observe(:connected) { |c| membership.(c).connected? }
      observe(:subscribed) { |c| Push::Subscription.exists?(user_id: c[:receiver_id]) }
      observe(:active) { |c| User.find(c[:receiver_id]).active? }
      observe(:unread) { |c| membership.(c).unread? }
      observe(:pushes) { |c| [ c[:pool].queued.length, 2 ].min }
      observe(:posted) { |c| Message.exists?(room_id: c[:room_id]) }
      observe(:connected_at_post) { |c| c[:connected_at_post] }
      observe(:job_queued) do |c|
        c[:job_queued] = true if c.enqueued_jobs.any? { |j| j["job_class"] == "Room::PushMessageJob" }
        c[:job_queued]
      end
    end
  end

  test "the counterexample replays on the implementation" do
    @spec = CampfireExamples::Notify.define
    trace = @spec.check.trace
    initial = trace.initial
    result = @spec.test(build_binding(involvement: initial["involvement"].to_sym, mentioned: initial["mentioned"]),
                        replay: trace)
    assert_equal :model_violation, result.status, result.to_s
  end

  test "random schedules agree with the spec for every initial state" do
    @spec = CampfireExamples::Notify.define
    statuses = Hash.new(0)
    reports = []
    %i[invisible nothing mentions everything].product([ false, true ]).each do |involvement, mentioned|
      result = @spec.test(build_binding(involvement: involvement, mentioned: mentioned), cases: 20, steps: 10)
      statuses[result.status] += 1
      reports << "#{involvement}/#{mentioned}: #{result}" if result.status == :conformance_failure
    end
    assert_equal 0, statuses[:conformance_failure], reports.first.to_s
  end
end
