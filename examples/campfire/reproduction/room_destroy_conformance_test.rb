require "test_helper"
# fmspec のリポジトリの場所。環境変数 FMSPEC_DIR で指定する（native extension をビルド済みであること）。
FMSPEC_DIR = ENV.fetch("FMSPEC_DIR") { File.expand_path("~/git/fmspec") }
$LOAD_PATH.unshift File.join(FMSPEC_DIR, "lib"), File.join(FMSPEC_DIR, "fmspec-rails/lib")
require "fmspec/rails"
require File.join(FMSPEC_DIR, "examples/campfire/room_destroy")

# 仕様 examples/campfire/room_destroy.rb（変種 :campfire）と、Campfire の実装との適合性検査。
# fmspec-rails の補助（records: :all、defer_callback、名前、既定のインスタンスの文脈）を使う。
class RoomDestroyConformanceTest < ActiveSupport::TestCase
  self.use_transactional_tests = false
  self.fixture_table_names = [] if respond_to?(:fixture_table_names=)

  EMAILS = %w[u0@example.com u1@example.com u2@example.com].freeze

  def build_binding
    Fmspec::Rails.bind(@spec, records: :all, isolation: :deletion, time: false) do
      setup do |c|
        u0, u1 = EMAILS.first(2).each_with_index.map do |email, i|
          c.name(i, User.create!(name: email, email_address: email, password: "secret123456"))
        end
        room = Rooms::Closed.create_for({ name: "Room", creator: u0 }, users: [ u0, u1 ])
        room.messages.create!(creator: u0, body: "hello", client_message_id: "m0")
        c[:room_id] = room.id
      end

      # ルームの破棄を要求する（RoomsController#destroy）。古い読みは、リクエストの始めに読んだルーム。
      process :destroy do
        step(:read) { |i| i[:stale] = Room.find(i.context[:room_id]) }
        step(:txn) { |i| i[:stale].destroy_later }
        step(:enqueue) { |_i| }
        crash { |_i| }
      end

      # 閉じたルームを開いたルームにする（Rooms::OpensController#update）。
      # after_save_commit のコールバックの本体は、次のステップまで遅らせる。
      process :open_room do
        step(:load) { |i| i[:room] = User.find_by!(email_address: EMAILS[0]).rooms.find(i.context[:room_id]) }
        step(:set_kind) do |i|
          i[:room] = i[:room].becomes!(Rooms::Open)
          i[:grant] = Fmspec::Rails.defer_callback(i[:room], :grant_access_to_all_users)
          i[:room].save!
        end
        step(:grant_all) { |i| i[:grant].release }
      end

      # アカウントにユーザーが加わる（User.create! と after_create_commit）。コールバックの本体は、次のステップまで遅らせる。
      process :join do
        step(:create) do |i|
          i[:user] = User.new(name: "U2", email_address: EMAILS[2], password: "secret123456")
          i[:grant] = Fmspec::Rails.defer_callback(i[:user], :grant_membership_to_open_rooms)
          i[:user].save!
          i.context.name(2, i[:user])
        end
        step(:grant) { |i| i[:grant].release }
      end

      # 破棄のジョブ（Room::DestroyJob）。destroy_one_message_at_a_time の2つの部分。
      process :job do
        step(:wait) { |_i| }
        step(:delete_messages) { |i| Message.where(room_id: i.context[:room_id]).find_each(&:destroy) }
        step(:delete_room) { |i| Room.find_by(id: i.context[:room_id])&.destroy }
        crash { |_i| }
      end

      observe(:kind) do |c|
        room = Room.find_by(id: c[:room_id])
        c[:kind] = room.open? ? :open : :closed if room
        c[:kind]
      end
      observe(:members) { |c| c.labels(User, Membership.where(room_id: c[:room_id]).pluck(:user_id)) }
      observe(:joined) { |_c| User.exists?(email_address: EMAILS[2]) }
      observe(:messages) { |c| Message.where(room_id: c[:room_id]).count }
      observe(:exists) { |c| Room.exists?(c[:room_id]) }
    end
  end

  test "the counterexample of the :campfire spec happens on the implementation too" do
    @spec = CampfireExamples::RoomDestroy.define(:campfire)
    result = @spec.test(build_binding, replay: @spec.check.trace)
    assert_equal :model_violation, result.status, result.to_s
  end

  test "random schedules agree with the :campfire spec" do
    @spec = CampfireExamples::RoomDestroy.define(:campfire)
    statuses = Hash.new(0)
    reports = []
    20.times do
      result = @spec.test(build_binding, cases: 20, steps: 12)
      statuses[result.status] += 1
      reports << result.to_s if result.status == :conformance_failure
    end
    assert_equal 0, statuses[:conformance_failure], reports.first.to_s
  end
end
