require "test_helper"
# fmspec のリポジトリの場所。`FMSPEC_DIR` で指定する（native extension をビルド済みであること）。
FMSPEC_DIR = ENV.fetch("FMSPEC_DIR") { File.expand_path("~/git/fmspec") }
$LOAD_PATH.unshift File.join(FMSPEC_DIR, "lib"), File.join(FMSPEC_DIR, "fmspec-rails/lib")
require "fmspec/rails"
require File.join(FMSPEC_DIR, "examples/campfire/room_destroy")

# 仕様 examples/campfire/room_destroy.rb（変種 :campfire）と、Campfire の実装との適合性検査。
class RoomDestroyConformanceTest < ActiveSupport::TestCase
  self.use_transactional_tests = false
  self.fixture_table_names = [] if respond_to?(:fixture_table_names=)

  EMAILS = %w[u0@example.com u1@example.com u2@example.com].freeze

  # フィクスチャの行を、外部キーを無視してすべて消す。
  def clear_tables
    connection = ActiveRecord::Base.connection
    connection.disable_referential_integrity do
      (connection.tables - %w[schema_migrations ar_internal_metadata]).each { |t| connection.execute("delete from #{connection.quote_table_name(t)}") }
    end
  end

  def build_binding
    clear_tables
    Fmspec::Rails.bind(@spec, records: [ User, Room, Message, Membership, Search, Ban, Push::Subscription, Session, Boost ],
                              isolation: :deletion, time: false) do
      setup do |c|
        u0 = User.create!(name: "U0", email_address: EMAILS[0], password: "secret123456")
        u1 = User.create!(name: "U1", email_address: EMAILS[1], password: "secret123456")
        room = Rooms::Closed.create_for({ name: "Room", creator: u0 }, users: [ u0, u1 ])
        room.messages.create!(creator: u0, body: "hello", client_message_id: "m0")
        c[:room_id] = room.id
        c[:kind] = :closed
      end

      # ルームの破棄を要求する（RoomsController#destroy）。古い読みは、リクエストの始めに読んだルーム。
      process :destroy do
        setup { |c, _id| { c: c } }
        step(:read) { |i| i[:stale] = Room.find(i[:c][:room_id]) }
        step(:txn) { |i| i[:stale].destroy_later }
        step(:enqueue) { |_i| }
        crash { |_i| }
      end

      # 閉じたルームを開いたルームにする（Rooms::OpensController#update）。
      # after_save_commit のコールバックの本体は、次のステップまで遅らせる。
      process :open_room do
        setup { |c, _id| { c: c } }
        step(:load) { |i| i[:room] = User.find_by!(email_address: EMAILS[0]).rooms.find(i[:c][:room_id]) }
        step(:set_kind) do |i|
          room = i[:room].becomes!(Rooms::Open)
          room.define_singleton_method(:grant_access_to_all_users) { }
          room.save!
          i[:room] = room
        end
        step(:grant_all) { |i| Rooms::Open.instance_method(:grant_access_to_all_users).bind_call(i[:room]) }
      end

      # アカウントにユーザーが加わる（User.create! と after_create_commit）。コールバックの本体は、次のステップまで遅らせる。
      process :join do
        setup { |c, _id| { c: c } }
        step(:create) do |i|
          user = User.new(name: "U2", email_address: EMAILS[2], password: "secret123456")
          user.define_singleton_method(:grant_membership_to_open_rooms) { }
          user.save!
          i[:user] = user
        end
        step(:grant) { |i| User.instance_method(:grant_membership_to_open_rooms).bind_call(i[:user]) }
      end

      # 破棄のジョブ（Room::DestroyJob）。destroy_one_message_at_a_time の2つの部分。
      process :job do
        setup { |c, _id| { c: c } }
        step(:wait) { |_i| }
        step(:delete_messages) { |i| Message.where(room_id: i[:c][:room_id]).find_each(&:destroy) }
        step(:delete_room) { |i| Room.find_by(id: i[:c][:room_id])&.destroy }
        crash { |_i| }
      end

      observe(:kind) do |c|
        ActiveRecord::Base.uncached do
        room = Room.find_by(id: c[:room_id])
        c[:kind] = room.open? ? :open : :closed if room
        c[:kind]
        end
      end
      observe(:members) do |c|
        ActiveRecord::Base.uncached do
        ids = Membership.where(room_id: c[:room_id]).pluck(:user_id)
        User.where(id: ids).pluck(:email_address).map { |e| EMAILS.index(e) }.to_set
        end
      end
      observe(:joined) { |_c| ActiveRecord::Base.uncached { User.exists?(email_address: EMAILS[2]) } }
      observe(:messages) { |c| ActiveRecord::Base.uncached { Message.where(room_id: c[:room_id]).count } }
      observe(:exists) { |c| ActiveRecord::Base.uncached { Room.exists?(c[:room_id]) } }
    end
  end

  test "the counterexample of the :campfire spec happens on the implementation too" do
    @spec = CampfireExamples::RoomDestroy.define(:campfire)
    trace = @spec.check.trace
    result = @spec.test(build_binding, replay: trace)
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
