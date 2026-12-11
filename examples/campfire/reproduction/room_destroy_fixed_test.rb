require "test_helper"
# fmspec のリポジトリの場所。環境変数 FMSPEC_DIR で指定する（native extension をビルド済みであること）。
FMSPEC_DIR = ENV.fetch("FMSPEC_DIR") { File.expand_path("~/git/fmspec") }
$LOAD_PATH.unshift File.join(FMSPEC_DIR, "lib"), File.join(FMSPEC_DIR, "fmspec-rails/lib")
require "fmspec/rails"
require File.join(FMSPEC_DIR, "examples/campfire/room_destroy")

# 仕様 :fixed と、修正を当てた Campfire（examples/campfire/fix/room_destroy.patch）との適合性検査。
# 修正前の Campfire では、ステップ2（destroy[0].txn）の観測で :conformance_failure になる。
# fmspec-rails の補助（defer_callback、records: :all、名前、既定のインスタンスの文脈）を使う。
class RoomDestroyFixedTest < ActiveSupport::TestCase
  self.use_transactional_tests = false
  self.fixture_table_names = [] if respond_to?(:fixture_table_names=)

  EMAILS = %w[u0@example.com u1@example.com u2@example.com].freeze

  def build_binding
    Fmspec::Rails.bind(@spec, records: :all, isolation: :deletion, time: false) do
      setup do |c|
        u0, u1 = EMAILS.first(2).each_with_index.map { |e, i| c.name(i, User.create!(name: e, email_address: e, password: "secret123456")) }
        room = Rooms::Closed.create_for({ name: "Room", creator: u0 }, users: [ u0, u1 ])
        room.messages.create!(creator: u0, body: "hello", client_message_id: "m0")
        c[:room_id] = room.id
        c[:loaded] = Room.find(room.id) # リクエストの始めに読んだルーム。破棄の要求は、これを使う
      end

      process :destroy do
        step(:txn) { |i| i.context[:loaded].destroy_later }
        step(:enqueue) { |_i| }
        crash { |_i| }
      end

      process :open_room do
        step(:convert) do |i|
          room = Room.find(i.context[:room_id]).becomes!(Rooms::Open)
          user = User.find_by!(email_address: EMAILS[0])
          room.respond_to?(:open_by) ? room.open_by(user) : room.save! # 修正前の実装は、保存だけ（コントローラの update!）
        end
      end

      process :join do
        step(:create) do |i|
          i[:user] = User.new(name: "U2", email_address: EMAILS[2], password: "secret123456")
          i[:grant] = Fmspec::Rails.defer_callback(i[:user], :grant_membership_to_open_rooms)
          i[:user].save!
          i.context.name(2, i[:user])
        end
        step(:grant) { |i| i[:grant].release }
      end

      process :job do
        step(:wait) { |_i| }
        step(:delete_messages) { |i| Message.where(room_id: i.context[:room_id]).find_each(&:destroy) }
        step(:delete_room) { |i| Room.find_by(id: i.context[:room_id])&.destroy }
        crash { |_i| }
      end

      observe(:kind) { |c| (c[:kind] = Room.find_by(id: c[:room_id])&.then { |r| r.open? ? :open : :closed } || c[:kind]) }
      observe(:members) do |c|
        c.labels(User, Membership.where(room_id: c[:room_id]).pluck(:user_id))
      end
      observe(:joined) { |_c| User.exists?(email_address: EMAILS[2]) }
      observe(:messages) { |c| Message.where(room_id: c[:room_id]).count }
      observe(:exists) { |c| Room.exists?(c[:room_id]) }
    end
  end

  test "random schedules against the :fixed spec" do
    @spec = CampfireExamples::RoomDestroy.define(:fixed)
    assert_predicate @spec.check, :verified?
    statuses = Hash.new(0)
    reports = []
    20.times do
      result = @spec.test(build_binding, cases: 20, steps: 12)
      statuses[result.status] += 1
      reports << result.to_s unless result.status == :passed
    end
    assert_equal({ passed: 20 }, statuses.to_h, reports.first.to_s)
  end
end
