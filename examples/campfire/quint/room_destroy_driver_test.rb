require "test_helper"
require "json"

# Quint の MBT のトレース（ITF）を読んで、Campfire の実装を呼ぶドライバ。
# 仕様: scratchpad/quint/campfire.qnt。トレースは `quint run --mbt --out-itf` で作る。
class RoomDestroyDriverTest < ActiveSupport::TestCase
  self.use_transactional_tests = false
  self.fixture_table_names = [] if respond_to?(:fixture_table_names=)

  EMAILS = %w[u0@example.com u1@example.com u2@example.com].freeze
  TRACE = ENV.fetch("ITF_TRACE")

  # ITF の値を Ruby の値にする。
  def decode(v)
    case v
    when Hash
      if v.key?("#bigint") then v["#bigint"].to_i
      elsif v.key?("#set") then v["#set"].map { |x| decode(x) }.to_set
      elsif v.key?("tag") then v["tag"]
      else v.transform_values { |x| decode(x) }
      end
    else v
    end
  end

  def clear_tables
    connection = ActiveRecord::Base.connection
    connection.disable_referential_integrity do
      (connection.tables - %w[schema_migrations ar_internal_metadata]).each { |t| connection.execute("delete from #{connection.quote_table_name(t)}") }
    end
  end

  def observe
    ActiveRecord::Base.uncached do
      room = Room.find_by(id: @room_id)
      @kind = room.open? ? "Open" : "Closed" if room
      ids = Membership.where(room_id: @room_id).pluck(:user_id)
      {
        "kind" => @kind,
        "members" => User.where(id: ids).pluck(:email_address).map { |e| EMAILS.index(e) }.to_set,
        "joined" => User.exists?(email_address: EMAILS[2]),
        "messages" => Message.where(room_id: @room_id).count,
        "roomExists" => Room.exists?(@room_id)
      }
    end
  end

  def setup_room(kind)
    clear_tables
    u0 = User.create!(name: "U0", email_address: EMAILS[0], password: "secret123456")
    u1 = User.create!(name: "U1", email_address: EMAILS[1], password: "secret123456")
    klass = kind == "Open" ? Rooms::Open : Rooms::Closed
    room = klass.create_for({ name: "Room", creator: u0 }, users: [ u0, u1 ])
    room.messages.create!(creator: u0, body: "hello", client_message_id: "m0")
    @room_id = room.id
    @kind = kind
  end

  def perform(action, picks)
    case action
    when "init" then setup_room(picks.fetch("k").fetch("value").fetch("tag"))
    when "dRead" then @stale = Room.find(@room_id)
    when "dTxn" then @stale.destroy_later
    when "dEnqueue", "dCrash", "jWait", "jCrash" then nil
    when "oLoad" then @open = User.find_by!(email_address: EMAILS[0]).rooms.find(@room_id)
    when "oSetKind"
      room = @open.becomes!(Rooms::Open)
      room.define_singleton_method(:grant_access_to_all_users) { }
      room.save!
      @open = room
    when "oGrantAll" then Rooms::Open.instance_method(:grant_access_to_all_users).bind_call(@open)
    when "uCreate"
      @user = User.new(name: "U2", email_address: EMAILS[2], password: "secret123456")
      @user.define_singleton_method(:grant_membership_to_open_rooms) { }
      @user.save!
    when "uGrant" then User.instance_method(:grant_membership_to_open_rooms).bind_call(@user)
    when "jDeleteMessages" then Message.where(room_id: @room_id).find_each(&:destroy)
    when "jDeleteRoom" then Room.find_by(id: @room_id)&.destroy
    else flunk "unknown action #{action}"
    end
  end

  test "replay of the Quint trace on the implementation" do
    trace = JSON.parse(File.read(TRACE))
    last = nil
    trace["states"].each_with_index do |raw, i|
      action = raw.fetch("mbt::actionTaken").then { |a| a.is_a?(Hash) ? a["value"] || a : a }
      action = action.is_a?(String) ? action : action.to_s
      picks = decode(raw.fetch("mbt::nondetPicks")) rescue {}
      picks = raw.fetch("mbt::nondetPicks")
      perform(action, picks)
      expected = %w[kind members joined messages roomExists].to_h { |k| [ k, decode(raw.fetch(k)) ] }
      actual = observe
      expected["kind"] = decode(raw.fetch("kind"))
      mismatch = expected.reject { |k, v| actual[k] == v }
      assert_empty mismatch, "step #{i} #{action}: expected #{expected.inspect}, observed #{actual.inspect}"
      last = [ raw, actual ]
    end
    raw, actual = last
    emptied = decode(raw.fetch("emptied"))
    assert emptied && actual["roomExists"] && actual["members"].any?, "the final state does not violate noOneLetIn"
  end
end
