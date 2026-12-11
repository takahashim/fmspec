require "test_helper"

# fmspec の仕様（examples/campfire/room_destroy.rb）の反例の順序を、Campfire の実装で再現する。
class RoomDestroyRaceTest < ActiveSupport::TestCase
  # :stale_open_check の反例。
  # destroy[0].read → open_room[0].convert → destroy[0].txn → join[0].create → join[0].grant
  test "a destroy that read the room before it was opened lets a newcomer in" do
    id = rooms(:watercooler).id                    # 閉じたルーム
    stale = Room.find(id)                           # destroy[0].read（RecordCache から取ったルームに当たる）
    assert stale.closed?

    opened = Room.find(id).becomes!(Rooms::Open)   # open_room[0].convert
    opened.update!(name: opened.name)
    assert_equal "Rooms::Open", Room.find(id).type

    stale.destroy_later                             # destroy[0].txn
    assert_empty Membership.where(room_id: id)

    newcomer = User.create!(name: "Newcomer", email_address: "newcomer@example.com", password: "secret123456")
    assert_not newcomer.memberships.exists?(room_id: id), "a newcomer got into a room whose destruction was requested"
  end

  # :in_txn_read の反例。
  # open_room[0].load → destroy[0].txn → open_room[0].set_kind → open_room[0].grant_all
  test "a destroy between the type change and the grant to everyone is undone by the grant" do
    id = rooms(:watercooler).id
    room = Room.find(id).becomes!(Rooms::Open)
    # after_save_commit の grant_access_to_all_users の直前に、別のリクエストの destroy_later が走る。
    room.define_singleton_method(:grant_access_to_all_users) do
      Room.find(id).destroy_later
      super()
    end

    room.update!(name: room.name)                   # set_kind と grant_all

    assert_empty Membership.where(room_id: id), "everyone was granted back into a room whose destruction was requested"
  end
end
