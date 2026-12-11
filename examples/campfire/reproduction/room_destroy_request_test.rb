require "test_helper"

# :stale_open_check の反例を、DELETE /rooms/:id のリクエストの中で再現する。
# 別のリクエストの commit は、set_room のあと、destroy の前（ensure_can_administer の直前）に入れる。
class RoomDestroyRequestTest < ActionDispatch::IntegrationTest
  setup { sign_in :david }

  module OpenTheRoomMeanwhile
    mattr_accessor :room_id

    private
      def ensure_can_administer
        if OpenTheRoomMeanwhile.room_id
          opened = Room.find(OpenTheRoomMeanwhile.room_id).becomes!(Rooms::Open) # 別のリクエストの OpensController#update
          opened.update!(name: opened.name)
          OpenTheRoomMeanwhile.room_id = nil
        end
        super
      end
  end

  test "a room opened while its destruction is requested lets a newcomer in" do
    RoomsController.prepend OpenTheRoomMeanwhile
    room = rooms(:watercooler) # 閉じたルーム。david は作成者でメンバー
    OpenTheRoomMeanwhile.room_id = room.id

    delete room_url(room)

    assert_response :redirect
    assert_equal "Rooms::Open", Room.find(room.id).type, "the other request's change is in the database"
    assert_empty Membership.where(room_id: room.id), "destroy_later took the room away from its members"

    newcomer = User.create!(name: "Newcomer", email_address: "newcomer@example.com", password: "secret123456")
    assert_not newcomer.memberships.exists?(room_id: room.id), "a newcomer got into a room whose destruction was requested"
  end
end
