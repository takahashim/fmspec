# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"
require_relative "../examples/campfire/room_destroy"

# examples/campfire の例（docs/plans/campfire_example.md の段階2）。
class CampfireExampleTest < Minitest::Test
  def define(variant) = CampfireExamples::RoomDestroy.define(variant)
  def actions(result) = result.trace.steps.map(&:action)

  # Campfire の現在の実装は、古い読みと、分割された公開の両方を許す。
  def test_campfire
    result = define(:campfire).check
    assert_equal "no_one_let_in", result.property["name"]
    assert_equal %i[destroy[0].read open_room[0].load destroy[0].txn open_room[0].set_kind open_room[0].grant_all],
                 actions(result)
  end

  # 読んだあとで別のリクエストがルームを開くと、閉じずにメンバーシップだけを消し、あとから加わった人が入る。
  def test_stale_open_check
    result = define(:stale_open_check).check
    assert_equal "no_one_let_in", result.property["name"]
    assert_equal %i[destroy[0].read open_room[0].convert destroy[0].txn join[0].create join[0].grant],
                 actions(result)
  end

  # 種類を中で読んでも、ルームを開く要求の2つのステップの間で破棄されると、全員が加わる。
  def test_in_txn_read
    result = define(:in_txn_read).check
    assert_equal "no_one_let_in", result.property["name"]
    assert_equal %i[open_room[0].load destroy[0].txn open_room[0].set_kind open_room[0].grant_all], actions(result)
  end

  def test_fixed_is_verified_and_not_vacuous
    model = define(:fixed)
    assert_predicate model.check, :verified?
    reached = model.reachability.transform_values(&:status)
    assert_equal :reached, reached.fetch(:room_destroyed)
    assert_equal :reached, reached.fetch(:opened_while_closed)
    assert_equal :reached, reached.fetch(:newcomer_member)
    assert_equal :unreachable, reached.fetch(:destroyed_after_open)
    assert_empty model.dead_actions
  end

  def test_unknown_variant
    assert_raises(ArgumentError) { define(:nope) }
  end

  # 通知：作成時に接続していた受け手に、ジョブの時点で通知が届く。
  def test_notify
    require_relative "../examples/campfire/notify"
    model = CampfireExamples::Notify.define
    result = model.check
    assert_equal "no_push_to_who_saw_it", result.property["name"]
    assert_equal %i[connect post[0].create disconnect post[0].enqueue job[0].run], actions(result)
    reached = model.reachability.transform_values(&:status)
    assert_equal({ pushed: :reached, unread_without_push: :reached }, reached)
    assert_empty model.dead_actions
  end
end
