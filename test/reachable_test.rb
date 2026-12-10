# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"

# 到達できることの検査 `reachable` と `Model#reachability`（docs/plans/reachability.md）。
class ReachableTest < Minitest::Test
  def shop(capacity: 3)
    Fmspec.define(:shop) do
      constant :CAPACITY, capacity
      state :stock, int(0..3), initial: 3
      state :paid, bool, initial: false
      action :buy do |s|
        guard { s.stock > 0 }
        update(:stock) { s.stock - 1 }
      end
      action :dead do |s|
        guard { s.stock > 5 }
        update(:paid) { true }
      end
      invariant(:ok) { |s| s.stock >= 0 }
      reachable(:sold_out) { |s| s.stock == const(:CAPACITY) - const(:CAPACITY) }
      reachable(:paid) { |s| s.paid }
    end
  end

  def test_reached_has_the_shortest_trace
    found = shop.reachability.fetch(:sold_out)
    assert_equal :reached, found.status
    assert_predicate found, :reached?
    assert_equal 3, found.trace.length
    assert_equal :violated, found.result.status
  end

  def test_unreachable_when_exploration_completes
    assert_equal :unreachable, shop.reachability.fetch(:paid).status
  end

  def test_unknown_when_a_limit_stops_the_search
    found = shop.reachability(:sold_out, max_depth: 1).fetch(:sold_out)
    assert_equal :unknown, found.status
    assert_equal :max_depth, found.reason
  end

  def test_safety_check_ignores_reachables
    assert_predicate shop.check, :verified?
    assert_equal %w[ok], shop.to_ir["invariants"].map { |i| i["name"] }
  end

  def test_names_select_and_validate
    assert_equal [:paid], shop.reachability(:paid).keys
    assert_raises(ArgumentError) { shop.reachability(:missing) }
    assert_raises(ArgumentError) { shop.reachability(invariants: [:ok]) }
  end

  def test_survives_with
    assert_equal %i[sold_out paid], shop.with(CAPACITY: 2).reachability.keys
  end

  def test_model_without_reachables
    model = Fmspec.define(:plain) { state(:x, bool, initial: false) }
    assert_empty model.reachability
  end

  def test_evaluation_error_is_reported
    model = Fmspec.define(:boom) do
      state :x, int(0..1), initial: 0
      action(:inc) { |s| update(:x) { s.x + 1 } }
      reachable(:never) { |s| s.x == 5 }
    end
    assert_equal :error, model.reachability.fetch(:never).status
  end

  def test_requires_name_and_block
    assert_raises(Fmspec::BuildError) do
      Fmspec.define(:bad) do
        state :x, bool, initial: false
        reachable(:p)
      end
    end
  end

  def test_dead_actions
    assert_equal [:dead], shop.dead_actions
    assert_empty shop.dead_actions(actions: [:buy])
  end

  def test_dead_actions_is_nil_when_exploration_is_incomplete
    assert_nil shop.dead_actions(max_states: 2)
  end
end
