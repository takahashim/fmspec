# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"

# 操作の契約 modifies と such_that（docs/plans/action_contracts.md の案1、docs/plans/verification_improvements.md の項目5）。
class ModifiesTest < Minitest::Test
  # 予約の番号を、今より大きいどれかの値にする。番号が上限に達すると、契約を満たす値がない。
  def counter(limit: 3)
    Fmspec.define(:counter) do
      state :count, int(0..3), initial: 0
      state :other, int(0..3), initial: 0

      action :reserve, k: 0..1 do |s, k|
        guard { s.other < 3 }
        modifies :count
        update(:other) { min(s.other + k, 3) }
        such_that { |t| t.count > s.count + k && t.count <= limit && t.other >= s.other }
      end

      action(:reset) { |_s| update(:count) { 0 } }
    end
  end

  def test_modifies_becomes_a_choice_over_the_type_and_such_that_a_contract
    ir = counter.to_ir
    reserve = ir["actions"].find { |a| a["name"] == "reserve" }
    assert_equal [{ "name" => "count'", "type" => { "int" => { "min" => 0, "max" => 3 } } }], reserve["choices"]
    assert_includes reserve["updates"], { "target" => 0, "expr" => { "choice" => 0 } }
    assert_equal ["reserve_such_that"], ir["contracts"].map { |c| c["name"] }
    assert(counter.ast_checks.values.all?("verified"))
  end

  # 条件を満たす値のどれにもなりうる。
  def test_the_next_value_is_any_value_that_satisfies_such_that
    model = Fmspec.define(:once) do
      state :count, int(0..3), initial: 0
      action :reserve do |s|
        guard { s.count == 0 }
        modifies :count
        such_that { |t| t.count >= 2 }
      end
      reachable(:two) { |s| s.count == 2 }
      reachable(:three) { |s| s.count == 3 }
      reachable(:one) { |s| s.count == 1 }
    end
    assert_predicate model.check, :verified?
    assert_equal({ two: :reached, three: :reached, one: :unreachable }, model.reachability.transform_values(&:status))
  end

  def test_a_contract_that_some_reachable_state_cannot_satisfy_is_unrealizable
    result = counter.realizability.fetch(:reserve)
    assert_equal :unrealizable, result.status
    last = result.trace.steps.last
    assert_equal :"reserve.unrealized", last.action
    # count + k が上限 3 に達すると、それより大きい値はない。
    before = result.trace.steps[-2]&.state || result.trace.initial
    assert_operator before["count"] + last.args["k"], :>=, 3
  end

  def test_a_satisfiable_contract_is_realizable
    model = Fmspec.define(:wrap) do
      state :count, int(0..3), initial: 0
      action :step do |s|
        modifies :count
        such_that { |t| t.count != s.count }
      end
      # guard のブロックが偽の状態（count が 3）では、契約は問われない。
      action :grow do |s|
        guard { s.count < 3 }
        modifies :count
        such_that { |t| t.count > s.count }
      end
    end
    assert_equal({ step: :realizable, grow: :realizable }, model.realizability.transform_values(&:status))
    assert_predicate model.audit, :ok?
  end

  def test_audit_reports_an_unrealizable_contract_as_a_failure
    audit = counter.audit
    refute_predicate audit, :ok?
    assert_equal [%i[unrealizable_contract reserve]], audit.failures.map { |f| [f.kind, f.subject] }
  end

  # such_that は、guard のブロックが偽の状態では評価しない。
  def test_such_that_is_not_evaluated_where_the_guard_is_false
    model = Fmspec.define(:guarded) do
      state :n, int(0..2), initial: 0
      state :q, int(0..10), initial: 0
      action :divide do |s|
        guard { s.n != 0 }
        modifies :q
        such_that { |t| t.q * s.n <= 10 }
      end
      action(:bump) { |s| update(:n) { min(s.n + 1, 2) } }
    end
    assert_predicate model.check, :verified?
    assert_predicate model.realizability.fetch(:divide), :realizable?
  end

  # 実装は、条件を満たすどの値を選んでもよい。満たさない値を選べば適合しない。
  def test_an_implementation_may_choose_any_value_that_satisfies_such_that
    model = Fmspec.define(:ids) do
      state :last, int(0..9), initial: 0
      action :issue do |s|
        guard { s.last < 9 }
        modifies :last
        such_that { |t| t.last > s.last }
      end
    end
    issue = lambda do |step|
      model.bind do
        setup { [0] }
        command(:issue) { |box| box[0] = [box[0] + step, 9].min }
        observe(:last) { |box| box[0] }
      end
    end
    assert_predicate model.test(issue.(2), cases: 5, steps: 4, seed: 1), :passed?
    assert_predicate model.test(issue.(1), cases: 5, steps: 4, seed: 1), :passed?
    refute_predicate model.test(issue.(0), cases: 5, steps: 4, seed: 1), :passed?
  end

  def build_error(&block)
    assert_raises(Fmspec::BuildError) { Fmspec.define(:bad, &block) }.message
  end

  def test_misuse_is_rejected
    assert_match(/cannot also be updated/, build_error do
      state :n, int(0..2), initial: 0
      action(:a) do |s|
        modifies :n
        update(:n) { s.n }
      end
    end)
    assert_match(/cannot be both in modifies and in preserves/, build_error do
      state :n, int(0..2), initial: 0
      action(:a) do |_s|
        modifies :n
        preserves :n
      end
    end)
    assert_match(/more than once/, build_error do
      state :n, int(0..2), initial: 0
      action(:a) { |_s| modifies :n, :n }
    end)
    assert_match(/can be enumerated/, build_error do
      state :n, set_of(int(0..2)), initial: Set[]
      action(:a) { |_s| modifies :n }
    end)
    assert_match(/write modifies first/, build_error do
      state :n, int(0..2), initial: 0
      action(:a) { |s| such_that { |t| t.n > s.n } }
    end)
    assert_match(/one parameter/, build_error do
      state :n, int(0..2), initial: 0
      action(:a) do |s|
        modifies :n
        such_that { |t, out| t.n > s.n && out }
      end
    end)
    assert_match(/only one such_that/, build_error do
      state :n, int(0..2), initial: 0
      action(:a) do |s|
        modifies :n
        such_that { |t| t.n > s.n }
        such_that { |t| t.n < 2 }
      end
    end)
    assert_match(/only be used in action/, build_error do
      state :n, int(0..2), initial: 0
      process(:p) { step(:a) { |_s| modifies :n } }
    end)
  end
end
