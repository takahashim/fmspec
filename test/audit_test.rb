# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"

# Model#audit（docs/plans/audit.md）。
class AuditTest < Minitest::Test
  def counter(guard_never: false, small_limit: 3, goal: 3, flaky: false)
    Fmspec.define(:audit_counter) do
      state :n, int(0..3), initial: 0
      state :done, bool, initial: false
      action :inc do |s|
        guard { s.n < 3 }
        update(:n) { s.n + 1 }
      end
      if guard_never
        action :never do |s|
          guard { s.n > 5 }
          update(:n) { 0 }
        end
      end
      if flaky
        action :spin do |s|
          guard { s.n == 1 }
          unchanged
        end
        leads_to(:finish) do
          trigger { |s| s.n == 1 }
          response { |s| s.n == 3 }
        end
      end
      invariant(:small) { |s| s.n <= small_limit }
      reachable(:goal) { |s| s.n == goal }
    end
  end

  def kinds(audit) = audit.findings.map(&:kind)

  def test_a_clean_model_has_only_information
    audit = counter.audit
    assert_predicate audit, :ok?
    assert_empty audit.failures
    assert_empty audit.suspiciouss
    assert_equal %i[states_visited initial_states], kinds(audit)
  end

  def test_a_dead_action_is_suspicious_and_strict_makes_it_fail
    model = counter(guard_never: true)
    audit = model.audit
    assert_equal [:dead_action], audit.suspiciouss.map(&:kind)
    assert_equal :never, audit.suspiciouss.first.subject
    assert_predicate audit, :ok?
    refute_predicate model.audit(strict: true), :ok?
  end

  def test_a_violation_is_a_failure
    audit = counter(small_limit: 2).audit
    refute_predicate audit, :ok?
    assert_equal :violation, audit.failures.first.kind
    assert_equal "small", audit.failures.first.subject
  end

  def test_an_unreachable_goal_is_a_failure
    audit = counter(goal: 9).audit
    assert_equal [:goal_unreachable], audit.failures.map(&:kind)
    assert_equal :goal, audit.failures.first.subject
  end

  def test_a_truncated_search_is_suspicious_not_a_pass
    audit = counter.audit(max_states: 2)
    assert_includes audit.suspiciouss.map(&:kind), :check_incomplete
    assert_equal 1, audit.suspiciouss.count { |f| f.kind == :check_incomplete }
    refute_includes kinds(audit), :dead_actions_unknown, "the cut-off is reported once"
  end

  def test_a_liveness_counterexample_is_a_failure
    audit = counter(flaky: true).audit
    assert_equal [:liveness_counterexample], audit.failures.map(&:kind)
    assert_equal :finish, audit.failures.first.subject
  end

  def test_check_conditions_are_passed_to_check
    model = Fmspec.define(:audit_deadlock) do
      state :n, int(0..1), initial: 0
      action :inc do |s|
        guard { s.n < 1 }
        update(:n) { s.n + 1 }
      end
    end
    assert_predicate model.audit, :ok?
    refute_predicate model.audit(deadlock: true), :ok?
  end

  def test_to_h_and_to_s_follow_the_locale
    audit = counter(goal: 9).audit
    assert_equal false, audit.to_h[:ok]
    assert_includes audit.to_h[:findings].map { |f| f[:kind] }, :goal_unreachable
    assert_match(/failures \(1\)/, audit.to_s)
    assert_includes audit.to_s, "reachable goal cannot be reached"
    Fmspec::Messages.locale = :ja
    assert_includes audit.to_s, "reachable goal に到達できない"
  ensure
    Fmspec::Messages.locale = :en
  end
end
