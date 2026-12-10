# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"

# 上限のない応答 `leads_to` の反例探索（docs/plans/liveness.md の段階1）。
class LivenessTest < Minitest::Test
  # ジョブを待ち行列に入れると、ワーカーが処理する。処理は成功か、失敗して待ち行列に戻る（何度でも失敗できる）。
  def jobs(fair:, flaky: true)
    Fmspec.define(:jobs) do
      state :queued, bool, initial: false
      state :done, bool, initial: false
      action :enqueue do |s|
        guard { !s.queued && !s.done }
        update(:queued) { true }
      end
      action :succeed do |s|
        guard { s.queued }
        update(:queued) { false }
        update(:done) { true }
      end
      if flaky
        action :retry_job do |s|
          guard { s.queued }
          unchanged
        end
      end
      terminal { |s| s.done }
      leads_to(:settled, fair: fair) do
        trigger { |s| s.queued }
        response { |s| s.done }
      end
    end
  end

  def test_unfair_retries_forever_is_a_counterexample
    found = jobs(fair: []).liveness.fetch(:settled)
    assert_equal :counterexample, found.status
    refute_nil found.loop_start
    assert_equal "retry_job", found.steps.last["action"]
    assert_equal({ "queued" => true, "done" => false }, found.steps.last["state"])
  end

  def test_fairness_of_the_succeeding_action_removes_the_counterexample
    assert_equal :no_counterexample, jobs(fair: [:succeed]).liveness.fetch(:settled).status
  end

  def test_fairness_of_the_wrong_action_does_not_help
    assert_equal :counterexample, jobs(fair: [:retry_job]).liveness.fetch(:settled).status
  end

  def test_finite_execution_ending_while_pending
    model = Fmspec.define(:stuck) do
      state :queued, bool, initial: false
      state :done, bool, initial: false
      action :enqueue do |s|
        guard { !s.queued }
        update(:queued) { true }
      end
      leads_to(:settled) do
        trigger { |s| s.queued }
        response { |s| s.done }
      end
    end
    found = model.liveness.fetch(:settled)
    assert_equal :counterexample, found.status
    assert_nil found.loop_start
    assert_equal 1, found.steps.length
  end

  def test_unknown_when_the_graph_is_incomplete
    assert_equal :unknown, jobs(fair: []).liveness(max_states: 1).fetch(:settled).status
  end

  def test_leads_to_does_not_affect_safety
    model = jobs(fair: [])
    assert_predicate model.check, :verified?
    assert_equal %w[], model.to_ir["invariants"].map { |i| i["name"] }
  end

  def test_names_are_validated
    assert_raises(ArgumentError) { jobs(fair: []).liveness(:missing) }
    assert_raises(Fmspec::BuildError) do
      Fmspec.define(:bad) do
        state :x, bool, initial: false
        leads_to(:p) { trigger { |s| s.x } }
      end
    end
  end

  def test_model_without_leads_to
    assert_empty Fmspec.define(:plain) { state(:x, bool, initial: false) }.liveness
  end
end
