# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"

# Model#test のオプション: 違反のあとも照合を続ける（invariants: []）、ケースの初期状態を setup に渡す。
class TestOptionsTest < Minitest::Test
  # 数を1ずつ増やす。不変条件は 1 以下で、2 に達すると違反する。
  Counter = Fmspec.define(:counter_options) do
    state :x, int(0..3), initial: 0
    action :inc do |s|
      guard { s.x < 3 }
      update(:x) { s.x + 1 }
    end
    invariant(:small) { |s| s.x <= 1 }
  end

  # 2 から先へ進まない実装。3 に達するはずのところで、仕様と食い違う。
  class StuckAtTwo
    attr_reader :x

    def initialize = @x = 0
    def inc = (@x += 1 unless @x == 2)
  end

  def counter_binding
    Counter.bind do
      setup { StuckAtTwo.new }
      command(:inc, method: :inc)
      observe(:x) { |impl| impl.x }
    end
  end

  def test_a_violation_stops_the_run_by_default
    result = Counter.test(counter_binding, cases: 20, steps: 6, seed: 1)
    assert_equal :model_violation, result.status
  end

  def test_empty_invariants_keep_checking_conformance_past_a_violation
    result = Counter.test(counter_binding, cases: 20, steps: 6, seed: 1, invariants: [])
    assert_equal :conformance_failure, result.status
    assert_equal :x, result.detail["mismatch"].first.to_sym
  end

  def test_invariants_and_contracts_must_name_declared_things
    assert_raises(ArgumentError) { Counter.test(counter_binding, cases: 1, steps: 1, invariants: [:nope]) }
  end

  # 初期状態の候補が2つある仕様。実装の `setup` は、テストが選んだ初期状態を受け取る。
  Mode = Fmspec.define(:mode_options) do
    modes = enum(:mode, :idle, :busy)
    state :mode, modes, initial_in: modes
    state :n, int(0..2), initial: 0
    action :tick do |s|
      guard { s.n < 2 }
      update(:n) { s.n + 1 }
    end
  end

  class Machine
    attr_reader :mode, :n

    def initialize(mode, broken_when_busy: false)
      @mode = mode
      @n = 0
      @broken = broken_when_busy && mode == :busy
    end

    def tick = (@n += (@broken ? 2 : 1))
  end

  def machine_binding(seen, broken_when_busy: false)
    Mode.bind do
      setup do |initial|
        seen << initial
        Machine.new(initial.fetch(:mode), broken_when_busy: broken_when_busy)
      end
      command(:tick, method: :tick)
      observe(:mode) { |machine| machine.mode }
      observe(:n) { |machine| machine.n }
    end
  end

  def test_setup_receives_the_initial_state_chosen_for_the_case
    seen = []
    result = Mode.test(machine_binding(seen), cases: 30, steps: 2, seed: 1)
    assert_equal :passed, result.status
    assert_equal [{ mode: :busy, n: 0 }, { mode: :idle, n: 0 }].to_set, seen.to_set
    assert_equal 30, seen.length
  end

  def test_the_same_seed_picks_the_same_initial_states
    first = []
    second = []
    Mode.test(machine_binding(first), cases: 10, steps: 1, seed: 7)
    Mode.test(machine_binding(second), cases: 10, steps: 1, seed: 7)
    assert_equal first, second
  end

  def test_a_failure_reports_its_initial_state_and_replays_from_it
    result = Mode.test(machine_binding([], broken_when_busy: true), cases: 30, steps: 2, seed: 1)
    assert_equal :conformance_failure, result.status
    assert_equal :busy, result.initial[:mode]

    seen = []
    again = Mode.test(machine_binding(seen, broken_when_busy: true), replay: result.inputs, initial: result.initial)
    assert_equal :conformance_failure, again.status
    assert_equal [result.initial], seen
  end

  def test_a_model_check_trace_replays_from_the_trace_initial_state
    trace = Fmspec.define(:mode_trace) do
      modes = enum(:mode, :idle, :busy)
      state :mode, modes, initial_in: modes
      state :n, int(0..2), initial: 0
      action :tick do |s|
        guard { s.n < 2 }
        update(:n) { s.n + 1 }
      end
      invariant(:not_busy_at_two) { |s| !(s.mode == :busy && s.n == 2) }
    end.check.trace
    assert_equal "busy", trace.initial["mode"]

    seen = []
    model = Mode
    result = model.test(machine_binding(seen), replay: trace)
    assert_equal [{ mode: :busy, n: 0 }], seen
    assert_equal :passed, result.status
  end

  def test_setup_blocks_that_ignore_the_initial_state_still_work
    binding = Mode.bind do
      setup { Machine.new(:idle) }
      command(:tick, method: :tick)
      observe(:n) { |machine| machine.n }
    end
    assert_equal :passed, Mode.test(binding, cases: 5, steps: 2, seed: 1).status
  end
end
