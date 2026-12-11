# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"

# 反例や失敗から作る回帰テスト（docs/plans/regression_tests.md）。
class RegressionTest < Minitest::Test
  # 2を超えると不変条件に違反する仕様。操作 `add` は引数を取る。初期状態は2通り。
  Spec = Fmspec.define(:regression_spec) do
    modes = enum(:mode, :idle, :busy)
    state :mode, modes, initial_in: modes
    state :n, int(0..4), initial: 0
    state :tags, set_of(modes), initial: Set[]
    action :add, by: 1..2 do |s, by|
      guard { s.n + by <= 4 }
      update(:n) { s.n + by }
    end
    action :tag, who: modes do |s, who|
      update(:tags) { s.tags.add(who) }
    end
    invariant(:small) { |s| s.n <= 3 }
  end

  class Impl
    attr_reader :mode, :n, :tags

    def initialize(mode, double: false)
      @mode = mode
      @n = 0
      @tags = Set[]
      @double = double
    end

    def add(by) = @n += (@double && @mode == :busy ? by * 2 : by)
    def tag(who) = @tags << who
  end

  # `double` が真なら、:busy のとき `add` が2倍進む実装（仕様と食い違う）。
  def make_binding(double:)
    Spec.bind do
      setup { |initial| Impl.new(initial.fetch(:mode), double: double) }
      command(:add) { |impl, by:| impl.add(by) }
      command(:tag) { |impl, who:| impl.tag(who) }
      observe(:mode) { |impl| impl.mode }
      observe(:n) { |impl| impl.n }
      observe(:tags) { |impl| impl.tags }
    end
  end

  def failing_result
    Spec.test(make_binding(double: true), cases: 50, steps: 3, seed: 1, invariants: [])
  end

  def run_generated(source, double:)
    Object.class_eval { define_method(:build_binding) { RegressionTest.new("x").make_binding(double: double) } }
    Object.const_set(:Spec, Spec) unless Object.const_defined?(:Spec)
    name = source[/^class (\w+) < Minitest::Test/, 1]
    TOPLEVEL_BINDING.eval(source)
    klass = Object.const_get(name)
    instance = klass.new(klass.instance_methods(false).grep(/\Atest_/).first.to_s)
    instance.run
    instance
  ensure
    Object.send(:remove_const, name) if name && Object.const_defined?(name)
    Object.send(:remove_method, :build_binding) if Object.method_defined?(:build_binding) || Object.private_method_defined?(:build_binding)
  end

  def test_a_failing_case_becomes_a_test_that_fails_until_the_implementation_is_fixed
    result = failing_result
    assert_equal :conformance_failure, result.status
    source = result.to_regression_test(model: "Spec", framework: :minitest)
    assert_includes source, "replay: ["
    assert_includes source, "initial: { mode: :busy"
    refute_predicate run_generated(source, double: true), :passed?
    assert_predicate run_generated(source, double: false), :passed?
  end

  def test_the_generated_source_is_valid_ruby_for_both_frameworks
    result = failing_result
    %i[rspec minitest].each do |framework|
      source = result.to_regression_test(model: "Spec", framework: framework)
      RubyVM::InstructionSequence.compile(source)
    end
  end

  def test_rspec_form
    source = failing_result.to_regression_test(model: "Spec", binding: "my_binding", description: "stays fixed")
    assert_includes source, %(RSpec.describe "stays fixed" do)
    assert_includes source, "Spec.test(my_binding, replay: ["
    assert_includes source, ".assert_passed!"
  end

  def test_expect_other_than_passed_checks_the_status
    source = failing_result.to_regression_test(model: "Spec", expect: :conformance_failure)
    assert_includes source, "expect(result.status).to eq(:conformance_failure)"
    source = failing_result.to_regression_test(model: "Spec", framework: :minitest, expect: :conformance_failure)
    assert_includes source, "assert_equal :conformance_failure, result.status"
  end

  def test_a_trace_is_embedded_as_json
    model = Fmspec.define(:regression_trace) do
      state :n, int(0..3), initial: 0
      action :inc do |s|
        guard { s.n < 3 }
        update(:n) { s.n + 1 }
      end
      reachable(:three) { |s| s.n == 3 }
    end
    trace = model.reachability.fetch(:three).trace
    source = trace.to_regression_test(model: "Model", framework: :minitest)
    assert_includes source, "Fmspec::Trace.new(JSON.parse(<<~JSON))"
    assert_includes source, "Model.test(build_binding, replay: trace)"
    RubyVM::InstructionSequence.compile(source)
    assert_equal trace.to_h, JSON.parse(source[/<<~JSON\)\)\n(.*?)\n\s*JSON\n/m, 1])
  end

  def test_values_are_written_without_depending_on_set_inspect
    assert_equal "{ tags: Set[:a, :b], n: 1 }", Fmspec::Regression.literal({ tags: Set[:a, :b], n: 1 })
    assert_equal %({ "a.b": 1 }), Fmspec::Regression.literal({ "a.b": 1 })
    assert_equal "[[:\"job[0].step\", {}]]", Fmspec::Regression.literal([[:"job[0].step", {}]])
    assert_raises(ArgumentError) { Fmspec::Regression.literal(Object.new) }
  end

  def test_unknown_framework
    error = assert_raises(ArgumentError) { failing_result.to_regression_test(model: "Spec", framework: :test_unit) }
    assert_match(/test_unit/, error.message)
  end
end
