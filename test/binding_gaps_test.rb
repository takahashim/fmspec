# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"

# 観測していない状態変数の確認（Binding#unobserved_states、assert_observed!）。
class BindingGapsTest < Minitest::Test
  Spec = Fmspec.define(:binding_gaps) do
    state :a, int(0..2), initial: 0
    state :b, int(0..2), initial: 0
    ghost :history, int(0..2), initial: 0
    process :job do
      local :seen, int(0..2), initial: 0
      step(:one) { |s| update(:a) { s.a } }
    end
    action :inc do |s|
      update(:b) { s.b }
    end
  end

  def binding_observing(*names)
    Spec.bind do
      setup { Object.new }
      process(:job) { step(:one) { |_i| } }
      command(:inc) { |_c| }
      names.each { |name| observe(name) { |_c| 0 } }
    end
  end

  def test_lists_the_state_variables_without_observe
    assert_equal %i[a b], binding_observing.unobserved_states
    assert_equal %i[b], binding_observing(:a).unobserved_states
    assert_empty binding_observing(:a, :b).unobserved_states
  end

  def test_process_internals_and_ghosts_are_not_expected_by_default
    names = binding_observing.unobserved_states
    refute_includes names, :history
    refute(names.any? { |n| n.to_s.include?("job[") })
    assert_includes binding_observing.unobserved_states(ghosts: true), :history
  end

  def test_assert_observed_raises_with_the_names
    error = assert_raises(Fmspec::BuildError) { binding_observing(:a).assert_observed! }
    assert_match(/\bb\b/, error.message)
    assert_equal :"binding.state_variables_are_not_observed", error.code
  end

  def test_except_and_a_complete_binding_pass
    binding = binding_observing(:a)
    assert_same binding, binding.assert_observed!(except: [:b])
    complete = binding_observing(:a, :b)
    assert_same complete, complete.assert_observed!
  end
end
