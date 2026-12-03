# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"

# 純粋な遷移関数の実装を、実装の到達可能な状態をたどって照合する（Model#bind_function、Model#test_function）。
class FunctionBindingTest < Minitest::Test
  # 長さを前置したフレームの読み取り。1バイト目が本文の長さで、本文を読み終えると :done になる。
  Frame = Fmspec.define(:frame) do
    state :phase, enum(:phase, :length, :body, :done), initial: :length
    state :remaining, int(0..3), initial: 0

    action :feed, byte: int(0..3) do |s, byte|
      guard { s.phase != :done }
      update(:phase) { ite(s.phase == :length, ite(byte == 0, :done, :body), ite(s.remaining == 1, :done, :body)) }
      update(:remaining) { ite(s.phase == :length, byte, s.remaining - 1) }
      returns(bool) { ite(s.phase == :length, byte == 0, s.remaining == 1) }
    end
  end

  # 実装は、モデルにない本文のバイト列も持つ。`broken` を渡すと、本文がそのバイト列になったときだけ誤る。
  Reader = Data.define(:phase, :remaining, :body, :broken) do
    def self.start(broken: nil) = new(phase: :length, remaining: 0, body: [].freeze, broken: broken)

    def feed(byte)
      if phase == :length
        return [with(phase: byte.zero? ? :done : :body, remaining: byte), byte.zero?]
      end

      body = (self.body + [byte]).freeze
      left = remaining - 1
      left = 0 if body == broken
      [with(phase: left.zero? ? :done : :body, remaining: left, body: body), left.zero?]
    end
  end

  def bind(broken: nil)
    Frame.bind_function do
      initial { Reader.start(broken: broken) }
      command(:feed) { |reader, byte:| reader.feed(byte) }
      observe(:phase) { |reader| reader.phase }
      observe(:remaining) { |reader| reader.remaining }
    end
  end

  def test_all_reachable_states_of_the_implementation_are_checked
    result = Frame.test_function(bind)

    assert result.passed?, result.to_s
    # 実装の状態は、モデルの状態（:length、:body と残り1..3、:done）より多い。本文のバイト列で分かれるからである。
    # 初期状態、長さ0で :done、長さ n（1..3）なら、本文を k バイト読んだ状態が 4**k 個（k = 0..n）。
    assert_equal 1 + 1 + (1 + 4) + (1 + 4 + 16) + (1 + 4 + 16 + 64), result.cases
    # :done でない状態（1 + 1 + 5 + 21 = 28）で、それぞれ4つの入力を照合する。
    assert_equal 28 * 4, result.matched_steps
  end

  def test_a_defect_in_a_hidden_state_is_found
    result = Frame.test_function(bind(broken: [3, 1]))

    assert result.conformance_failure?, result.to_s
    assert_equal [[:feed, { byte: 3 }], [:feed, { byte: 3 }], [:feed, { byte: 1 }]], result.inputs
    assert_includes result.to_s, %(expected phase: "body")
  end

  def test_state_must_be_frozen
    binding = Frame.bind_function do
      initial { { phase: :length, remaining: 0 } }
      command(:feed) { |state, byte:| [state, byte.zero?] }
      observe(:phase) { |state| state[:phase] }
      observe(:remaining) { |state| state[:remaining] }
    end
    result = Frame.test_function(binding)

    assert result.execution_error?, result.to_s
    assert_match(/freeze されていません/, result.exception.message)
  end

  def test_exceptions_in_the_implementation_are_execution_errors
    binding = Frame.bind_function do
      initial { Reader.start }
      command(:feed) { |reader, byte:| byte == 2 && reader.phase == :body ? raise("boom") : reader.feed(byte) }
      observe(:phase) { |reader| reader.phase }
      observe(:remaining) { |reader| reader.remaining }
    end
    result = Frame.test_function(binding)

    assert result.execution_error?, result.to_s
    assert_equal "boom", result.exception.message
    assert_equal [:feed, { byte: 2 }], result.inputs.last
  end

  def test_limits_make_the_result_inconclusive
    by_states = Frame.test_function(bind, max_states: 10)
    assert by_states.inconclusive?, by_states.to_s
    assert_equal :max_states, by_states.reason

    by_depth = Frame.test_function(bind, max_depth: 2)
    assert by_depth.inconclusive?, by_depth.to_s
    assert_equal :max_depth, by_depth.reason
  end

  def test_bindings_are_not_interchangeable
    assert_raises(ArgumentError) { Frame.test(bind) }
    stateful = Frame.bind do
      setup { Reader.start }
      command(:feed) { |reader, byte:| reader.feed(byte).last }
      observe(:phase) { |reader| reader.phase }
    end
    assert_raises(ArgumentError) { Frame.test_function(stateful) }
    assert_raises(Fmspec::BuildError) { Frame.bind_function { command(:feed) { |r, byte:| r } } }
    assert_raises(Fmspec::BuildError) do
      Frame.bind_function do
        setup { Reader.start }
      end
    end
  end
end
