# frozen_string_literal: true

require_relative "test_helper"
require "rspec/core"
require "fmspec/rails/rspec"

class RSpecHelperTest < Minitest::Test
  Counter = Fmspec.define(:rspec_counter) do
    state :n, int(0..2), initial: 0
    action :inc do |s|
      guard { s.n < 2 }
      update(:n) { s.n + 1 }
    end
  end

  class Impl
    attr_reader :n

    def initialize(step) = (@n = 0; @step = step)
    def inc = @n += @step
  end

  def binding_for(step)
    Counter.bind do
      setup { Impl.new(step) }
      command(:inc) { |impl| impl.inc }
      observe(:n) { |impl| impl.n }
    end
  end

  class Host
    include ::RSpec::Matchers
    include Fmspec::Rails::RSpec
  end

  def test_passes_for_a_conforming_implementation
    Host.new.then { |h| h.expect(Counter).to h.conform_to(binding_for(1), cases: 10, steps: 3, seed: 1) }
  end

  def test_fails_with_the_report_for_a_diverging_implementation
    host = Host.new
    error = assert_raises(::RSpec::Expectations::ExpectationNotMetError) do
      host.expect(Counter).to host.conform_to(binding_for(2), cases: 10, steps: 3, seed: 1)
    end
    assert_match(/did not/, error.message)
    assert_match(/n/, error.message)
  end

  def test_negation_is_supported
    host = Host.new
    host.expect(Counter).not_to host.conform_to(binding_for(2), cases: 10, steps: 3, seed: 1)
  end

  def test_included_turns_off_rails_transactions
    group = Class.new do
      class << self
        attr_accessor :use_transactional_tests, :fixture_table_names
      end
      self.use_transactional_tests = true
      self.fixture_table_names = [:orders]
    end
    group.include(Fmspec::Rails::RSpec)
    refute group.use_transactional_tests
    assert_empty group.fixture_table_names
  end
end
