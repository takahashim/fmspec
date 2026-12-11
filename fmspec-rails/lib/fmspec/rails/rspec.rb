# frozen_string_literal: true

require "rspec/expectations"
require "rspec/matchers"
require "fmspec/rails"

module Fmspec
  module Rails
    # RSpec 用の補助（docs/plans/rails_test_case.md）。
    #
    #   require "fmspec/rails/rspec"
    #
    #   RSpec.describe "Checkout conformance", type: :model do
    #     include Fmspec::Rails::RSpec
    #
    #     it "agrees with the spec" do
    #       expect(Checkout).to conform_to(build_binding, cases: 200, steps: 12)
    #     end
    #   end
    #
    # include すると、そのグループでは Rails のテストのトランザクションと fixtures を使わない。
    # 分離は、`Fmspec::Rails.bind` の `isolation:` が管理する。
    module RSpec
      def self.included(group)
        group.use_transactional_tests = false if group.respond_to?(:use_transactional_tests=)
        group.fixture_table_names = [] if group.respond_to?(:fixture_table_names=)
      end

      # `expect(model).to conform_to(binding, **options)`。options は `Model#test` に渡す。
      # 失敗したときのメッセージは、`TestResult#to_s`（縮小した操作列、初期状態、不一致）である。
      def conform_to(binding, **options) = Matcher.new(binding, options)

      class Matcher
        include ::RSpec::Matchers::Composable

        attr_reader :result

        def initialize(binding, options)
          @binding = binding
          @options = options
        end

        def matches?(model)
          @result = model.test(@binding, **@options)
          @result.passed?
        end

        def failure_message = "expected the implementation to conform to the spec, but it did not:\n#{@result}"
        def failure_message_when_negated = "expected the implementation not to conform to the spec, but it passed"
        def description = "conform to the spec"
      end
    end
  end
end
