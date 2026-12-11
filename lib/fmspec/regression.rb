# frozen_string_literal: true

require "json"
require "set"

module Fmspec
  # 見つけた反例や失敗から、回帰テストのソースを作る（docs/plans/regression_tests.md）。
  #
  # 作るのは、記録した操作列（`Trace` か `TestResult#inputs`）を、実装に再実行して `:passed` になることを確かめるテストである。
  # 修正を入れたあとも、同じ操作列が通り続けることを守る。操作列は、乱数に頼らず、ソースに書き込む。
  #
  #   puts result.to_regression_test(model: "Checkout", binding: "build_binding", framework: :rspec)
  module Regression
    FRAMEWORKS = %i[rspec minitest].freeze

    module_function

    # `replay` は、`test` の `replay:` に渡す式のソース。`prelude` は、その式が使う変数を作る行。
    def render(model:, binding:, framework:, description:, expect:, replay:, prelude: [], initial: nil, origin: nil)
      raise ArgumentError, Messages.t(:"regression.unknown_framework", framework: framework.inspect) unless FRAMEWORKS.include?(framework)

      call = test_call(model, binding, replay, initial)
      final = expect == :passed ? ["#{call}.assert_passed!"] : ["result = #{call}", assertion(framework, expect)]
      body = prelude.flat_map { |l| l.lines.map(&:chomp) } + final
      lines = []
      lines << "# #{origin}" if origin
      lines.concat(frame(framework, description, body))
      "#{lines.join("\n")}\n"
    end

    def test_call(model, binding, replay, initial)
      args = [binding, "replay: #{replay}"]
      args << "initial: #{initial}" if initial
      "#{model}.test(#{args.join(', ')})"
    end

    def assertion(framework, expect)
      framework == :rspec ? "expect(result.status).to eq(#{expect.inspect}), result.to_s" : "assert_equal #{expect.inspect}, result.status, result.to_s"
    end

    def frame(framework, description, body)
      indent = ->(lines, n) { lines.map { |l| l.empty? ? l : "#{' ' * n}#{l}" } }
      if framework == :rspec
        ["RSpec.describe #{description.inspect} do", "  it #{description.inspect} do", *indent.call(body, 4), "  end", "end"]
      else
        name = "test_#{description.downcase.gsub(/[^a-z0-9]+/, '_').gsub(/\A_+|_+\z/, '')}"
        ["class #{class_name(description)} < Minitest::Test", "  def #{name}", *indent.call(body, 4), "  end", "end"]
      end
    end

    def class_name(description)
      base = description.split(/[^A-Za-z0-9]+/).reject(&:empty?).map(&:capitalize).join
      "#{base.empty? ? 'Fmspec' : base}RegressionTest"
    end

    # `Trace` を作る行。JSON をそのまま読み込む。
    def trace_prelude(trace)
      ["trace = Fmspec::Trace.new(JSON.parse(<<~JSON))", JSON.pretty_generate(trace.to_h), "JSON"]
    end

    # Ruby の値を、バージョンによらず同じに読める式にする。`Set#inspect` は Ruby のバージョンで変わるので使わない。
    def literal(value)
      case value
      when Hash then value.empty? ? "{}" : "{ #{value.map { |k, v| "#{key_literal(k)}: #{literal(v)}" }.join(', ')} }"
      when Array then "[#{value.map { |v| literal(v) }.join(', ')}]"
      when ::Set then "Set[#{value.map { |v| literal(v) }.join(', ')}]"
      when Symbol, Integer, String, true, false, nil then value.inspect
      else raise ArgumentError, Messages.t(:"regression.cannot_write_the_value", value: value.inspect)
      end
    end

    # キーワードの形で書けない名前（`"a.b"` など）は、`"名前": 値` の形にする。
    def key_literal(key)
      text = key.to_s
      text.match?(/\A[A-Za-z_][A-Za-z0-9_]*\z/) ? text : text.inspect
    end
  end
end
