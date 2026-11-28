# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"
require "tmpdir"

# Prism AST から不変条件を作る試行 API。ブロックを実行せず、型と構文を構築時に検査する。
class InvariantAstTest < Minitest::Test
  def base(&block)
    Fmspec.define(:m) do
      color = enum(:color, :red, :green)
      shade = enum(:shade, :red, :dark)
      state :n, int(0..3), initial: 0
      state :on, bool, initial: false
      state :c, color, initial: :red
      state :other, shade, initial: :red
      constant :limit, 3
      constant :enabled, true
      constant :default, :green
      instance_eval(&block)
    end
  end

  def rejected(pattern, &block)
    error = assert_raises(Fmspec::BuildError) { base(&block) }
    assert_match pattern, error.message
    assert_match(/#{Regexp.escape(__FILE__)}:\d+:\d+/, error.message)
    error
  end

  def with_source(source)
    Dir.mktmpdir("fmspec-invariant-ast") do |directory|
      path = File.join(directory, "model.rb")
      File.write(path, source)
      yield path
    end
  end

  def evaluate(path) = eval(File.read(path), TOPLEVEL_BINDING, path)

  def check_ast(&block)
    Fmspec.define(:m) do
      state :n, int(0..0), initial: 0
      instance_eval(&block)
    end.check.status
  end

  def test_operators_become_the_matching_ir_nodes
    model = base do
      invariant_ast(:arithmetic) { |s| s.n + 2 * 3 - 4 / 2 % 3 >= -1 }
      invariant_ast(:relational) { |s| s.n < 3 && s.n <= 3 && s.n > 0 && s.n >= 0 }
      invariant_ast(:eq) { |s| s.n == 1 }
      invariant_ast(:eq_method) { |s| s.n.eq(1) }
      invariant_ast(:ne) { |s| s.n != 1 }
      invariant_ast(:ne_method) { |s| s.n.ne(1) }
      invariant_ast(:logic) { |s| !(s.n < 0) && s.on || false }
      invariant_ast(:conditional) { |s| ite(s.on, s.n, 0) == 0 }
      invariant_ast(:boolean) { |s| s.on == true }
    end

    n = { "var" => 0 }
    on = { "var" => 1 }
    zero = { "int" => 0 }
    one = { "int" => 1 }
    arithmetic = { "ge" => [
      { "sub" => [
        { "add" => [n, { "mul" => [{ "int" => 2 }, { "int" => 3 }] }] },
        { "mod" => [{ "div" => [{ "int" => 4 }, { "int" => 2 }] }, { "int" => 3 }] }
      ] },
      { "int" => -1 }
    ] }
    relational = { "all" => [
      { "all" => [
        { "all" => [{ "lt" => [n, { "int" => 3 }] }, { "le" => [n, { "int" => 3 }] }] },
        { "gt" => [n, zero] }
      ] },
      { "ge" => [n, zero] }
    ] }
    logic = { "any" => [
      { "all" => [{ "not" => [{ "lt" => [n, zero] }] }, on] },
      { "bool" => false }
    ] }
    conditional = { "eq" => [{ "ite" => [on, n, zero] }, zero] }
    expected = [arithmetic, relational, { "eq" => [n, one] }, { "eq" => [n, one] },
                { "ne" => [n, one] }, { "ne" => [n, one] }, logic, conditional, { "eq" => [on, { "bool" => true }] }]
    assert_equal expected, model.to_ir["invariants"].map { |invariant| invariant["expr"] }
    assert_equal %w[arithmetic relational eq eq_method ne ne_method logic conditional boolean],
                 model.to_ir["invariants"].map { |invariant| invariant["name"] }
  end

  def test_state_and_constant_names_can_match_operator_methods
    model = Fmspec.define(:operator_names) do
      state :n, int(0..3), initial: 0
      state :eq, bool, initial: false
      constant :+, 1
      invariant_ast(:state_eq) { |s| s.eq }
      invariant_ast(:constant_plus) { |s| s.n == s.+ }
      invariant_ast(:parenthesized) { |s| (s).n >= 0 }
    end

    assert_equal [
      { "var" => 1 },
      { "eq" => [{ "var" => 0 }, { "const" => "+" }] },
      { "ge" => [{ "var" => 0 }, { "int" => 0 }] }
    ], model.to_ir["invariants"].map { |invariant| invariant["expr"] }
    assert_equal({ "name" => "+", "value" => { "int" => 1 } }, model.to_ir["constants"][0].slice("name", "value"))
  end

  def test_constants_are_named_ir_references
    model = base do
      invariant_ast(:constants) { |s| s.n <= s.limit && s.enabled && s.c == s.default }
    end

    ir = model.to_ir
    assert_equal({ "all" => [
      { "all" => [
        { "le" => [{ "var" => 0 }, { "const" => "limit" }] },
        { "const" => "enabled" }
      ] },
      { "eq" => [{ "var" => 2 }, { "const" => "default" }] }
    ] }, ir["invariants"][0]["expr"])
    assert_equal [
      { "name" => "limit", "type" => { "int" => { "min" => Fmspec::I64_MIN, "max" => Fmspec::I64_MAX } }, "value" => { "int" => 3 } },
      { "name" => "enabled", "type" => { "bool" => {} }, "value" => { "bool" => true } },
      { "name" => "default", "type" => { "enum" => "color" }, "value" => { "enum" => { "type" => "color", "variant" => "green" } } }
    ], ir["constants"]
    assert_equal({ "int" => 2 }, model.with(limit: 2).to_ir["constants"][0]["value"])
  end

  def test_enum_labels_take_the_type_from_either_side
    model = base do
      invariant_ast(:right) { |s| s.c == :red }
      invariant_ast(:left) { |s| :green != s.c }
      invariant_ast(:other_type) { |s| :red == s.other }
      invariant_ast(:captured, capture: { label: :red }) { |s| s.c == label && s.other == label }
    end

    red = { "enum" => { "type" => "color", "variant" => "red" } }
    green = { "enum" => { "type" => "color", "variant" => "green" } }
    shade_red = { "enum" => { "type" => "shade", "variant" => "red" } }
    c = { "var" => 2 }
    other = { "var" => 3 }
    assert_equal [
      { "eq" => [c, red] },
      { "ne" => [green, c] },
      { "eq" => [shade_red, other] },
      { "all" => [{ "eq" => [c, red] }, { "eq" => [other, shade_red] }] }
    ], model.to_ir["invariants"].map { |invariant| invariant["expr"] }
  end

  def test_unknown_ambiguous_and_mismatched_enum_labels_are_rejected
    rejected(/列挙型 color に :blue はありません/) do
      invariant_ast(:i) { |s| s.c == :blue }
    end
    rejected(/2つの Enum のラベルだけでは比較の型が決まりません/) do
      invariant_ast(:i) { |_s| :red == :green }
    end
    rejected(/同じ型の式どうしを比べます/) do
      invariant_ast(:i) { |s| s.c == s.other }
    end
    rejected(/Enum のラベル :red は int の式とは比較/) do
      invariant_ast(:i) { |s| s.n == :red }
    end
    rejected(/capture: の Symbol :blue は宣言済みの Enum のラベルではありません/) do
      invariant_ast(:i, capture: { label: :blue }) { |s| s.c == label }
    end
    rejected(/capture: の Symbol :blue は宣言済みの Enum のラベルではありません/) do
      invariant_ast(:i, capture: { label: :blue }) { |_s| true }
    end
    rejected(/Enum のラベル :red は比較の中でだけ/) do
      invariant_ast(:i) { |_s| :red }
    end
  end

  def test_captured_values_are_literals_and_include_i64_boundaries
    minimum = Fmspec::I64_MIN
    maximum = Fmspec::I64_MAX
    model = base do
      invariant_ast(:captured, capture: { minimum: minimum, maximum: maximum, flag: true }) do |s|
        s.n >= minimum && s.n <= maximum && flag
      end
    end

    assert_equal({ "all" => [
      { "all" => [
        { "ge" => [{ "var" => 0 }, { "int" => minimum }] },
        { "le" => [{ "var" => 0 }, { "int" => maximum }] }
      ] },
      { "bool" => true }
    ] }, model.to_ir["invariants"][0]["expr"])
  end

  def test_capture_is_snapshotted_and_rebuild_uses_the_current_outer_value
    empty = 0
    values = { empty: empty }
    model = Fmspec.define(:captured) do
      constant :capacity, 3
      state :n, int(0..3), initial: 0
      invariant_ast(:empty, capture: values) { |s| s.n == empty }
    end
    original = JSON.generate(model.to_ir)

    empty = 1
    values[:empty] = 1
    assert_equal original, JSON.generate(model.to_ir)
    rebuilt = model.with(capacity: 4)
    assert_equal({ "eq" => [{ "var" => 0 }, { "int" => 1 }] }, rebuilt.to_ir["invariants"][0]["expr"])
    assert_equal({ "eq" => [{ "var" => 0 }, { "int" => 0 }] }, model.to_ir["invariants"][0]["expr"])
  end

  def test_capture_rejects_invalid_names_and_values
    rejected(/capture: は Symbol をキーにした Hash/) do
      invariant_ast(:i, capture: 1) { |_s| true }
    end
    rejected(/capture: のキーは Symbol/) do
      invariant_ast(:i, capture: { "x" => 1 }) { |_s| true }
    end
    rejected(/ブロックの仮引数名と同じ/) do
      invariant_ast(:i, capture: { s: 1 }) { |s| true }
    end
    rejected(/符号付き64ビット整数に収まりません/) do
      invariant_ast(:i, capture: { x: 2**63 }) { |_s| true }
    end
    [nil, 1.5, [1], { x: 1 }, Object.new].each do |value|
      rejected(/capture: の値は符号付き64ビット整数/) do
        invariant_ast(:i, capture: { x: value }) { |_s| true }
      end
    end
  end

  def test_only_explicitly_captured_locals_can_be_read
    empty = 0
    rejected(/取り込んでいないローカル変数です: empty/) do
      invariant_ast(:i) { |s| s.n == empty }
    end
    model = base do
      invariant_ast(:i, capture: { empty: empty }) { |s| s.n == empty }
    end
    assert_equal({ "int" => 0 }, model.to_ir["invariants"][0]["expr"]["eq"][1])
  end

  def test_type_errors_are_reported_at_the_ast_node
    rejected(/add: int の式が必要ですが、bool の式です/) do
      invariant_ast(:i) { |s| s.n + s.on > 0 }
    end
    rejected(/all: bool の式が必要ですが、int の式です/) do
      invariant_ast(:i) { |s| s.n > 0 && s.n }
    end
    rejected(/any: bool の式が必要ですが、int の式です/) do
      invariant_ast(:i) { |s| s.on || s.n }
    end
    rejected(/not_: bool の式が必要ですが、int の式です/) do
      invariant_ast(:i) { |s| !s.n }
    end
    rejected(/ite の条件: bool の式が必要/) do
      invariant_ast(:i) { |s| ite(s.n, 1, 2).eq(1) }
    end
    rejected(/ite: 2つの枝は同じ型にします/) do
      invariant_ast(:i) { |s| ite(s.on, 1, true).eq(1) }
    end
    rejected(/不変条件 i: bool の式が必要ですが、int の式です/) do
      invariant_ast(:i) { |s| s.n + 1 }
    end
    rejected(/整数リテラルが符号付き64ビット整数に収まりません/) do
      invariant_ast(:i) { |_s| 9223372036854775808 > 0 }
    end
    rejected(/invariant_ast が参照できるのは Int、Bool、Enum だけです/) do
      Fmspec.define(:compound) do
        state :items, set_of(int(0..1)), initial: Set[]
        invariant_ast(:i) { |s| s.items == s.items }
      end
    end
  end

  def test_type_error_points_to_the_exact_ast_node
    source_line = __LINE__ + 4
    column = "        invariant_ast(:i) { |s| ".length + 1
    error = assert_raises(Fmspec::BuildError) do
      base do
        invariant_ast(:i) { |s| s.n + s.on > 0 }
      end
    end
    assert_match(/#{Regexp.escape(__FILE__)}:#{source_line}:#{column}: add: int の式が必要ですが、bool の式です/, error.message)
  end

  def test_unsupported_syntax_is_rejected
    rejected(/代入は使えません/) do
      invariant_ast(:i) { |_s| value = true }
    end
    rejected(/Ruby の定数参照は使えません/) do
      invariant_ast(:i) { |_s| Fmspec::I64_MAX > 0 }
    end
    rejected(/if と unless は使えません/) do
      invariant_ast(:i) { |s| s.n > 0 ? true : false }
    end
    rejected(/引数展開とキーワード引数は使えません/) do
      invariant_ast(:i) { |s| s.n.eq(*[0]) }
    end
    rejected(/メソッド呼び出し first は使えません/) do
      invariant_ast(:i) do |s|
        [s.n].map { |x| x > 0 }.first
      end
    end
    rejected(/and は使えません。&& を使ってください/) do
      invariant_ast(:i) { |s| s.on and true }
    end
    rejected(/or は使えません。\|\| を使ってください/) do
      invariant_ast(:i) { |s| s.on or true }
    end
    rejected(/not は使えません/) do
      invariant_ast(:i) { |s| not s.on }
    end
    rejected(/安全航行演算子/) do
      invariant_ast(:i) { |s| s&.n == 0 }
    end
    rejected(/未定義の状態変数または定数です: missing/) do
      invariant_ast(:i) { |s| s.missing == 0 }
    end
    rejected(/メソッド呼び出し limit は使えません/) do
      invariant_ast(:i, capture: { limit: 1 }) { |s| self.limit == s.n }
    end
    rejected(/メソッド呼び出し label は使えません/) do
      invariant_ast(:i, capture: { label: :red }) { |s| self.label == s.c }
    end
    rejected(/\+ は演算子構文で書いてください/) do
      invariant_ast(:i) { |s| s.n.+(1) == 1 }
    end
    rejected(/< は演算子構文で書いてください/) do
      invariant_ast(:i) { |s| s.n.<(2) }
    end
    rejected(/== は演算子構文で書いてください/) do
      invariant_ast(:i) { |s| s.n.==(1) }
    end
  end

  def test_the_block_must_have_one_regular_positional_parameter
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant_ast(:i) { true }
    end
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant_ast(:i) { |s, other| true }
    end
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant_ast(:i) { |s = nil| true }
    end
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant_ast(:i) { |s, *rest| true }
    end
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant_ast(:i) { |s, value: 1| true }
    end
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant_ast(:i) { |(s)| true }
    end
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant_ast(:i) { |s, &block| true }
    end
  end

  def test_the_body_must_be_one_expression
    rejected(/ブロックの本体は式1つにしてください（2 文です）/) do
      invariant_ast(:i) do |s|
        s.n >= 0
        s.n <= 3
      end
    end
    rejected(/括弧の中は式1つにしてください/) do
      invariant_ast(:i) { |s| (s.n >= 0; s.n <= 3) }
    end
    rejected(/ブロックの本体は式1つにしてください（0 文です）/) do
      invariant_ast(:i) { |_s| }
    end
  end

  def acceptable_calls = @acceptable_calls.to_i

  def acceptable(value)
    @acceptable_calls = @acceptable_calls.to_i + 1
    value
  end

  def test_the_block_and_its_helpers_are_never_executed
    test = self
    error = assert_raises(Fmspec::BuildError) do
      base do
        invariant_ast(:i) { |s| test.acceptable(s.n.eq(0)) }
      end
    end
    assert_match(/メソッド呼び出し acceptable は使えません/, error.message)
    assert_equal 0, test.acceptable_calls
  end

  def test_source_location_and_mixed_duplicate_names
    line = __LINE__ + 2
    model = base do
      invariant_ast(:i) { |s| s.n >= 0 }
    end
    source = model.to_ir["invariants"][0]["source"]
    assert_equal({ "file" => __FILE__, "line" => line }, source)

    error = assert_raises(Fmspec::BuildError) do
      base do
        invariant(:i) { |s| s.n >= 0 }
        invariant_ast(:i) { |s| s.n >= 0 }
      end
    end
    assert_match(/不変条件 i は、不変条件として定義済み/, error.message)

    error = assert_raises(Fmspec::BuildError) do
      base do
        invariant_ast(:i) { |s| s.n >= 0 }
        invariant(:i) { |s| s.n >= 0 }
      end
    end
    assert_match(/不変条件 i は、不変条件として定義済み/, error.message)
  end

  def test_only_a_unique_direct_block_with_a_literal_name_is_accepted
    condition = proc { |s| s.n >= 0 }
    error = assert_raises(Fmspec::BuildError) { base { invariant_ast(:i, &condition) } }
    assert_match(/&block で渡されたブロックは使えません/, error.message)

    name = :i
    error = assert_raises(Fmspec::BuildError) do
      base do
        invariant_ast(name) { |s| s.n >= 0 }
      end
    end
    assert_match(/直接付いたブロックが見つかりません/, error.message)

    error = assert_raises(Fmspec::BuildError) do
      base do
        invariant_ast("i") { |s| s.n >= 0 }
      end
    end
    assert_match(/不変条件名はシンボルリテラル/, error.message)
    assert_raises(Fmspec::BuildError) { base { invariant_ast(:i) } }

    model = with_source(<<~RUBY) { |path| evaluate(path) }
      Fmspec.define(:same_line) do
        state :n, int(0..3), initial: 0
        invariant_ast(:a) { |s| s.n >= 0 }
        invariant_ast(:b) { |s| s.n <= 3 }
      end
    RUBY
    assert_equal %w[a b], model.to_ir["invariants"].map { |invariant| invariant["name"] }
  end

  def test_a_decoy_block_cannot_replace_a_proc_passed_with_block_argument
    source = <<~RUBY
      Fmspec.define(:decoy) do
        state :n, int(0..1), initial: 0
        decoy = -> { invariant_ast(:i) { |s| true } }; condition = proc { |s| s.n > 0 }; invariant_ast(:i, &condition)
      end
    RUBY
    error = with_source(source) { |path| assert_raises(Fmspec::BuildError) { evaluate(path) } }
    assert_match(/&block で渡されたブロックは使えません/, error.message)
  end

  def test_a_decoy_block_cannot_replace_a_block_passed_through_send
    source = <<~RUBY
      Fmspec.define(:send_decoy) do
        state :n, int(0..1), initial: 0
        decoy = -> { invariant_ast(:i) { |s| true } }; send(:invariant_ast, :i) { |s| s.n > 0 }
      end
    RUBY
    error = with_source(source) { |path| assert_raises(Fmspec::BuildError) { evaluate(path) } }
    assert_match(/複数のブロックが同じ行で始まります/, error.message)
  end

  def test_a_nested_decoy_cannot_replace_a_block_passed_through_send
    source = <<~RUBY
      Fmspec.define(:nested_send_decoy) do
        state :n, int(0..1), initial: 0
        send(:invariant_ast, :i) do |s| decoy = -> { invariant_ast(:i) { |x| true } }; s.n > 0 end
      end
    RUBY
    error = with_source(source) { |path| assert_raises(Fmspec::BuildError) { evaluate(path) } }
    assert_match(/複数のブロックが同じ行で始まります/, error.message)
  end

  def test_a_one_line_definition_can_contain_an_invariant
    source = <<~RUBY
      Fmspec.define(:inline) { state :n, int(0..1), initial: 0; invariant_ast(:i) { |s| s.n > 0 } }
    RUBY
    model = with_source(source) { |path| evaluate(path) }
    assert_equal({ "gt" => [{ "var" => 0 }, { "int" => 0 }] }, model.to_ir["invariants"][0]["expr"])
  end

  def test_an_unrelated_block_argument_on_the_same_line_is_allowed
    source = <<~RUBY
      Fmspec.define(:unrelated_block) do
        state :n, int(0..1), initial: 0
        unused = proc { |_value| true }
        invariant_ast(:i) { |s| s.n > 0 }; [].each(&unused)
      end
    RUBY
    model = with_source(source) { |path| evaluate(path) }
    assert_equal({ "gt" => [{ "var" => 0 }, { "int" => 0 }] }, model.to_ir["invariants"][0]["expr"])
  end

  def test_ambiguous_source_is_rejected
    source = <<~RUBY
      Fmspec.define(:ambiguous) do
        state :n, int(0..3), initial: 0
        invariant_ast(:i) { |s| s.n >= 0 }; invariant_ast(:i) { |s| s.n <= 3 }
      end
    RUBY
    error = with_source(source) { |path| assert_raises(Fmspec::BuildError) { evaluate(path) } }
    assert_match(/複数のブロックが同じ行で始まります/, error.message)
  end

  def test_unreadable_source_and_parse_failures_are_rejected
    error = assert_raises(Fmspec::BuildError) do
      eval(<<~RUBY, binding, "(generated)", 1)
        Fmspec.define(:m) do
          state :n, int(0..3), initial: 0
          invariant_ast(:i) { |s| s.n >= 0 }
        end
      RUBY
    end
    assert_match(/ブロックのソースを読めない/, error.message)

    source = <<~RUBY
      proc do
        Fmspec.define(:m) do
          state :n, int(0..3), initial: 0
          invariant_ast(:i) { |s| s.n >= 0 }
        end
      end
    RUBY
    error = with_source(source) do |path|
      definition = evaluate(path)
      File.write(path, "Fmspec.define(:broken) do\n")
      assert_raises(Fmspec::BuildError) { definition.call }
    end
    assert_match(/構文解析に失敗しました/, error.message)
  end

  def test_with_reuses_the_original_source_snapshot
    source = <<~RUBY
      Fmspec.define(:snapshot) do
        constant :limit, 2
        state :n, int(0..3), initial: 0
        invariant_ast(:i) { |s| s.n >= 0 }
      end
    RUBY
    with_source(source) do |path|
      model = evaluate(path)
      original = JSON.generate(model.to_ir)
      File.write(path, source.sub("s.n >= 0", "s.n <= s.limit"))
      assert_equal({ "ge" => [{ "var" => 0 }, { "int" => 0 }] }, model.with(limit: 3).to_ir["invariants"][0]["expr"])
      assert_equal original, JSON.generate(model.to_ir)

      reloaded = evaluate(path)
      assert_equal({ "le" => [{ "var" => 0 }, { "const" => "limit" }] }, reloaded.to_ir["invariants"][0]["expr"])
    end
  end

  def test_with_uses_the_original_source_for_a_conditional_declaration
    source = <<~RUBY
      Fmspec.define(:conditional_snapshot) do
        enabled = constant :enabled, false
        state :n, int(0..1), initial: 0
        invariant_ast(:i) { |s| s.n > 0 } if enabled
      end
    RUBY
    with_source(source) do |path|
      model = evaluate(path)
      assert_empty model.to_ir["invariants"]
      File.write(path, source.sub("s.n > 0", "true"))

      rebuilt = model.with(enabled: true)
      assert_equal({ "gt" => [{ "var" => 0 }, { "int" => 0 }] }, rebuilt.to_ir["invariants"][0]["expr"])
      assert_equal :violated, rebuilt.check.status
    end
  end

  def test_ast_and_tracing_tickets_have_the_same_meaning
    tracing = TestModels.tickets
    ast = TestModels.tickets_ast
    assert_equal tracing.check.status, ast.check.status
    assert_equal tracing.check.visited_states, ast.check.visited_states
    assert_equal tracing.with(capacity: 4).check.status, ast.with(capacity: 4).check.status

    constants = ast.to_ir["constants"].to_h { |constant| [constant["name"], constant["value"]] }
    inline = ->(node) do
      case node
      when Hash
        return constants.fetch(node["const"]) if node.keys == ["const"]
        node.transform_values { |value| inline.call(value) }
      when Array then node.map { |value| inline.call(value) }
      else node
      end
    end
    tracing_expr = tracing.to_ir["invariants"][0]["expr"]
    ast_expr = inline.call(ast.to_ir["invariants"][0]["expr"])
    assert_equal tracing_expr, ast_expr

    violated = TestModels.tickets_ast(guarded: false).check
    assert_equal :violated, violated.status
    assert_equal "capacity_respected", violated.property["name"]
    assert_equal File.expand_path("models.rb", __dir__), violated.property["source"]["file"]
    assert_match(/不変条件 capacity_respected の違反\n  定義: .*models\.rb:\d+/, violated.to_s)
  end

  def test_short_circuit_and_ite_keep_the_ir_evaluation_boundaries
    assert_equal :violated, check_ast {
      invariant_ast(:i) { |_s| false && (1 / 0).eq(0) }
    }
    assert_equal :error, check_ast {
      invariant_ast(:i) { |_s| true && (1 / 0).eq(0) }
    }
    assert_equal :verified, check_ast {
      invariant_ast(:i) { |_s| true || (1 / 0).eq(0) }
    }
    assert_equal :error, check_ast {
      invariant_ast(:i) { |_s| false || (1 / 0).eq(0) }
    }
    assert_equal :verified, check_ast {
      invariant_ast(:i) { |_s| ite(false, (1 / 0).eq(0), true) }
    }
    assert_equal :error, check_ast {
      invariant_ast(:i) { |_s| ite(true, (1 / 0).eq(0), true) }
    }
  end

  def test_bounded_state_arithmetic_is_not_clipped_and_overflow_is_an_evaluation_error
    bounded = Fmspec.define(:bounded) do
      state :n, int(0..1), initial: 1
      invariant_ast(:grows) { |s| s.n + 2 > s.n }
    end
    assert_equal :verified, bounded.check.status

    overflow = Fmspec.define(:overflow) do
      state :n, int(Fmspec::I64_MAX..Fmspec::I64_MAX), initial: Fmspec::I64_MAX
      invariant_ast(:overflows) { |s| s.n + 1 > 0 }
    end
    assert_equal :error, overflow.check.status
  end

  def test_boolean_and_enum_constants_can_be_overridden
    model = Fmspec.define(:typed_constants) do
      color = enum(:color, :red, :green)
      constant :enabled, false
      constant :default, color, :red
      state :c, color, initial: :red
      invariant_ast(:i) { |s| s.enabled || s.c != s.default }
    end

    assert_equal :violated, model.check.status
    assert_equal :verified, model.with(enabled: true).check.status
    assert_equal :verified, model.with(default: :green).check.status
    assert_equal({ "bool" => true }, model.with(enabled: true).to_ir["constants"][0]["value"])
    assert_equal({ "enum" => { "type" => "color", "variant" => "green" } },
                 model.with(default: :green).to_ir["constants"][1]["value"])
  end

  def test_invariants_can_be_selected_and_overridden_constants_are_checked
    model = Fmspec.define(:capacity) do
      constant :capacity, 3
      state :sold, int(0..4), initial_in: 0..3
      invariant_ast(:within_capacity) { |s| s.sold <= s.capacity }
      invariant_ast(:always_false) { |_s| false }
    end
    assert_equal :verified, model.check(invariants: [:within_capacity]).status
    assert_equal :violated, model.check.status
    assert_equal "always_false", model.check.property["name"]

    overridden = model.with(capacity: 1)
    assert_equal :violated, overridden.check(invariants: [:within_capacity]).status
    assert_equal "within_capacity", overridden.check(invariants: [:within_capacity]).property["name"]
    assert_equal({ "const" => "capacity" }, overridden.to_ir["invariants"][0]["expr"]["le"][1])
    assert_equal({ "int" => 1 }, overridden.to_ir["constants"][0]["value"])
  end
end
