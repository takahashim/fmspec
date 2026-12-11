# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"
require "tmpdir"

# Prism の構文木から不変条件を作る試行 API（git の履歴の docs/plans/invariant_ast.md の v0）。
# ブロックを実行せず、型と構文を構築時に検査する。
class InvariantAstTest < Minitest::Test
  # 不変条件の期待するIR。トレーシング版（構文木から作る版より前の、ブロックを実行して式を作る書き方）で
  # 同じ不変条件を書いたときのIRを、トレーシング版を削除する前に写したもの。
  EXPECTED = JSON.parse(File.read(File.expand_path("fixtures/invariant_ast/expected_invariants.json", __dir__)))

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

  # 複合型の状態変数とプロセスを持つモデル。
  def composite(&block)
    Fmspec.define(:composite) do
      color = enum(:color, :red, :green)
      state :m, map_of(color, int(0..2)), initial: { red: 0, green: 1 }
      state :l, list_of(int(0..2), max: 2), initial: [1]
      state :r, record(x: int(0..2), tag: color), initial: { x: 0, tag: :red }
      state :t, tuple(int(0..2), color), initial: [1, :red]
      state :o, option(color), initial: nil
      state :set, set_of(color), initial: Set[:red]
      state :n, int(0..2), initial: 0
      constant :origin, tuple(int(0..2), color), [0, :red]
      process :worker, count: 2 do |_id|
        local :holding, bool, initial: false
        step(:take) { |_s| update(:holding) { true } }
        step(:drop) { |_s| update(:holding) { false } }
      end
      instance_eval(&block)
    end
  end

  # 式の変換の誤り。不変条件名と、ファイルの行と列が付く。`model` は、宣言を置くモデル（base か composite）。
  def rejected(pattern, model = :base, &block)
    error = assert_raises(Fmspec::BuildError) { send(model, &block) }
    assert_match pattern, error.message
    assert_match(/invariant \S+: #{Regexp.escape(__FILE__)}:\d+:\d+: /, error.message)
    error
  end

  # 宣言の形の誤り（ブロックの特定など）。不変条件名と、宣言の位置が付く。
  def refused(pattern, &block)
    error = assert_raises(Fmspec::BuildError) { base(&block) }
    assert_match pattern, error.message
    assert_match(/invariant \S+: #{Regexp.escape(__FILE__)}:\d+: /, error.message)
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

  def exprs(model) = model.to_ir["invariants"].map { |invariant| invariant["expr"] }

  # 宣言を呼び出し側から受け取って、モデルを検査する。式ではなく宣言ごと渡すので、
  # ブロックは invariant に直接付いたままになる（式を受け取るテスト用の部品の、AST版での書き方）。
  def check_ast(&block)
    Fmspec.define(:m) do
      state :n, int(0..0), initial: 0
      state :big, int(0..Fmspec::I64_MAX), initial: Fmspec::I64_MAX
      instance_eval(&block)
    end.check.status
  end

  def test_operators_become_the_matching_ir_nodes
    model = base do
      invariant(:arithmetic) { |s| s.n + 2 * 3 - 4 / 2 % 3 >= -1 }
      invariant(:relational) { |s| s.n < 3 && s.n <= 3 && s.n > 0 && s.n >= 0 }
      invariant(:eq) { |s| s.n == 1 }
      invariant(:ne) { |s| s.n != 1 }
      invariant(:logic) { |s| !(s.n < 0) && s.on || false }
      invariant(:conditional) { |s| (s.on ? s.n : 0) == 0 }
      invariant(:boolean) { |s| s.on == true }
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
    expected = [arithmetic, relational, { "eq" => [n, one] }, { "ne" => [n, one] }, logic, conditional,
                { "eq" => [on, { "bool" => true }] }]
    assert_equal expected, exprs(model)
    assert_equal %w[arithmetic relational eq ne logic conditional boolean],
                 model.to_ir["invariants"].map { |invariant| invariant["name"] }
  end

  def test_state_and_constant_names_can_match_operator_methods
    model = Fmspec.define(:operator_names) do
      state :n, int(0..3), initial: 0
      state :eq, bool, initial: false
      state :ite, bool, initial: true
      constant :+, 1
      invariant(:state_eq) { |s| s.eq && s.ite }
      invariant(:constant_plus) { |s| s.n == const(:+) }
    end

    assert_equal [
      { "all" => [{ "var" => 1 }, { "var" => 2 }] },
      { "eq" => [{ "var" => 0 }, { "const" => "+" }] }
    ], exprs(model)
    assert_equal({ "name" => "+", "value" => { "int" => 1 } }, model.to_ir["constants"][0].slice("name", "value"))
  end

  def test_declared_names_must_be_written_as_state_references
    [
      -> { state :"job[0].pc", int(0..1), initial: 0 },
      -> { ghost :"a.b", bool, initial: false },
      -> { constant :"a b", 1 },
      -> { state :"x=", bool, initial: false }
    ].each do |declare|
      error = assert_raises(Fmspec::BuildError) do
        Fmspec.define(:bad_names) do
          instance_exec(&declare)
          state :n, int(0..1), initial: 0
        end
      end
      assert_match(/(state variable|constant) name ".*" cannot be written as s\..* in an expression block\. Use letters, digits and _/, error.message)
    end

    error = assert_raises(Fmspec::BuildError) do
      Fmspec.define(:bad_local) do
        process(:job, count: 1) do |_id|
          local :"a.b", bool, initial: false
          step(:run) { |s| update(:"a.b") { true } }
        end
      end
    end
    assert_match(/process job: local variable name "a\.b" cannot be written as s\.a\.b in an expression block\. Use letters, digits and _/, error.message)
  end

  def test_constants_are_named_ir_references
    model = base do
      invariant(:constants) { |s| s.n <= const(:limit) && const(:enabled) && s.c == const(:default) }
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
      invariant(:right) { |s| s.c == :red }
      invariant(:left) { |s| :green != s.c }
      invariant(:other_type) { |s| (:red) == s.other }
    end

    red = { "enum" => { "type" => "color", "variant" => "red" } }
    green = { "enum" => { "type" => "color", "variant" => "green" } }
    shade_red = { "enum" => { "type" => "shade", "variant" => "red" } }
    c = { "var" => 2 }
    other = { "var" => 3 }
    assert_equal [{ "eq" => [c, red] }, { "ne" => [green, c] }, { "eq" => [shade_red, other] }], exprs(model)
  end

  def test_unknown_ambiguous_and_mismatched_enum_labels_are_rejected
    rejected(/enum color has no label :blue \(:red, :green\)/) do
      invariant(:i) { |s| s.c == :blue }
    end
    rejected(/when both sides are literals of undecided type, the type to compare cannot be decided/) do
      invariant(:i) { |_s| :red == :green }
    end
    rejected(/eq: compares expressions of the same type/) do
      invariant(:i) { |s| s.c == s.other }
    end
    rejected(/the Enum label :red cannot be compared with an expression of int/) do
      invariant(:i) { |s| s.n == :red }
    end
    rejected(/Enum label :red can be written only where the type is decided by the other side \(operands of == and !=, a Map index, an argument of include\?, a branch of an if whose other branch is an expression\)/) do
      invariant(:i) { |_s| :red }
    end
    rejected(/an if whose branches are both literals of undecided type can be written only where the type is decided by the other side \(operands of == and !=, a Map index, an argument of include\?, a branch of an if whose other branch is an expression\)/) do
      invariant(:i) { |s| s.on ? :red : :green }
    end
  end

  # 外側のローカル変数は、整数、シンボル、true、false の値だけをリテラルとして埋め込む（構築時の値）。
  # それ以外の値は取り込めない。引数で値を渡す書き方もない。
  def test_outer_values_are_not_captured
    empty = "0"
    rejected(/the value of local variable empty \(String\) cannot be embedded\. Only integers, symbols, true, false, nil, Sets of those \(other than nil\), and Hashes with symbol keys and such values can be embedded/) do
      invariant(:i) { |s| s.n == empty }
    end
    refused(/invariant takes only a name\. Declare outer values with constant and refer to them with const\(:name\)/) do
      invariant(:i, capture: { empty: empty }) { |s| s.n == empty }
    end
    refused(/invariant takes only a name\. Declare outer values with constant and refer to them with const\(:name\)/) do
      invariant(:i, :j) { |s| s.n == 0 }
    end
    rejected(/s is the state\. Use s\.name for a state variable and const\(:name\) for a constant/) do
      invariant(:i) { |s| s }
    end
  end

  def test_type_errors_are_reported_at_the_ast_node
    rejected(/\+: an expression of int is required, but this is an expression of bool/) do
      invariant(:i) { |s| s.n + s.on > 0 }
    end
    rejected(/<: an expression of int is required, but this is an expression of bool/) do
      invariant(:i) { |s| s.on < 1 }
    end
    rejected(/&&: an expression of bool is required, but this is an expression of int/) do
      invariant(:i) { |s| s.n > 0 && s.n }
    end
    rejected(/\|\|: an expression of bool is required, but this is an expression of int/) do
      invariant(:i) { |s| s.on || s.n }
    end
    rejected(/!: an expression of bool is required, but this is an expression of int/) do
      invariant(:i) { |s| !s.n }
    end
    rejected(/condition of if: an expression of bool is required, but this is an expression of int/) do
      invariant(:i) { |s| (s.n ? 1 : 2) == 1 }
    end
    rejected(/if: both branches must have the same type \(int and bool\)/) do
      invariant(:i) { |s| (s.on ? 1 : true) == 1 }
    end
    rejected(/eq: compares expressions of the same type/) do
      invariant(:i) { |s| s.n == s.on }
    end
    rejected(/body of invariant i: an expression of bool is required, but this is an expression of int/) do
      invariant(:i) { |s| s.n + 1 }
    end
    rejected(/integer literal does not fit in a signed 64\-bit integer: 9223372036854775808/) do
      invariant(:i) { |_s| 9223372036854775808 > 0 }
    end
  end

  def test_type_error_points_to_the_operand
    source_line = __LINE__ + 4
    column = "        invariant(:i) { |s| s.n + ".length + 1
    error = assert_raises(Fmspec::BuildError) do
      base do
        invariant(:i) { |s| s.n + s.on > 0 }
      end
    end
    assert_match(/invariant i: #{Regexp.escape(__FILE__)}:#{source_line}:#{column}: \+: an expression of int is required, but this is an expression of bool/,
                 error.message)
  end

  def test_unsupported_syntax_is_rejected
    rejected(/assignment cannot be used/) do
      invariant(:i) { |_s| value = true }
    end
    rejected(/Ruby constants cannot be referenced in the form A::B\. Declare it with constant, or refer to it by name only/) do
      invariant(:i) { |_s| Fmspec::I64_MAX > 0 }
    end
    # if は式として書き、else を必ず書く。ite は取り除いた。
    rejected(/write else in if\. An if without else has no value when the condition is false/) do
      invariant(:i) do |s|
        if s.on
          true
        end
      end
    end
    rejected(/write else in if\. An if without else has no value when the condition is false/) do
      invariant(:i) do |s|
        if s.on
          true
        elsif s.n > 0
          false
        end
      end
    end
    rejected(/a postfix if cannot be used\. Write if condition \.\.\. else \.\.\. end, or condition \? true_value : false_value/) do
      invariant(:i) { |s| true if s.on }
    end
    rejected(/each branch of if is a single expression/) do
      invariant(:i) do |s|
        if s.on
          s.n > 0
          true
        else
          false
        end
      end
    end
    rejected(/unless cannot be used\. Use if condition \.\.\. else \.\.\. end/) do
      invariant(:i) { |s| unless s.on then true else false end }
    end
    rejected(/case cannot be used\. Use if condition \.\.\. elsif condition \.\.\. else \.\.\. end/) do
      invariant(:i) { |s| case s.n when 0 then true else false end }
    end
    rejected(/the call ite cannot be used\. Ruby helpers cannot be called\. Available: integer operations \(\+ \- \* \/ %\), comparisons \(< <= > >= == !=\), &&, \|\|, !, if and the conditional operator, implies, some, min, max, all, any, forall, exists, const, \[\], some\?, none\?, include\?, empty\?, size, first, last, pop, shift, unwrap, keys, add, push, delete, key\?, put, union, intersection, difference, subset\?/) do
      invariant(:i) { |s| ite(s.on, true, false) }
    end
    rejected(/the method call map cannot be used\. Available: integer operations \(\+ \- \* \/ %\), comparisons \(< <= > >= == !=\), &&, \|\|, !, if and the conditional operator, implies, some, min, max, all, any, forall, exists, const, \[\], some\?, none\?, include\?, empty\?, size, first, last, pop, shift, unwrap, keys, add, push, delete, key\?, put, union, intersection, difference, subset\?/) do
      invariant(:i) do |s|
        [s.n].map { |x| x > 0 }.first
      end
    end
    rejected(/the call acceptable cannot be used\. Ruby helpers cannot be called\. Available: integer operations \(\+ \- \* \/ %\), comparisons \(< <= > >= == !=\), &&, \|\|, !, if and the conditional operator, implies, some, min, max, all, any, forall, exists, const, \[\], some\?, none\?, include\?, empty\?, size, first, last, pop, shift, unwrap, keys, add, push, delete, key\?, put, union, intersection, difference, subset\?/) do
      invariant(:i) { |s| acceptable(s.n == 0) }
    end
    rejected(/and cannot be used\. Use &&/) do
      invariant(:i) { |s| s.on and true }
    end
    rejected(/or cannot be used\. Use \|\|/) do
      invariant(:i) { |s| s.on or true }
    end
    rejected(/not cannot be used\. Use !/) do
      invariant(:i) { |s| not s.on }
    end
    rejected(/&\. cannot be used/) do
      invariant(:i) { |s| s&.n == 0 }
    end
    rejected(/undefined state variable: missing/) do
      invariant(:i) { |s| s.missing == 0 }
    end
    rejected(/the method call limit cannot be used\. Available: integer operations \(\+ \- \* \/ %\), comparisons \(< <= > >= == !=\), &&, \|\|, !, if and the conditional operator, implies, some, min, max, all, any, forall, exists, const, \[\], some\?, none\?, include\?, empty\?, size, first, last, pop, shift, unwrap, keys, add, push, delete, key\?, put, union, intersection, difference, subset\?/) do
      invariant(:i) { |s| self.limit == s.n }
    end
    rejected(/write \- as a prefix operator \(e\.g\. \-a\)/) do
      invariant(:i) { |s| s.n.-@ <= 0 }
    end
    rejected(/the method call n cannot be used\. Available: integer operations \(\+ \- \* \/ %\), comparisons \(< <= > >= == !=\), &&, \|\|, !, if and the conditional operator, implies, some, min, max, all, any, forall, exists, const, \[\], some\?, none\?, include\?, empty\?, size, first, last, pop, shift, unwrap, keys, add, push, delete, key\?, put, union, intersection, difference, subset\?/) do
      invariant(:i) { |s| (s).n >= 0 }
    end
    rejected(/the state reference s\.n takes neither arguments nor a block/) do
      invariant(:i) { |s| s.n() >= 0 }
    end
    rejected(/lambda cannot be used/) do
      invariant(:i) { |s| -> { s.on } }
    end
  end

  # 1つの演算には書き方を1つだけ与える。
  def test_each_operation_has_one_spelling
    rejected(/eq cannot be used\. Use ==/) do
      invariant(:i) { |s| s.n.eq(1) }
    end
    rejected(/ne cannot be used\. Use !=/) do
      invariant(:i) { |s| s.n.ne(1) }
    end
    rejected(/not_ cannot be used\. Use !/) do
      invariant(:i) { |s| s.on.not_ }
    end
    rejected(/write \+ as an operator \(e\.g\. a \+ b\)/) do
      invariant(:i) { |s| s.n.+(1) == 1 }
    end
    rejected(/write < as an operator \(e\.g\. a < b\)/) do
      invariant(:i) { |s| s.n.<(2) }
    end
    rejected(/write == as an operator \(e\.g\. a == b\)/) do
      invariant(:i) { |s| s.n.==(1) }
    end
    rejected(/write ! as a prefix operator \(e\.g\. !a\)/) do
      invariant(:i) { |s| s.on.! }
    end
  end

  def test_the_block_must_have_one_regular_positional_parameter
    rejected(/the block takes one ordinary positional parameter \(e\.g\. \|s\|\)/) do
      invariant(:i) { true }
    end
    rejected(/the block takes one ordinary positional parameter \(e\.g\. \|s\|\)/) do
      invariant(:i) { |s, other| true }
    end
    rejected(/the block takes one ordinary positional parameter \(e\.g\. \|s\|\)/) do
      invariant(:i) { |s = nil| true }
    end
    rejected(/the block takes one ordinary positional parameter \(e\.g\. \|s\|\)/) do
      invariant(:i) { |s, *rest| true }
    end
    rejected(/the block takes one ordinary positional parameter \(e\.g\. \|s\|\)/) do
      invariant(:i) { |s, value: 1| true }
    end
    rejected(/the block takes one ordinary positional parameter \(e\.g\. \|s\|\)/) do
      invariant(:i) { |(s)| true }
    end
    rejected(/the block takes one ordinary positional parameter \(e\.g\. \|s\|\)/) do
      invariant(:i) { |s, &block| true }
    end
    rejected(/the block takes one ordinary positional parameter \(e\.g\. \|s\|\)/) do
      invariant(:i) { |s; local| true }
    end
    rejected(/the block takes one ordinary positional parameter \(e\.g\. \|s\|\)/) do
      invariant(:i) { it.n >= 0 }
    end
  end

  def test_the_body_must_be_one_expression
    rejected(/the body of the block is a single expression \(it has 2 statements\)/) do
      invariant(:i) do |s|
        s.n >= 0
        s.n <= 3
      end
    end
    rejected(/write a single expression inside parentheses/) do
      invariant(:i) { |s| (s.n >= 0; s.n <= 3) }
    end
    rejected(/the body of the block is a single expression \(it has 0 statements\)/) do
      invariant(:i) { |_s| }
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
        invariant(:i) { |s| test.acceptable(s.n == 0) }
      end
    end
    assert_match(/the method call acceptable cannot be used\. Available: integer operations \(\+ \- \* \/ %\), comparisons \(< <= > >= == !=\), &&, \|\|, !, if and the conditional operator, implies, some, min, max, all, any, forall, exists, const, \[\], some\?, none\?, include\?, empty\?, size, first, last, pop, shift, unwrap, keys, add, push, delete, key\?, put, union, intersection, difference, subset\?/, error.message)
    assert_equal 0, test.acceptable_calls

    # 受理する式でも、ブロックは実行しない。
    executed = false
    base do
      invariant(:i) { |s| (executed = true) && s.on } rescue nil
    end
    refute executed
  end

  def test_source_location_and_mixed_duplicate_names
    line = __LINE__ + 2
    model = base do
      invariant(:i) { |s| s.n >= 0 }
    end
    source = model.to_ir["invariants"][0]["source"]
    assert_equal({ "file" => __FILE__, "line" => line }, source)

    error = assert_raises(Fmspec::BuildError) do
      base do
        invariant(:i) { |s| s.n >= 0 }
        invariant(:i) { |s| s.n >= 0 }
      end
    end
    assert_match(/invariant i is already defined as invariant/, error.message)
  end

  # ブロックの特定。ブロックを直接持つ呼び出しが invariant でなければ拒否する。
  def test_the_block_must_be_attached_directly_to_invariant_ast
    condition = proc { |s| s.n >= 0 }
    refused(/the block is not attached directly to invariant/) do
      invariant(:i, &condition)
    end
    arrow = ->(s) { s.n >= 0 }
    refused(/the loaded source has no block with the same range starting at \S+\.rb:\d+(?::\d+)?\. Attach the block directly to the declaration method\. A separately built Proc passed with &, send, an alias, or a wrapper method cannot be used/) do
      invariant(:i, &arrow)
    end
    refused(/cannot read the source of the block, so it cannot be converted to a syntax tree/) do
      invariant(:i, &:itself)
    end
    refused(/the block is not attached directly to invariant \(it is attached to send\)\. Attach the block directly to the declaration method\. A separately built Proc passed with &, send, an alias, or a wrapper method cannot be used/) do
      send(:invariant, :i) { |s| s.n >= 0 }
    end
    refused(/the block is not attached directly to invariant \(it is attached to public_send\)\. Attach the block directly to the declaration method\. A separately built Proc passed with &, send, an alias, or a wrapper method cannot be used/) do
      public_send(:invariant, :i) { |s| s.n >= 0 }
    end
    refused(/the block is not attached directly to invariant \(it is attached to checked\)\. Attach the block directly to the declaration method\. A separately built Proc passed with &, send, an alias, or a wrapper method cannot be used/) do
      define_singleton_method(:checked) { |name, &body| invariant(name, &body) }
      checked(:i) { |s| s.n >= 0 }
    end
    refused(/the block is not attached directly to invariant \(it is attached to aliased\)\. Attach the block directly to the declaration method\. A separately built Proc passed with &, send, an alias, or a wrapper method cannot be used/) do
      singleton_class.alias_method(:aliased, :invariant)
      aliased(:i) { |s| s.n >= 0 }
    end
    refused(/call invariant without a receiver/) do
      self.invariant(:i) { |s| s.n >= 0 }
    end
    assert_raises(Fmspec::BuildError) { base { invariant(:i) } }
  end

  def test_the_name_must_be_a_symbol_literal
    name = :i
    refused(/invariant takes a single symbol literal, the name of the invariant/) do
      invariant(name) { |s| s.n >= 0 }
    end
    refused(/the name of the invariant must be a symbol literal: "i"/) do
      invariant("i") { |s| s.n >= 0 }
    end
    refused(/invariant takes a single symbol literal, the name of the invariant/) do
      invariant(:"#{name}") { |s| s.n >= 0 }
    end
    assert_raises(Fmspec::BuildError) do
      base do
        %i[a b].each { |each| invariant(each) { |s| s.n >= 0 } }
      end
    end
  end

  # 同じ行に別のブロックを並べても、渡したブロックとは別のブロックを変換しない。
  def test_a_decoy_block_on_the_same_line_is_never_converted
    decoys = [
      "decoy = -> { invariant(:i) { |s| true } }; condition = proc { |s| s.n > 0 }; invariant(:i, &condition)",
      "decoy = -> { invariant(:i) { |s| true } }; send(:invariant, :i) { |s| s.n > 0 }",
      "send(:invariant, :i) do |s| decoy = -> { invariant(:i) { |x| true } }; s.n > 0 end",
      "send(:invariant, :i, &(proc { |s| s.n > 0 })); (invariant(:i) { |s| true }) if false"
    ]
    decoys.each do |line|
      source = <<~RUBY
        Fmspec.define(:decoy) do
          state :n, int(0..1), initial: 0
          #{line}
        end
      RUBY
      error = with_source(source) { |path| assert_raises(Fmspec::BuildError, line) { evaluate(path) } }
      assert_match(/the block is not attached directly to invariant/, error.message, line)
    end
  end

  def test_declarations_on_the_same_line_are_told_apart
    source = <<~RUBY
      Fmspec.define(:same_line) { state :n, int(0..3), initial: 0; invariant(:a) { |s| s.n >= 0 }; invariant(:b) { |s| s.n <= 3 } }
    RUBY
    model = with_source(source) { |path| evaluate(path) }
    assert_equal %w[a b], model.to_ir["invariants"].map { |invariant| invariant["name"] }
    assert_equal [{ "ge" => [{ "var" => 0 }, { "int" => 0 }] }, { "le" => [{ "var" => 0 }, { "int" => 3 }] }], exprs(model)

    source = <<~RUBY
      Fmspec.define(:unrelated_block) do
        state :n, int(0..1), initial: 0
        unused = proc { |_value| true }
        [1].each { |_x| unused }; invariant(:i) { |s| s.n > 0 }; [].each(&unused)
      end
    RUBY
    model = with_source(source) { |path| evaluate(path) }
    assert_equal [{ "gt" => [{ "var" => 0 }, { "int" => 0 }] }], exprs(model)
  end

  # ブロックの範囲（CRuby の命令列の内部形式）が、Prism の BlockNode の範囲と一致すること。
  # Ruby の版が変わってこの対応が崩れたら、ここで分かる。
  def test_the_code_range_of_a_block_matches_the_prism_block_node
    source = <<~RUBY
      take = ->(&block) { block }
      [
        take.call { |s| s.a < 0 }, take.call { |s| true },
        take.call do |s|
          s.b &&
            s.c
        end,
        take.call { |s| s.日本語 == "é" }, take.call { |s| s.after }
      ]
    RUBY
    with_source(source) do |path|
      blocks = evaluate(path)
      nodes = []
      collect = lambda do |node|
        nodes << node if node.is_a?(Prism::BlockNode)
        node.compact_child_nodes.each(&collect)
      end
      collect.call(Prism.parse(File.binread(path)).value)
      ranges = nodes.map { |node| Fmspec::InvariantAST::Locator.range_of(node) }

      assert_equal 5, blocks.length
      assert_equal 5, ranges.uniq.length
      assert_equal ranges, blocks.map { |block| Fmspec::InvariantAST::Locator.code_range(block) }
    end
  end

  def test_blocks_without_a_readable_source_are_rejected
    error = assert_raises(Fmspec::BuildError) do
      eval(<<~RUBY, binding, "(generated)", 1)
        Fmspec.define(:m) do
          state :n, int(0..3), initial: 0
          invariant(:i) { |s| s.n >= 0 }
        end
      RUBY
    end
    assert_match(/cannot read the source of the block, so it cannot be converted to a syntax tree/, error.message)

    # 宣言のブロックは、Fmspec.define のブロックと同じファイルに書く。
    source = <<~RUBY
      ->(declare) do
        Fmspec.define(:m) do
          state :n, int(0..3), initial: 0
          instance_eval(&declare)
        end
      end
    RUBY
    error = with_source(source) do |path|
      assert_raises(Fmspec::BuildError) { evaluate(path).call(proc { invariant(:i) { |s| s.n >= 0 } }) }
    end
    assert_match(/cannot read the source of the block, so it cannot be converted to a syntax tree.* Write the block of invariant in the same file as the Fmspec\.define block/, error.message)
  end

  # 読み込みから定義までの間にソースが変わると、写しは読み込んだ内容と合わない。
  def test_a_source_changed_before_the_definition_is_rejected_when_detectable
    source = <<~RUBY
      proc do
        Fmspec.define(:m) do
          state :n, int(0..3), initial: 0
          invariant(:i) { |s| s.n >= 0 }
        end
      end
    RUBY
    error = with_source(source) do |path|
      definition = evaluate(path)
      File.write(path, "Fmspec.define(:broken) do\n")
      assert_raises(Fmspec::BuildError) { definition.call }
    end
    assert_match(/failed to parse\. unexpected end\-of\-input, assuming it is closing the parent top level context/, error.message)

    error = with_source(source) do |path|
      definition = evaluate(path)
      File.write(path, "# 行を足す\n#{source}")
      assert_raises(Fmspec::BuildError) { definition.call }
    end
    assert_match(/the loaded source has no block with the same range starting at \S+\.rb:\d+(?::\d+)?\. Attach the block directly to the declaration method\. A separately built Proc passed with &, send, an alias, or a wrapper method cannot be used/, error.message)
  end

  def test_with_reuses_the_original_source_snapshot
    source = <<~RUBY
      Fmspec.define(:snapshot) do
        constant :limit, 2
        state :n, int(0..3), initial: 0
        invariant(:i) { |s| s.n >= 0 }
      end
    RUBY
    with_source(source) do |path|
      model = evaluate(path)
      original = JSON.generate(model.to_ir)
      File.write(path, source.sub("s.n >= 0", "s.n <= 0"))
      assert_equal({ "ge" => [{ "var" => 0 }, { "int" => 0 }] }, model.with(limit: 3).to_ir["invariants"][0]["expr"])
      assert_equal [{ "ge" => [{ "var" => 0 }, { "int" => 0 }] }], model.sweep(limit: [1, 2]) { |rebuilt| exprs(rebuilt)[0] }.map(&:last).uniq
      assert_equal original, JSON.generate(model.to_ir)

      reloaded = evaluate(path)
      assert_equal({ "le" => [{ "var" => 0 }, { "int" => 0 }] }, reloaded.to_ir["invariants"][0]["expr"])
    end
  end

  def test_with_uses_the_original_source_for_a_conditional_declaration
    source = <<~RUBY
      Fmspec.define(:conditional_snapshot) do
        enabled = constant :enabled, false
        state :n, int(0..1), initial: 0
        invariant(:i) { |s| s.n > 0 } if enabled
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

  # git の履歴の docs/plans/invariant_ast_rewrite.md で「v0 で書ける」とした8件と、含意を足せば書ける2件（26番、28番）。
  # 期待するIRは、トレーシング版で同じ不変条件を書いたときのIR（EXPECTED）である。
  # 定数を参照する30番だけは、リテラルが名前参照に変わる。
  def test_the_rewritable_invariants_match_the_expected_ir
    model = Fmspec.define(:rewrite) do
      status = enum(:status, :pending, :paid, :cancelled)
      state :charges, int(0..2), initial: 0
      state :mails, int(0..2), initial: 0
      state :big, int(0..5), initial: 0
      state :fulfillments, int(0..2), initial: 0
      state :balance, int(0..2), initial: 2
      state :withdrawn, int(0..2), initial: 0
      state :sold, int(0..4), initial: 0
      state :status, status, initial: :pending
      constant :capacity, 3

      invariant(:a02) { |s| s.charges <= 1 }
      invariant(:a03) { |s| s.mails <= 1 }
      invariant(:a06) { |s| s.big != 4 }
      invariant(:a24) { |s| s.charges <= 1 }
      invariant(:a25) { |s| s.fulfillments <= 1 }
      invariant(:a26) { |s| implies(s.status == :paid, s.charges == 1) }
      invariant(:a27) { |s| (s.status == :paid) == (s.fulfillments == 1) }
      invariant(:a28) { |s| implies(s.status == :cancelled, s.charges == 0) }
      invariant(:a29) { |s| s.balance + s.withdrawn == 2 }
      invariant(:a30) { |s| s.sold <= const(:capacity) }
    end

    by_name = model.to_ir["invariants"].to_h { |invariant| [invariant["name"], invariant["expr"]] }
    %w[02 03 06 24 25 26 27 28 29].each { |n| assert_equal EXPECTED.fetch(n), by_name.fetch("a#{n}"), n }
    assert_equal({ "le" => [{ "var" => 6 }, { "int" => 3 }] }, EXPECTED.fetch("30"))
    assert_equal({ "le" => [{ "var" => 6 }, { "const" => "capacity" }] }, by_name.fetch("a30"))
  end

  # 定数は名前で参照するので、with で定数を変えて作り直すと、不変条件の意味も変わる。
  def test_ast_tickets_refer_to_constants_by_name
    ast = TestModels.tickets
    assert_equal({ "le" => [{ "var" => 0 }, { "const" => "capacity" }] }, ast.to_ir["invariants"][0]["expr"])
    assert_equal :verified, ast.check.status
    assert_equal :verified, ast.with(capacity: 4).check.status
    assert_equal({ "capacity" => { "int" => 3 } }, ast.to_ir["constants"].to_h { |c| [c["name"], c["value"]] })

    violated = TestModels.tickets_ast(guarded: false).check
    assert_equal :violated, violated.status
    assert_equal "capacity_respected", violated.property["name"]
    assert_equal File.expand_path("models.rb", __dir__), violated.property["source"]["file"]
    assert_match(/不変条件 capacity_respected の違反\n  定義: .*models\.rb:\d+/, violated.to_s)
  end

  def test_short_circuit_and_ite_keep_the_ir_evaluation_boundaries
    assert_equal :violated, check_ast {
      invariant(:i) { |_s| false && 1 / 0 == 0 }
    }
    assert_equal :error, check_ast {
      invariant(:i) { |_s| true && 1 / 0 == 0 }
    }
    assert_equal :verified, check_ast {
      invariant(:i) { |_s| true || 1 / 0 == 0 }
    }
    assert_equal :error, check_ast {
      invariant(:i) { |_s| false || 1 / 0 == 0 }
    }
    assert_equal :verified, check_ast {
      invariant(:i) { |_s| false ? 1 / 0 == 0 : true }
    }
    assert_equal :error, check_ast {
      invariant(:i) { |_s| true ? 1 / 0 == 0 : true }
    }
  end

  # check_test.rb の test_expression_boundaries と同じ8通りの境界を、宣言ごとに書いたもの
  # （git の履歴の docs/plans/invariant_ast_rewrite.md の31番）。
  def test_overflow_boundaries_written_as_separate_declarations
    assert_equal :verified, check_ast {
      invariant(:p) { |s| implies(false, s.big + 1 > 0) }
    }
    assert_equal :error, check_ast {
      invariant(:p) { |s| implies(true, s.big + 1 > 0) }
    }
    assert_equal :verified, check_ast {
      invariant(:p) { |s| false ? s.big + 1 > 0 : true }
    }
    assert_equal :error, check_ast {
      invariant(:p) { |s| true ? s.big + 1 > 0 : true }
    }
    assert_equal :violated, check_ast {
      invariant(:p) { |s| false && s.big + 1 > 0 }
    }
    assert_equal :verified, check_ast {
      invariant(:p) { |s| true || s.big + 1 > 0 }
    }
    assert_equal :error, check_ast {
      invariant(:p) { |s| true && s.big + 1 > 0 }
    }
    assert_equal :error, check_ast {
      invariant(:p) { |s| false || s.big + 1 > 0 }
    }
  end

  def test_bounded_state_arithmetic_is_not_clipped_and_overflow_is_an_evaluation_error
    bounded = Fmspec.define(:bounded) do
      state :n, int(0..1), initial: 1
      invariant(:grows) { |s| s.n + 2 > s.n }
    end
    assert_equal :verified, bounded.check.status

    overflow = Fmspec.define(:overflow) do
      state :n, int(Fmspec::I64_MAX..Fmspec::I64_MAX), initial: Fmspec::I64_MAX
      invariant(:overflows) { |s| s.n + 1 > 0 }
    end
    assert_equal :error, overflow.check.status
  end

  def test_boolean_and_enum_constants_can_be_overridden
    model = Fmspec.define(:typed_constants) do
      color = enum(:color, :red, :green)
      constant :enabled, false
      constant :default, color, :red
      state :c, color, initial: :red
      invariant(:i) { |s| const(:enabled) || s.c != const(:default) }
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
      invariant(:within_capacity) { |s| s.sold <= const(:capacity) }
      invariant(:always_false) { |_s| false }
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

  # ---- v0 の後に足した書き方（含意、複合型、量化、プロセスの状態） ----

  def test_added_vocabulary_matches_the_expected_ir
    model = composite do
      invariant(:a_implies) { |s| implies(s.n > 0, s.n > 1) }
      invariant(:a_map) { |s| s.m[:red] <= s.m[s.t[1]] }
      invariant(:a_list) { |s| s.l[s.n] == s.l[0] }
      invariant(:a_record) { |s| s.r[:tag] == :red && s.r[:x] < 2 }
      invariant(:a_tuple) { |s| s.t != [2, :green] && s.t == const(:origin) }
      invariant(:a_tuple_of_expressions) { |s| s.t == [s.n, s.r[:tag]] }
      invariant(:a_option) { |s| s.o.none? || (s.o.some? && s.o == some(s.r[:tag])) }
      invariant(:a_collections) { |s| s.set.include?(:red) && !s.set.empty? && s.l.include?(1) && !s.m.empty? }
      invariant(:a_forall_type) { |s| forall(:color) { |c| s.m[c] <= 2 } }
      invariant(:a_quantify_in) { |s| forall(s.set) { |c| exists(s.m) { |k| k == c } } && exists(s.l) { |x| x > 0 } }
      invariant(:a_process) { |s| implies(s.worker[0].pc == :take || s.worker[1].holding, !s.worker[1].done) }
    end

    ir = model.to_ir
    constants = ir["constants"].to_h { |constant| [constant["name"], constant["value"]] }
    by_name = ir["invariants"].to_h { |invariant| [invariant["name"], invariant["expr"]] }
    names = by_name.keys.grep(/\Aa_/).map { |name| name.delete_prefix("a_") }
    assert_equal 11, names.length
    names.each do |name|
      assert_equal canonical_expr(EXPECTED.fetch(name), constants), canonical_expr(by_name.fetch("a_#{name}"), constants), name
    end

    # 型の決まらないリテラルは、左に書いてもよい。
    left = composite { invariant(:i) { |s| [2, :green] != s.t } }.to_ir["invariants"][0]["expr"]
    assert_equal by_name.fetch("a_tuple")["all"][0]["ne"].reverse, left["ne"]

    # 複合型の定数も名前で参照し、定数の節に型と値を出す。
    assert_equal({ "const" => "origin" }, by_name.fetch("a_tuple")["all"][1]["eq"][1])
    assert_equal [{ "name" => "origin", "type" => { "tuple" => [{ "int" => { "min" => 0, "max" => 2 } }, { "enum" => "color" }] },
                    "value" => { "tuple" => [{ "int" => 0 }, { "enum" => { "type" => "color", "variant" => "red" } }] } }],
                 ir["constants"]
  end

  def test_quantifiers_are_evaluated_over_types_and_collections
    model = composite do
      invariant(:every_value) { |s| forall(:color) { |c| s.m[c] <= 1 } }
      invariant(:some_value) { |s| exists(:color) { |c| s.m[c] == 1 && c == :green } }
      invariant(:nested) { |s| forall(:color) { |a| exists(:color) { |b| a != b } } }
      invariant(:no_large_item) { |s| exists(s.l) { |x| x > 1 } }
    end
    assert_equal :verified, model.check(invariants: %i[every_value some_value nested]).status
    result = model.check
    assert_equal :violated, result.status
    assert_equal "no_large_item", result.property["name"]

    # 束縛変数の名前は、IR では一意な名前に付け替える。
    nested = model.to_ir["invariants"][2]["expr"]
    outer = nested["forall"]["name"]
    inner = nested["forall"]["body"]["exists"]["name"]
    refute_equal outer, inner
    assert_equal({ "ne" => [{ "local" => outer }, { "local" => inner }] }, nested["forall"]["body"]["exists"]["body"])
  end

  def test_implies_and_composite_errors_are_reported
    rejected(/implies: an expression of bool is required, but this is an expression of int/, :composite) do
      invariant(:i) { |s| implies(s.n, true) }
    end
    rejected(/implies takes 2 argument\(s\) \(got 1\)/, :composite) do
      invariant(:i) { |s| implies(s.n > 0) }
    end
    rejected(/implies cannot be used\. Use implies\(a, b\)/, :composite) do
      invariant(:i) { |s| (s.n > 0).implies(s.n > 1) }
    end
    rejected(/key of map: an expression of enum\(color\) is required, but this is an expression of int/, :composite) do
      invariant(:i) { |s| s.m[s.n] == 0 }
    end
    rejected(/enum color has no label :blue \(:red, :green\)/, :composite) do
      invariant(:i) { |s| s.m[:blue] == 0 }
    end
    rejected(/write a record field as a symbol literal/, :composite) do
      invariant(:i) { |s| s.r[s.n] == 0 }
    end
    rejected(/record\(x: int, tag: enum\(color\)\) has no field missing/, :composite) do
      invariant(:i) { |s| s.r[:missing] == 0 }
    end
    rejected(/write the index of a tuple element as an integer literal/, :composite) do
      invariant(:i) { |s| s.t[s.n] == 0 }
    end
    rejected(/the index of tuple\(int, enum\(color\)\) must be an integer from 0 to 1: 5/, :composite) do
      invariant(:i) { |s| s.t[5] == 0 }
    end
    rejected(/\[\] is used on tuple, record, list_of and map_of expressions \(this is int\)/, :composite) do
      invariant(:i) { |s| s.n[0] == 0 }
    end
    rejected(/write \[\] as x\[k\]/, :composite) do
      invariant(:i) { |s| s.m.[](:red) == 0 }
    end
    rejected(/none\? is used on option expressions \(this is int\)/, :composite) do
      invariant(:i) { |s| s.n.none? }
    end
    rejected(/none\? takes neither arguments nor a block/, :composite) do
      invariant(:i) { |s| s.o.none?(1) }
    end
    rejected(/include\? is used on set_of and list_of expressions \(this is map_of\(enum\(color\), int\(0\.\.2\)\)\)/, :composite) do
      invariant(:i) { |s| s.m.include?(:red) }
    end
    rejected(/argument of include\?: an expression of enum\(color\) is required, but this is an expression of int/, :composite) do
      invariant(:i) { |s| s.set.include?(1) }
    end
    rejected(/eq: compares expressions of the same type/, :composite) do
      invariant(:i) { |s| s.o == s.r[:tag] }
    end
  end

  # 型の決まらないリテラル（Enum のラベル、配列で書いた Tuple か List の値、Hash で書いた Record か Map の値）は、
  # 相手から型が決まる場所にだけ書ける。
  def test_untyped_literals_need_a_typed_counterpart
    rejected(/an Array of 2 elements is required as a value of tuple\(int, enum\(color\)\): \[\#<Fmspec::Expr int \{"int" => 1\}>\]/, :composite) do
      invariant(:i) { |s| s.t == [1] }
    end
    rejected(/a value written as an array cannot be compared with an expression of int/, :composite) do
      invariant(:i) { |s| s.n == [1, 2] }
    end
    rejected(/when both sides are literals of undecided type, the type to compare cannot be decided/, :composite) do
      invariant(:i) { |_s| [1, 2] == [1, 2] }
    end
    rejected(/an if whose branches are both literals of undecided type can be written only where the type is decided by the other side \(operands of == and !=, a Map index, an argument of include\?, a branch of an if whose other branch is an expression\)/, :composite) do
      invariant(:i) { |s| s.n > 0 ? [1, :red] : [2, :green] }
    end
    rejected(/an array cannot contain a splat or a key\-value pair/, :composite) do
      invariant(:i) { |s| s.t == [*[1], :red] }
    end
    rejected(/a value written as a Hash cannot be compared with an expression of int/, :composite) do
      invariant(:i) { |s| s.n == { x: 1 } }
    end
    rejected(/a Map value written as a Hash cannot be compared with an expression of record\(x: int, tag: enum\(color\)\)/, :composite) do
      invariant(:i) { |s| s.r == { 1 => 1, tag: :red } }
    end
    rejected(/an Array of at most 2 elements is required as a value of list_of\(int\(0\.\.2\), max: 2\): \[\#<Fmspec::Expr int \{"int" => 1\}>, \#<Fmspec::Expr int \{"int" => 1\}>, \#<Fmspec::Expr int \{"int" => 1\}>\]/, :composite) do
      invariant(:i) { |s| s.l == [1, 1, 1] }
    end
    rejected(/enum color has no label :blue \(:red, :green\)/, :composite) do
      invariant(:i) { |s| s.m == { blue: 0 } }
    end
    rejected(/a build\-time Hash cannot be used as a Map value\. Write a Hash literal in the expression block/, :composite) do
      counts = { red: 0 } # rubocop:disable Lint/UselessAssignment
      invariant(:i) { |s| s.m == counts }
    end
    rejected(/a Hash with fields x, tag is required as a value of record\(x: int, tag: enum\(color\)\): \{x: \#<Fmspec::Expr int \{"int" => 1\}>\}/, :composite) do
      invariant(:i) { |s| s.r == { x: 1 } }
    end
    rejected(/a Set value written as Set\[\.\.\.\] cannot be compared with an expression of int/, :composite) do
      invariant(:i) { |s| s.n == Set[] }
    end
    rejected(/Set\[\.\.\.\] cannot contain a splat or a key\-value pair/, :composite) do
      invariant(:i) { |s| s.set == Set[*[:red]] }
    end
    rejected(/when both sides are literals of undecided type, the type to compare cannot be decided/, :composite) do
      invariant(:i) { |_s| Set[] == Set[] }
    end
    rejected(/Ruby constants cannot be referenced in the form A::B\. Declare it with constant, or refer to it by name only/, :composite) do
      invariant(:i) { |s| s.set == ::Set[:red] }
    end
    rejected(/nil cannot be compared with an expression of int/, :composite) do
      invariant(:i) { |s| s.n == nil } # rubocop:disable Style/NilComparison
    end
    rejected(/some\(\.\.\.\) of a literal of undecided type cannot be compared with an expression of int/, :composite) do
      invariant(:i) { |s| s.n == some(:red) }
    end
    rejected(/the Enum label :red cannot be compared with an expression of option\(enum\(color\)\)\. write an Option with a value as some\(:red\)/, :composite) do
      invariant(:i) { |s| s.o == :red }
    end
    rejected(/some\(nil\) cannot be written/, :composite) do
      invariant(:i) { |s| s.o == some(nil) }
    end
  end

  def test_quantifier_errors_are_reported
    rejected(/enum missing is not declared/, :composite) do
      invariant(:i) { |_s| forall(:missing) { |c| c == c } }
    end
    rejected(/the range of forall must be the symbol of an Enum name, or a set_of, map_of or list_of expression \(this is int\)/, :composite) do
      invariant(:i) { |s| forall(s.n) { |c| c > 0 } }
    end
    rejected(/the bound variable s clashes with an outer name\. Use another name/, :composite) do
      invariant(:i) { |s| forall(:color) { |s| true } }
    end
    rejected(/the bound variable c clashes with an outer name\. Use another name/, :composite) do
      invariant(:i) { |_s| forall(:color) { |c| exists(:color) { |c| true } } }
    end
    rejected(/the block takes one ordinary positional parameter \(e\.g\. \|s\|\)/, :composite) do
      invariant(:i) { |_s| forall(:color) { |c, d| true } }
    end
    rejected(/body of forall: an expression of bool is required, but this is an expression of enum\(color\)/, :composite) do
      invariant(:i) { |_s| forall(:color) { |c| c } }
    end
    rejected(/the body of the block is a single expression \(it has 2 statements\)/, :composite) do
      invariant(:i) do |s|
        forall(:color) do |c|
          s.m[c] > 0
          true
        end
      end
    end
    rejected(/attach a block that takes the bound variable directly to exists/, :composite) do
      invariant(:i) { |_s| exists(:color) }
    end
    body = proc { |_c| true }
    rejected(/attach a block that takes the bound variable directly to forall/, :composite) do
      invariant(:i) { |_s| forall(:color, &body) }
    end
    rejected(/all\? cannot be used\. Use forall\(range\) \{ \|x\| \.\.\. \}/, :composite) do
      invariant(:i) { |s| s.set.all? { |c| c == :red } }
    end
    # 束縛変数は、ブロックの外では使えない。
    rejected(/the call c cannot be used\. Ruby helpers cannot be called\. Available: integer operations \(\+ \- \* \/ %\), comparisons \(< <= > >= == !=\), &&, \|\|, !, if and the conditional operator, implies, some, min, max, all, any, forall, exists, const, \[\], some\?, none\?, include\?, empty\?, size, first, last, pop, shift, unwrap, keys, add, push, delete, key\?, put, union, intersection, difference, subset\?/, :composite) do
      invariant(:i) { |_s| forall(:color) { |c| c == :red } && c == :red }
    end
  end

  # 式の定義（define）の誤り。定義の誤りは、定義の名前と、ファイルの行と列が付く。
  def test_definition_errors_are_reported
    defined = lambda do |pattern, &block|
      error = assert_raises(Fmspec::BuildError) { composite(&block) }
      assert_match pattern, error.message
      assert_match(/definition \S+: #{Regexp.escape(__FILE__)}:\d+(:\d+)?: /, error.message)
    end
    # 本体は構築時の値を読めるので、本体の中のブロックの引数は、外側のローカル変数と重ねない。
    outer = 1
    defined.(/the block parameter outer clashes with an outer local variable\. Use another name/) do
      define(:f) { |x| forall(:color) { |outer| x == outer } }
    end
    defined.(/the block parameter x clashes with a definition parameter\. Use another name/) do
      define(:f) { |x| forall(:color) { |x| x == :red } }
    end
    defined.(/the body of a definition is a single expression \(it has 2 statements\)/) do
      define(:f) do |x|
        x
        x
      end
    end
    defined.(/the block of a definition takes only ordinary positional parameters \(e\.g\. \|c, m\|\)/) { define(:f) { |x, y = 1| x + y } }
    defined.(/implies is the name of an expression function, so it cannot be a definition name/) { define(:implies) { |x| x } }
    defined.(/f is already defined/) do
      define(:f) { |x| x }
      define(:f) { |x| x }
    end
    defined.(/define takes a single name symbol/) { define("f") { |x| x } }

    rejected(/inc takes 1 argument\(s\) \(got 2\)/, :composite) do
      define(:inc) { |x| x + 1 }
      invariant(:i) { |s| inc(s.n, 1) <= 2 }
    end
    rejected(/a block cannot be given to a call of definition inc/, :composite) do
      define(:inc) { |x| x + 1 }
      invariant(:i) { |s| inc(s.n) { |y| y } <= 2 }
    end
    rejected(/a definition body can call only definitions made before it \(g\)/, :composite) do
      define(:f) { |x| g(x) }
      define(:g) { |x| x + 1 }
      invariant(:i) { |s| f(s.n) <= 2 }
    end
    rejected(/a definition body can call only definitions made before it \(f\)/, :composite) do
      define(:f) { |x| f(x) }
      invariant(:i) { |s| f(s.n) <= 2 }
    end
    # 本体のブロックの引数が、呼び出しの引数の名前を捕まえる展開は拒否する。
    rejected(/expanding definition other makes the block parameter c capture the name c in an argument expression\. Rename the block parameter/, :composite) do
      define(:other) { |x| exists(:color) { |c| c != x } }
      invariant(:i) { |_s| forall(:color) { |c| other(c) } }
    end
    # 引数の式の量化が、展開で本体の同じ名前の束縛変数の量化の中に入る展開も拒否する。
    rejected(/the bound variable c would end up inside a quantifier that binds the same name, after expanding a definition or expr\. Rename one of them/, :composite) do
      define(:every) { |x| forall(:color) { |c| x } }
      invariant(:i) { |_s| every(every(true)) }
    end
    rejected(/a lambda cannot be called\. To name an expression, define it with define\(:name\) \{ \|param\| \.\.\. \} and call name\(arg\)/, :composite) do
      inc = ->(x) { x + 1 }
      invariant(:i) { |s| inc.(s.n) <= 2 }
    end
    # 定義の本体は閉じているので、状態は引数で渡す。
    rejected(/a definition body cannot take the state as a parameter and reference s\.n\. Pass the value of the state variable as an argument \(e\.g\. definition_name\(s\.n\)\)/, :composite) do
      define(:low) { |s| s.n < 2 }
      invariant(:i) { |s| low(s) }
    end
  end

  # 本体の途中の代入 `名前 = 式` は、式ブロックの直下と関数の本体に、最後の式の前にだけ書ける。
  def test_body_local_errors_are_reported
    rejected(/cannot assign to the outer local variable outer\. Use another name/) do
      outer = 1
      invariant(:i) do |s|
        outer = s.n
        outer > 0
      end
    end
    rejected(/the right\-hand side of an assignment cannot reference the name being assigned, x/) do
      invariant(:i) do |s|
        x = s.n + x
        x > 0
      end
    end
    rejected(/x is already assigned in this body\. Assign each name once/) do
      invariant(:i) do |s|
        x = s.n
        x = s.n + 1
        x > 0
      end
    end
    rejected(/s clashes with a block parameter or an outer name\. Use another name/) do
      invariant(:i) do |s|
        s = 1
        s > 0
      end
    end
    rejected(/ready is the name of a function or definition, so it cannot be assigned\. Use another name/) do
      define(:ready) { |x| x > 0 }
      invariant(:i) do |s|
        ready = s.n
        ready > 0
      end
    end
    rejected(/the right\-hand side of an assignment cannot contain a block \(quantifier or iteration\)/) do
      invariant(:i) do |s|
        every = forall(:color) { |c| c == s.c }
        every
      end
    end
    rejected(/end the body with an expression, not an assignment/) do
      invariant(:i) do |s|
        x = s.n > 0
        y = x
      end
    end
    rejected(/the body of the block is a single expression \(it has 2 statements\)/) do
      invariant(:i) do |s|
        s.n > 0
        s.on
      end
    end
    # 量化などの内側のブロックの中には書けない。
    rejected(/the body of the block is a single expression \(it has 2 statements\)/) do
      invariant(:i) do |s|
        forall(:color) do |c|
          same = c == s.c
          same
        end
      end
    end
    # 量化のブロックの引数は、本体の途中の値の名前とも、その右辺が参照する名前とも重ねられない。
    rejected(/the bound variable x clashes with an outer name\. Use another name/) do
      invariant(:i) do |s|
        x = s.n
        forall(:color) { |x| x == s.c } && x >= 0
      end
    end
    rejected(/the bound variable k clashes with a name referenced by the right\-hand side of the intermediate value y\. Use another name/) do
      k = 2
      invariant(:i) do |s|
        y = s.n + k
        forall(int(0..2)) { |k| y >= k - 5 }
      end
    end
    # まだ代入していない名前は、Ruby ではメソッドの呼び出しになる。
    rejected(/the call later cannot be used\. Ruby helpers cannot be called\. Available: integer operations \(\+ \- \* \/ %\), comparisons \(< <= > >= == !=\), &&, \|\|, !, if and the conditional operator, implies, some, min, max, all, any, forall, exists, const, \[\], some\?, none\?, include\?, empty\?, size, first, last, pop, shift, unwrap, keys, add, push, delete, key\?, put, union, intersection, difference, subset\?/) do
      invariant(:i) do |s|
        x = later + 1
        later = s.n
        x > 0
      end
    end
    # expr の本体は式1つのまま。展開する定義の本体も、式1つにする。
    error = assert_raises(Fmspec::BuildError) do
      base do
        action :a do |s|
          total = expr do
            y = s.n
            y
          end
          update(:n) { total }
        end
      end
    end
    assert_match(/the body of the block is a single expression \(it has 2 statements\)\. name intermediate values of expr by splitting them into separate exprs/, error.message)
    error = assert_raises(Fmspec::BuildError) do
      base do
        define(:f) do |x|
          y = x
          y
        end
      end
    end
    assert_match(/the body of a definition is a single expression \(it has 2 statements\)/, error.message)
    error = assert_raises(Fmspec::BuildError) do
      base do
        function(:f, x: int(0..3), returns: int(0..3)) do |x|
          y = x
          decreases(0) { y }
        end
      end
    end
    assert_match(/no assignment may precede decreases\. Write assignments inside the decreases block/, error.message)
  end

  # expr の本体の量化も、定義の本体の量化の中に入るなら、同じ名前の束縛変数を拒否する。
  def test_a_let_that_nests_a_binder_of_the_same_name_is_rejected
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.define(:nested_let) do
        enum(:color, :red, :green)
        state :n, int(0..1), initial: 0
        define(:every) { |x| forall(:color) { |c| x } }
        action :go do |_s|
          v = expr { every(true) }
          guard { every(v) }
        end
      end
    end
    assert_match(/the bound variable c would end up inside a quantifier that binds the same name, after expanding a definition or expr\. Rename one of them/, error.message)
  end

  def test_process_state_errors_are_reported
    rejected(/the state of process worker is referenced as worker\[index\]\.name/, :composite) do
      invariant(:i) { |s| s.worker == 0 }
    end
    rejected(/the state of process worker is referenced as worker\[index\]\.name/, :composite) do
      invariant(:i) { |s| s.worker[0] == 0 }
    end
    rejected(/write the instance index of process worker as an integer literal, a process block parameter, or an integer build\-time value/, :composite) do
      invariant(:i) { |s| s.worker[s.n].holding }
    end
    rejected(/the instance index of process worker must be in 0\.\.1: 2/, :composite) do
      invariant(:i) { |s| s.worker[2].holding }
    end
    rejected(/undefined state variable or constant: worker\[0\]\.missing/, :composite) do
      invariant(:i) { |s| s.worker[0].missing }
    end
    rejected(/worker\[0\]\.crashed is available in processes with crash: :abort or retries:/, :composite) do
      invariant(:i) { |s| s.worker[0].crashed }
    end
    rejected(/write \[\] as x\[k\]/, :composite) do
      invariant(:i) { |s| s.worker.[](0).holding }
    end
  end


  # ---- プロセスのインスタンスをたどる書き方 ----

  def test_iterations_over_process_instances_are_expanded
    model = composite do
      invariant(:a_all) { |s| s.worker.all? { |w| !w.holding } }
      invariant(:a_any) { |s| s.worker.any? { |w, i| w.pc == :take || s.n >= i } }
      invariant(:a_count) { |s| s.worker.count { |w| w.holding } <= 2 }
      invariant(:a_nested) { |s| s.worker.all? { |w, i| s.worker.any? { |o, j| i != j && o.done == w.done } } }
    end

    by_name = model.to_ir["invariants"].to_h { |invariant| [invariant["name"], invariant["expr"]] }
    %w[all any count nested].each { |name| assert_equal EXPECTED.fetch(name), by_name.fetch("a_#{name}"), name }
    holding = [{ "var" => 8 }, { "var" => 10 }]
    assert_equal({ "all" => holding.map { |var| { "not" => [var] } } }, by_name.fetch("a_all"))
    assert_equal({ "le" => [{ "add" => holding.map { |var| { "ite" => [var, { "int" => 1 }, { "int" => 0 }] } } }, { "int" => 2 }] },
                 by_name.fetch("a_count"))

    # インスタンスの数は宣言から得るので、数が変わっても同じソースで済む。
    counts = [1, 3].map do |count|
      Fmspec.define(:workers) do
        process(:worker, count: count) { |_id| step(:run) { |_s| unchanged } }
        invariant(:i) { |s| s.worker.count { |w| w.done } <= 3 }
      end.to_ir["invariants"][0]["expr"]["le"][0]
    end
    assert_equal ["ite"], counts[0].keys
    assert_equal 2, counts[1]["add"].length
    assert_equal ["add"], counts[1]["add"][0].keys
  end

  def test_iteration_errors_are_reported
    rejected(/attach a block that takes the instance directly to all\? \(e\.g\. s\.worker\.all\? \{ \|w\| \.\.\. \}\)/, :composite) do
      invariant(:i) { |s| s.worker.all? }
    end
    body = proc { |_w| true }
    rejected(/attach a block that takes the instance directly to count \(e\.g\. s\.worker\.count \{ \|w\| \.\.\. \}\)/, :composite) do
      invariant(:i) { |s| s.worker.count(&body) == 0 }
    end
    rejected(/count takes 0 argument\(s\) \(got 1\)/, :composite) do
      invariant(:i) { |s| s.worker.count(1) { |w| w.holding } == 0 }
    end
    rejected(/the block takes the instance and, optionally, its index \(e\.g\. \|w\| or \|w, i\|\)/, :composite) do
      invariant(:i) { |s| s.worker.all? { |w, i, extra| true } }
    end
    rejected(/the block takes the instance and, optionally, its index \(e\.g\. \|w\| or \|w, i\|\)/, :composite) do
      invariant(:i) { |s| s.worker.all? { true } }
    end
    rejected(/the bound variable s clashes with an outer name\. Use another name/, :composite) do
      invariant(:i) { |s| s.worker.all? { |s| true } }
    end
    rejected(/the bound variable w clashes with an outer name\. Use another name/, :composite) do
      invariant(:i) { |s| s.worker.all? { |w| s.worker.any? { |w| w.holding } } }
    end
    rejected(/the bound variable i clashes with an outer name\. Use another name/, :composite) do
      invariant(:i) { |s| s.worker.all? { |w, i| forall(:color) { |i| w.holding } } }
    end
    rejected(/w is an instance of process worker\. Use w\.name to reference its state/, :composite) do
      invariant(:i) { |s| s.worker.all? { |w| w } }
    end
    rejected(/undefined state variable or constant: worker\[0\]\.missing/, :composite) do
      invariant(:i) { |s| s.worker.all? { |w| w.missing } }
    end
    rejected(/body of any\?: an expression of bool is required, but this is an expression of int/, :composite) do
      invariant(:i) { |s| s.worker.any? { |_w, i| i } }
    end
    rejected(/the method call count cannot be used\. Available: integer operations \(\+ \- \* \/ %\), comparisons \(< <= > >= == !=\), &&, \|\|, !, if and the conditional operator, implies, some, min, max, all, any, forall, exists, const, \[\], some\?, none\?, include\?, empty\?, size, first, last, pop, shift, unwrap, keys, add, push, delete, key\?, put, union, intersection, difference, subset\?/, :composite) do
      invariant(:i) { |s| s.set.count { |c| c == :red } == 0 }
    end
    rejected(/the method call map cannot be used\. Available: integer operations \(\+ \- \* \/ %\), comparisons \(< <= > >= == !=\), &&, \|\|, !, if and the conditional operator, implies, some, min, max, all, any, forall, exists, const, \[\], some\?, none\?, include\?, empty\?, size, first, last, pop, shift, unwrap, keys, add, push, delete, key\?, put, union, intersection, difference, subset\?/, :composite) do
      invariant(:i) { |s| s.worker.map { |w| w.holding } }
    end
    # インスタンスの変数は、ブロックの外では使えない。
    rejected(/the method call holding cannot be used\. Available: integer operations \(\+ \- \* \/ %\), comparisons \(< <= > >= == !=\), &&, \|\|, !, if and the conditional operator, implies, some, min, max, all, any, forall, exists, const, \[\], some\?, none\?, include\?, empty\?, size, first, last, pop, shift, unwrap, keys, add, push, delete, key\?, put, union, intersection, difference, subset\?/, :composite) do
      invariant(:i) { |s| s.worker.all? { |w| w.holding } && w.holding }
    end
  end

end
