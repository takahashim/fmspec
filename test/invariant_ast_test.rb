# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"
require "tmpdir"

# Prism の構文木から不変条件を作る試行 API（docs/plans/invariant_ast.md の v0）。
# ブロックを実行せず、型と構文を構築時に検査する。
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

  # 式の変換の誤り。不変条件名と、ファイルの行と列が付く。
  def rejected(pattern, &block)
    error = assert_raises(Fmspec::BuildError) { base(&block) }
    assert_match pattern, error.message
    assert_match(/不変条件 \S+: #{Regexp.escape(__FILE__)}:\d+:\d+: /, error.message)
    error
  end

  # 宣言の形の誤り（ブロックの特定など）。不変条件名と、宣言の位置が付く。
  def refused(pattern, &block)
    error = assert_raises(Fmspec::BuildError) { base(&block) }
    assert_match pattern, error.message
    assert_match(/不変条件 \S+: #{Regexp.escape(__FILE__)}:\d+: /, error.message)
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
  # ブロックは invariant_ast に直接付いたままになる（式を受け取るテスト用の部品の、AST版での書き方）。
  def check_ast(&block)
    Fmspec.define(:m) do
      state :n, int(0..0), initial: 0
      state :big, int(0..Fmspec::I64_MAX), initial: Fmspec::I64_MAX
      instance_eval(&block)
    end.check.status
  end

  def test_operators_become_the_matching_ir_nodes
    model = base do
      invariant_ast(:arithmetic) { |s| s.n + 2 * 3 - 4 / 2 % 3 >= -1 }
      invariant_ast(:relational) { |s| s.n < 3 && s.n <= 3 && s.n > 0 && s.n >= 0 }
      invariant_ast(:eq) { |s| s.n == 1 }
      invariant_ast(:ne) { |s| s.n != 1 }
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
      invariant_ast(:state_eq) { |s| s.eq && s.ite }
      invariant_ast(:constant_plus) { |s| s.n == s.+ }
    end

    assert_equal [
      { "all" => [{ "var" => 1 }, { "var" => 2 }] },
      { "eq" => [{ "var" => 0 }, { "const" => "+" }] }
    ], exprs(model)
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
      invariant_ast(:other_type) { |s| (:red) == s.other }
    end

    red = { "enum" => { "type" => "color", "variant" => "red" } }
    green = { "enum" => { "type" => "color", "variant" => "green" } }
    shade_red = { "enum" => { "type" => "shade", "variant" => "red" } }
    c = { "var" => 2 }
    other = { "var" => 3 }
    assert_equal [{ "eq" => [c, red] }, { "ne" => [green, c] }, { "eq" => [shade_red, other] }], exprs(model)
  end

  def test_unknown_ambiguous_and_mismatched_enum_labels_are_rejected
    rejected(/列挙型 color に :blue はありません/) do
      invariant_ast(:i) { |s| s.c == :blue }
    end
    rejected(/両側が Enum のラベルでは、比べる型が決まりません/) do
      invariant_ast(:i) { |_s| :red == :green }
    end
    rejected(/同じ型の式どうしを比べます/) do
      invariant_ast(:i) { |s| s.c == s.other }
    end
    rejected(/Enum のラベル :red は、int の式とは比べられません/) do
      invariant_ast(:i) { |s| s.n == :red }
    end
    rejected(/Enum のラベル :red は、== と != のオペランドにだけ書けます/) do
      invariant_ast(:i) { |_s| :red }
    end
    rejected(/Enum のラベル :red は、== と != のオペランドにだけ書けます/) do
      invariant_ast(:i) { |s| ite(s.on, :red, :green) == s.c }
    end
  end

  # 外側の値は constant で宣言して名前で参照する。ローカル変数は取り込めない。
  def test_outer_values_are_not_captured
    empty = 0
    rejected(/ローカル変数 empty は参照できません。constant で宣言して、s\.名前 で参照します/) do
      invariant_ast(:i) { |s| s.n == empty }
    end
    refused(/invariant_ast の引数は名前だけです/) do
      invariant_ast(:i, capture: { empty: empty }) { |s| s.n == empty }
    end
    refused(/invariant_ast の引数は名前だけです/) do
      invariant_ast(:i, :j) { |s| s.n == 0 }
    end
    rejected(/s は記号的な状態です/) do
      invariant_ast(:i) { |s| s }
    end
  end

  def test_type_errors_are_reported_at_the_ast_node
    rejected(/\+: int の式が必要ですが、bool の式です/) do
      invariant_ast(:i) { |s| s.n + s.on > 0 }
    end
    rejected(/<: int の式が必要ですが、bool の式です/) do
      invariant_ast(:i) { |s| s.on < 1 }
    end
    rejected(/&&: bool の式が必要ですが、int の式です/) do
      invariant_ast(:i) { |s| s.n > 0 && s.n }
    end
    rejected(/\|\|: bool の式が必要ですが、int の式です/) do
      invariant_ast(:i) { |s| s.on || s.n }
    end
    rejected(/!: bool の式が必要ですが、int の式です/) do
      invariant_ast(:i) { |s| !s.n }
    end
    rejected(/ite の条件: bool の式が必要/) do
      invariant_ast(:i) { |s| ite(s.n, 1, 2) == 1 }
    end
    rejected(/ite: 2つの枝は同じ型にします/) do
      invariant_ast(:i) { |s| ite(s.on, 1, true) == 1 }
    end
    rejected(/同じ型の式どうしを比べます/) do
      invariant_ast(:i) { |s| s.n == s.on }
    end
    rejected(/invariant_ast の本体: bool の式が必要ですが、int の式です/) do
      invariant_ast(:i) { |s| s.n + 1 }
    end
    rejected(/整数リテラルが符号付き64ビット整数に収まりません/) do
      invariant_ast(:i) { |_s| 9223372036854775808 > 0 }
    end
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.define(:compound) do
        state :items, set_of(int(0..1)), initial: Set[]
        invariant_ast(:i) { |s| s.items == s.items }
      end
    end
    assert_match(/invariant_ast が参照できるのは Int、Bool、Enum だけです/, error.message)
  end

  def test_type_error_points_to_the_operand
    source_line = __LINE__ + 4
    column = "        invariant_ast(:i) { |s| s.n + ".length + 1
    error = assert_raises(Fmspec::BuildError) do
      base do
        invariant_ast(:i) { |s| s.n + s.on > 0 }
      end
    end
    assert_match(/不変条件 i: #{Regexp.escape(__FILE__)}:#{source_line}:#{column}: \+: int の式が必要ですが、bool の式です/,
                 error.message)
  end

  def test_unsupported_syntax_is_rejected
    rejected(/代入は使えません/) do
      invariant_ast(:i) { |_s| value = true }
    end
    rejected(/Ruby の定数は参照できません/) do
      invariant_ast(:i) { |_s| Fmspec::I64_MAX > 0 }
    end
    rejected(/if と条件演算子は使えません/) do
      invariant_ast(:i) { |s| s.n > 0 ? true : false }
    end
    rejected(/引数展開とキーワード引数は使えません/) do
      invariant_ast(:i) { |s| ite(*[s.on, true, false]) }
    end
    rejected(/ite の引数は3個です（2個あります）/) do
      invariant_ast(:i) { |s| ite(s.on, true) }
    end
    rejected(/メソッド呼び出し first は使えません/) do
      invariant_ast(:i) do |s|
        [s.n].map { |x| x > 0 }.first
      end
    end
    rejected(/and は使えません。&& を使います/) do
      invariant_ast(:i) { |s| s.on and true }
    end
    rejected(/or は使えません。\|\| を使います/) do
      invariant_ast(:i) { |s| s.on or true }
    end
    rejected(/not は使えません。! を使います/) do
      invariant_ast(:i) { |s| not s.on }
    end
    rejected(/&\. は使えません/) do
      invariant_ast(:i) { |s| s&.n == 0 }
    end
    rejected(/未定義の状態変数または定数です: missing/) do
      invariant_ast(:i) { |s| s.missing == 0 }
    end
    rejected(/メソッド呼び出し limit は使えません/) do
      invariant_ast(:i) { |s| self.limit == s.n }
    end
    rejected(/メソッド呼び出し -@ は使えません/) do
      invariant_ast(:i) { |s| -s.n <= 0 }
    end
    rejected(/メソッド呼び出し n は使えません/) do
      invariant_ast(:i) { |s| (s).n >= 0 }
    end
    rejected(/状態の参照 s\.n には、引数もブロックも付けられません/) do
      invariant_ast(:i) { |s| s.n() >= 0 }
    end
    rejected(/入れ子のブロックは使えません/) do
      invariant_ast(:i) { |s| -> { s.on } }
    end
  end

  # 1つの演算には書き方を1つだけ与える。
  def test_each_operation_has_one_spelling
    rejected(/eq は使えません。== を使います/) do
      invariant_ast(:i) { |s| s.n.eq(1) }
    end
    rejected(/ne は使えません。!= を使います/) do
      invariant_ast(:i) { |s| s.n.ne(1) }
    end
    rejected(/not_ は使えません。! を使います/) do
      invariant_ast(:i) { |s| s.on.not_ }
    end
    rejected(/\+ は演算子として書きます/) do
      invariant_ast(:i) { |s| s.n.+(1) == 1 }
    end
    rejected(/< は演算子として書きます/) do
      invariant_ast(:i) { |s| s.n.<(2) }
    end
    rejected(/== は演算子として書きます/) do
      invariant_ast(:i) { |s| s.n.==(1) }
    end
    rejected(/! は前置の演算子として書きます/) do
      invariant_ast(:i) { |s| s.on.! }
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
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant_ast(:i) { |s; local| true }
    end
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant_ast(:i) { it.n >= 0 }
    end
  end

  def test_the_body_must_be_one_expression
    rejected(/ブロックの本体は式1つにします（文が 2 個あります）/) do
      invariant_ast(:i) do |s|
        s.n >= 0
        s.n <= 3
      end
    end
    rejected(/括弧の中は式1つにします/) do
      invariant_ast(:i) { |s| (s.n >= 0; s.n <= 3) }
    end
    rejected(/ブロックの本体は式1つにします（文が 0 個あります）/) do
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
        invariant_ast(:i) { |s| test.acceptable(s.n == 0) }
      end
    end
    assert_match(/メソッド呼び出し acceptable は使えません/, error.message)
    assert_equal 0, test.acceptable_calls

    # 受理する式でも、ブロックは実行しない。
    executed = false
    base do
      invariant_ast(:i) { |s| (executed = true) && s.on } rescue nil
    end
    refute executed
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

    mixed = base do
      invariant(:tracing) { |s| s.n >= 0 }
      invariant_ast(:ast) { |s| s.n >= 0 }
    end
    assert_equal exprs(mixed)[0], exprs(mixed)[1]
  end

  # ブロックの特定。ブロックを直接持つ呼び出しが invariant_ast でなければ拒否する。
  def test_the_block_must_be_attached_directly_to_invariant_ast
    condition = proc { |s| s.n >= 0 }
    refused(/ブロックが invariant_ast に直接付いていません（proc に付いています）/) do
      invariant_ast(:i, &condition)
    end
    arrow = ->(s) { s.n >= 0 }
    refused(/同じ範囲のブロックがありません/) do
      invariant_ast(:i, &arrow)
    end
    refused(/ブロックのソースを読めない/) do
      invariant_ast(:i, &:itself)
    end
    refused(/ブロックが invariant_ast に直接付いていません（send に付いています）/) do
      send(:invariant_ast, :i) { |s| s.n >= 0 }
    end
    refused(/ブロックが invariant_ast に直接付いていません（public_send に付いています）/) do
      public_send(:invariant_ast, :i) { |s| s.n >= 0 }
    end
    refused(/ブロックが invariant_ast に直接付いていません（checked に付いています）/) do
      define_singleton_method(:checked) { |name, &body| invariant_ast(name, &body) }
      checked(:i) { |s| s.n >= 0 }
    end
    refused(/ブロックが invariant_ast に直接付いていません（aliased に付いています）/) do
      singleton_class.alias_method(:aliased, :invariant_ast)
      aliased(:i) { |s| s.n >= 0 }
    end
    refused(/invariant_ast は受け手を付けずに呼びます/) do
      self.invariant_ast(:i) { |s| s.n >= 0 }
    end
    assert_raises(Fmspec::BuildError) { base { invariant_ast(:i) } }
  end

  def test_the_name_must_be_a_symbol_literal
    name = :i
    refused(/invariant_ast の引数は、不変条件の名前のシンボルリテラル1つです/) do
      invariant_ast(name) { |s| s.n >= 0 }
    end
    refused(/不変条件の名前はシンボルリテラルで書きます/) do
      invariant_ast("i") { |s| s.n >= 0 }
    end
    refused(/invariant_ast の引数は、不変条件の名前のシンボルリテラル1つです/) do
      invariant_ast(:"#{name}") { |s| s.n >= 0 }
    end
    assert_raises(Fmspec::BuildError) do
      base do
        %i[a b].each { |each| invariant_ast(each) { |s| s.n >= 0 } }
      end
    end
  end

  # 同じ行に別のブロックを並べても、渡したブロックとは別のブロックを変換しない。
  def test_a_decoy_block_on_the_same_line_is_never_converted
    decoys = [
      "decoy = -> { invariant_ast(:i) { |s| true } }; condition = proc { |s| s.n > 0 }; invariant_ast(:i, &condition)",
      "decoy = -> { invariant_ast(:i) { |s| true } }; send(:invariant_ast, :i) { |s| s.n > 0 }",
      "send(:invariant_ast, :i) do |s| decoy = -> { invariant_ast(:i) { |x| true } }; s.n > 0 end",
      "send(:invariant_ast, :i, &(proc { |s| s.n > 0 })); (invariant_ast(:i) { |s| true }) if false"
    ]
    decoys.each do |line|
      source = <<~RUBY
        Fmspec.define(:decoy) do
          state :n, int(0..1), initial: 0
          #{line}
        end
      RUBY
      error = with_source(source) { |path| assert_raises(Fmspec::BuildError, line) { evaluate(path) } }
      assert_match(/ブロックが invariant_ast に直接付いていません/, error.message, line)
    end
  end

  def test_declarations_on_the_same_line_are_told_apart
    source = <<~RUBY
      Fmspec.define(:same_line) { state :n, int(0..3), initial: 0; invariant_ast(:a) { |s| s.n >= 0 }; invariant_ast(:b) { |s| s.n <= 3 } }
    RUBY
    model = with_source(source) { |path| evaluate(path) }
    assert_equal %w[a b], model.to_ir["invariants"].map { |invariant| invariant["name"] }
    assert_equal [{ "ge" => [{ "var" => 0 }, { "int" => 0 }] }, { "le" => [{ "var" => 0 }, { "int" => 3 }] }], exprs(model)

    source = <<~RUBY
      Fmspec.define(:unrelated_block) do
        state :n, int(0..1), initial: 0
        unused = proc { |_value| true }
        [1].each { |_x| unused }; invariant_ast(:i) { |s| s.n > 0 }; [].each(&unused)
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
          invariant_ast(:i) { |s| s.n >= 0 }
        end
      RUBY
    end
    assert_match(/ブロックのソースを読めない/, error.message)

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
      assert_raises(Fmspec::BuildError) { evaluate(path).call(proc { invariant_ast(:i) { |s| s.n >= 0 } }) }
    end
    assert_match(/Fmspec\.define のブロックと同じファイルに書きます/, error.message)
  end

  # 読み込みから定義までの間にソースが変わると、写しは読み込んだ内容と合わない。
  def test_a_source_changed_before_the_definition_is_rejected_when_detectable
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

    error = with_source(source) do |path|
      definition = evaluate(path)
      File.write(path, "# 行を足す\n#{source}")
      assert_raises(Fmspec::BuildError) { definition.call }
    end
    assert_match(/同じ範囲のブロックがありません/, error.message)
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

  # docs/plans/invariant_ast_rewrite.md で「v0 で書ける」とした8件。トレーシング版と比べる。
  # 定数を参照する30番だけは、リテラルが名前参照に変わる。
  def test_the_rewritable_invariants_match_the_tracing_form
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

      invariant(:t02) { |s| s.charges <= 1 }
      invariant_ast(:a02) { |s| s.charges <= 1 }
      invariant(:t03) { |s| s.mails <= 1 }
      invariant_ast(:a03) { |s| s.mails <= 1 }
      invariant(:t06) { |s| s.big.ne(4) }
      invariant_ast(:a06) { |s| s.big != 4 }
      invariant(:t24) { |s| s.charges <= 1 }
      invariant_ast(:a24) { |s| s.charges <= 1 }
      invariant(:t25) { |s| s.fulfillments <= 1 }
      invariant_ast(:a25) { |s| s.fulfillments <= 1 }
      invariant(:t27) { |s| s.status.eq(:paid).eq(s.fulfillments.eq(1)) }
      invariant_ast(:a27) { |s| (s.status == :paid) == (s.fulfillments == 1) }
      invariant(:t29) { |s| (s.balance + s.withdrawn).eq(2) }
      invariant_ast(:a29) { |s| s.balance + s.withdrawn == 2 }
      invariant(:t30) { |s| s.sold <= s.capacity }
      invariant_ast(:a30) { |s| s.sold <= s.capacity }
    end

    by_name = model.to_ir["invariants"].to_h { |invariant| [invariant["name"], invariant["expr"]] }
    %w[02 03 06 24 25 27 29].each { |n| assert_equal by_name.fetch("t#{n}"), by_name.fetch("a#{n}"), n }
    assert_equal({ "le" => [{ "var" => 6 }, { "int" => 3 }] }, by_name.fetch("t30"))
    assert_equal({ "le" => [{ "var" => 6 }, { "const" => "capacity" }] }, by_name.fetch("a30"))
    %w[02 03 06 24 25 27 29 30].each do |n|
      assert_equal model.check(invariants: [:"t#{n}"]).status, model.check(invariants: [:"a#{n}"]).status, n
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
      invariant_ast(:i) { |_s| false && 1 / 0 == 0 }
    }
    assert_equal :error, check_ast {
      invariant_ast(:i) { |_s| true && 1 / 0 == 0 }
    }
    assert_equal :verified, check_ast {
      invariant_ast(:i) { |_s| true || 1 / 0 == 0 }
    }
    assert_equal :error, check_ast {
      invariant_ast(:i) { |_s| false || 1 / 0 == 0 }
    }
    assert_equal :verified, check_ast {
      invariant_ast(:i) { |_s| ite(false, 1 / 0 == 0, true) }
    }
    assert_equal :error, check_ast {
      invariant_ast(:i) { |_s| ite(true, 1 / 0 == 0, true) }
    }
  end

  # check_test.rb の test_expression_boundaries と同じ境界を、宣言ごとに書いたもの。
  def test_overflow_boundaries_written_as_separate_declarations
    assert_equal :verified, check_ast {
      invariant_ast(:p) { |s| ite(false, s.big + 1 > 0, true) }
    }
    assert_equal :error, check_ast {
      invariant_ast(:p) { |s| ite(true, s.big + 1 > 0, true) }
    }
    assert_equal :violated, check_ast {
      invariant_ast(:p) { |s| false && s.big + 1 > 0 }
    }
    assert_equal :verified, check_ast {
      invariant_ast(:p) { |s| true || s.big + 1 > 0 }
    }
    assert_equal :error, check_ast {
      invariant_ast(:p) { |s| true && s.big + 1 > 0 }
    }
    assert_equal :error, check_ast {
      invariant_ast(:p) { |s| false || s.big + 1 > 0 }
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
