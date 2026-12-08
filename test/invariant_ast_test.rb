# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"
require "tmpdir"

# Prism の構文木から不変条件を作る試行 API（docs/plans/invariant_ast.md の v0）。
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
      assert_match(/は、式ブロックで s\..* と書けません/, error.message)
    end

    error = assert_raises(Fmspec::BuildError) do
      Fmspec.define(:bad_local) do
        process(:job, count: 1) do |_id|
          local :"a.b", bool, initial: false
          step(:run) { |s| update(:"a.b") { true } }
        end
      end
    end
    assert_match(/ローカル変数の名前 "a.b" は、式ブロックで/, error.message)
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
    rejected(/列挙型 color に :blue はありません/) do
      invariant(:i) { |s| s.c == :blue }
    end
    rejected(/両側が型の決まらないリテラルでは、比べる型が決まりません/) do
      invariant(:i) { |_s| :red == :green }
    end
    rejected(/同じ型の式どうしを比べます/) do
      invariant(:i) { |s| s.c == s.other }
    end
    rejected(/Enum のラベル :red は、int の式とは比べられません/) do
      invariant(:i) { |s| s.n == :red }
    end
    rejected(/Enum のラベル :red は、相手から型が決まる場所/) do
      invariant(:i) { |_s| :red }
    end
    rejected(/両方の枝が型の決まらないリテラルの if は、相手から型が決まる場所/) do
      invariant(:i) { |s| s.on ? :red : :green }
    end
  end

  # 外側のローカル変数は、整数、シンボル、true、false の値だけをリテラルとして埋め込む（構築時の値）。
  # それ以外の値は取り込めない。引数で値を渡す書き方もない。
  def test_outer_values_are_not_captured
    empty = "0"
    rejected(/ローカル変数 empty の値（String）は埋め込めません。埋め込めるのは、整数、シンボル、true、false、nil と/) do
      invariant(:i) { |s| s.n == empty }
    end
    refused(/invariant の引数は名前だけです/) do
      invariant(:i, capture: { empty: empty }) { |s| s.n == empty }
    end
    refused(/invariant の引数は名前だけです/) do
      invariant(:i, :j) { |s| s.n == 0 }
    end
    rejected(/s は状態です/) do
      invariant(:i) { |s| s }
    end
  end

  def test_type_errors_are_reported_at_the_ast_node
    rejected(/\+: int の式が必要ですが、bool の式です/) do
      invariant(:i) { |s| s.n + s.on > 0 }
    end
    rejected(/<: int の式が必要ですが、bool の式です/) do
      invariant(:i) { |s| s.on < 1 }
    end
    rejected(/&&: bool の式が必要ですが、int の式です/) do
      invariant(:i) { |s| s.n > 0 && s.n }
    end
    rejected(/\|\|: bool の式が必要ですが、int の式です/) do
      invariant(:i) { |s| s.on || s.n }
    end
    rejected(/!: bool の式が必要ですが、int の式です/) do
      invariant(:i) { |s| !s.n }
    end
    rejected(/if の条件: bool の式が必要/) do
      invariant(:i) { |s| (s.n ? 1 : 2) == 1 }
    end
    rejected(/if: 2つの枝は同じ型にします/) do
      invariant(:i) { |s| (s.on ? 1 : true) == 1 }
    end
    rejected(/同じ型の式どうしを比べます/) do
      invariant(:i) { |s| s.n == s.on }
    end
    rejected(/不変条件 i の本体: bool の式が必要ですが、int の式です/) do
      invariant(:i) { |s| s.n + 1 }
    end
    rejected(/整数リテラルが符号付き64ビット整数に収まりません/) do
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
    assert_match(/不変条件 i: #{Regexp.escape(__FILE__)}:#{source_line}:#{column}: \+: int の式が必要ですが、bool の式です/,
                 error.message)
  end

  def test_unsupported_syntax_is_rejected
    rejected(/代入は使えません/) do
      invariant(:i) { |_s| value = true }
    end
    rejected(/Ruby の定数は、A::B の形では参照できません/) do
      invariant(:i) { |_s| Fmspec::I64_MAX > 0 }
    end
    # if は式として書き、else を必ず書く。ite は取り除いた。
    rejected(/if には else を書きます/) do
      invariant(:i) do |s|
        if s.on
          true
        end
      end
    end
    rejected(/if には else を書きます/) do
      invariant(:i) do |s|
        if s.on
          true
        elsif s.n > 0
          false
        end
      end
    end
    rejected(/後置の if は使えません/) do
      invariant(:i) { |s| true if s.on }
    end
    rejected(/if の枝は式1つにします/) do
      invariant(:i) do |s|
        if s.on
          s.n > 0
          true
        else
          false
        end
      end
    end
    rejected(/unless は使えません。if 条件 \.\.\. else \.\.\. end を使います/) do
      invariant(:i) { |s| unless s.on then true else false end }
    end
    rejected(/case は使えません/) do
      invariant(:i) { |s| case s.n when 0 then true else false end }
    end
    rejected(/呼び出し ite は使えません/) do
      invariant(:i) { |s| ite(s.on, true, false) }
    end
    rejected(/メソッド呼び出し map は使えません/) do
      invariant(:i) do |s|
        [s.n].map { |x| x > 0 }.first
      end
    end
    rejected(/呼び出し acceptable は使えません。Ruby のヘルパーは呼べません/) do
      invariant(:i) { |s| acceptable(s.n == 0) }
    end
    rejected(/and は使えません。&& を使います/) do
      invariant(:i) { |s| s.on and true }
    end
    rejected(/or は使えません。\|\| を使います/) do
      invariant(:i) { |s| s.on or true }
    end
    rejected(/not は使えません。! を使います/) do
      invariant(:i) { |s| not s.on }
    end
    rejected(/&\. は使えません/) do
      invariant(:i) { |s| s&.n == 0 }
    end
    rejected(/未定義の状態変数です: missing/) do
      invariant(:i) { |s| s.missing == 0 }
    end
    rejected(/メソッド呼び出し limit は使えません/) do
      invariant(:i) { |s| self.limit == s.n }
    end
    rejected(/- は前置の演算子として書きます/) do
      invariant(:i) { |s| s.n.-@ <= 0 }
    end
    rejected(/メソッド呼び出し n は使えません/) do
      invariant(:i) { |s| (s).n >= 0 }
    end
    rejected(/状態の参照 s\.n には、引数もブロックも付けられません/) do
      invariant(:i) { |s| s.n() >= 0 }
    end
    rejected(/lambda は使えません/) do
      invariant(:i) { |s| -> { s.on } }
    end
  end

  # 1つの演算には書き方を1つだけ与える。
  def test_each_operation_has_one_spelling
    rejected(/eq は使えません。== を使います/) do
      invariant(:i) { |s| s.n.eq(1) }
    end
    rejected(/ne は使えません。!= を使います/) do
      invariant(:i) { |s| s.n.ne(1) }
    end
    rejected(/not_ は使えません。! を使います/) do
      invariant(:i) { |s| s.on.not_ }
    end
    rejected(/\+ は演算子として書きます/) do
      invariant(:i) { |s| s.n.+(1) == 1 }
    end
    rejected(/< は演算子として書きます/) do
      invariant(:i) { |s| s.n.<(2) }
    end
    rejected(/== は演算子として書きます/) do
      invariant(:i) { |s| s.n.==(1) }
    end
    rejected(/! は前置の演算子として書きます/) do
      invariant(:i) { |s| s.on.! }
    end
  end

  def test_the_block_must_have_one_regular_positional_parameter
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant(:i) { true }
    end
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant(:i) { |s, other| true }
    end
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant(:i) { |s = nil| true }
    end
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant(:i) { |s, *rest| true }
    end
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant(:i) { |s, value: 1| true }
    end
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant(:i) { |(s)| true }
    end
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant(:i) { |s, &block| true }
    end
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant(:i) { |s; local| true }
    end
    rejected(/ブロックは通常の位置引数を1つ/) do
      invariant(:i) { it.n >= 0 }
    end
  end

  def test_the_body_must_be_one_expression
    rejected(/ブロックの本体は式1つにします（文が 2 個あります）/) do
      invariant(:i) do |s|
        s.n >= 0
        s.n <= 3
      end
    end
    rejected(/括弧の中は式1つにします/) do
      invariant(:i) { |s| (s.n >= 0; s.n <= 3) }
    end
    rejected(/ブロックの本体は式1つにします（文が 0 個あります）/) do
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
    assert_match(/メソッド呼び出し acceptable は使えません/, error.message)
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
    assert_match(/不変条件 i は、不変条件として定義済み/, error.message)
  end

  # ブロックの特定。ブロックを直接持つ呼び出しが invariant でなければ拒否する。
  def test_the_block_must_be_attached_directly_to_invariant_ast
    condition = proc { |s| s.n >= 0 }
    refused(/ブロックが invariant に直接付いていません（proc に付いています）/) do
      invariant(:i, &condition)
    end
    arrow = ->(s) { s.n >= 0 }
    refused(/同じ範囲のブロックがありません/) do
      invariant(:i, &arrow)
    end
    refused(/ブロックのソースを読めない/) do
      invariant(:i, &:itself)
    end
    refused(/ブロックが invariant に直接付いていません（send に付いています）/) do
      send(:invariant, :i) { |s| s.n >= 0 }
    end
    refused(/ブロックが invariant に直接付いていません（public_send に付いています）/) do
      public_send(:invariant, :i) { |s| s.n >= 0 }
    end
    refused(/ブロックが invariant に直接付いていません（checked に付いています）/) do
      define_singleton_method(:checked) { |name, &body| invariant(name, &body) }
      checked(:i) { |s| s.n >= 0 }
    end
    refused(/ブロックが invariant に直接付いていません（aliased に付いています）/) do
      singleton_class.alias_method(:aliased, :invariant)
      aliased(:i) { |s| s.n >= 0 }
    end
    refused(/invariant は受け手を付けずに呼びます/) do
      self.invariant(:i) { |s| s.n >= 0 }
    end
    assert_raises(Fmspec::BuildError) { base { invariant(:i) } }
  end

  def test_the_name_must_be_a_symbol_literal
    name = :i
    refused(/invariant の引数は、不変条件の名前のシンボルリテラル1つです/) do
      invariant(name) { |s| s.n >= 0 }
    end
    refused(/不変条件の名前はシンボルリテラルで書きます/) do
      invariant("i") { |s| s.n >= 0 }
    end
    refused(/invariant の引数は、不変条件の名前のシンボルリテラル1つです/) do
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
      assert_match(/ブロックが invariant に直接付いていません/, error.message, line)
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
      assert_raises(Fmspec::BuildError) { evaluate(path).call(proc { invariant(:i) { |s| s.n >= 0 } }) }
    end
    assert_match(/Fmspec\.define のブロックと同じファイルに書きます/, error.message)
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

  # docs/plans/invariant_ast_rewrite.md で「v0 で書ける」とした8件と、含意を足せば書ける2件（26番、28番）。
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
  # （docs/plans/invariant_ast_rewrite.md の31番）。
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
    rejected(/implies: bool の式が必要ですが、int の式です/, :composite) do
      invariant(:i) { |s| implies(s.n, true) }
    end
    rejected(/implies の引数は2個です（1個あります）/, :composite) do
      invariant(:i) { |s| implies(s.n > 0) }
    end
    rejected(/implies は使えません。implies\(a, b\) を使います/, :composite) do
      invariant(:i) { |s| (s.n > 0).implies(s.n > 1) }
    end
    rejected(/map のキー: .*の式が必要ですが、int の式です/, :composite) do
      invariant(:i) { |s| s.m[s.n] == 0 }
    end
    rejected(/列挙型 color に :blue はありません/, :composite) do
      invariant(:i) { |s| s.m[:blue] == 0 }
    end
    rejected(/record のフィールドは、シンボルリテラルで書きます/, :composite) do
      invariant(:i) { |s| s.r[s.n] == 0 }
    end
    rejected(/フィールド missing はありません/, :composite) do
      invariant(:i) { |s| s.r[:missing] == 0 }
    end
    rejected(/tuple の要素の位置は、整数リテラルで書きます/, :composite) do
      invariant(:i) { |s| s.t[s.n] == 0 }
    end
    rejected(/の要素の位置は 0 から 1 の整数です/, :composite) do
      invariant(:i) { |s| s.t[5] == 0 }
    end
    rejected(/\[\] は tuple、record、list_of、map_of の式に使います（int の式です）/, :composite) do
      invariant(:i) { |s| s.n[0] == 0 }
    end
    rejected(/\[\] は x\[k\] の形で書きます/, :composite) do
      invariant(:i) { |s| s.m.[](:red) == 0 }
    end
    rejected(/none\? は option の式に使います/, :composite) do
      invariant(:i) { |s| s.n.none? }
    end
    rejected(/none\? には、引数もブロックも付けられません/, :composite) do
      invariant(:i) { |s| s.o.none?(1) }
    end
    rejected(/include\? は set_of と list_of の式に使います/, :composite) do
      invariant(:i) { |s| s.m.include?(:red) }
    end
    rejected(/include\? の引数: .*の式が必要ですが、int の式です/, :composite) do
      invariant(:i) { |s| s.set.include?(1) }
    end
    rejected(/同じ型の式どうしを比べます/, :composite) do
      invariant(:i) { |s| s.o == s.r[:tag] }
    end
  end

  # 型の決まらないリテラル（Enum のラベル、配列で書いた Tuple か List の値、Hash で書いた Record か Map の値）は、
  # 相手から型が決まる場所にだけ書ける。
  def test_untyped_literals_need_a_typed_counterpart
    rejected(/要素が 2 個の Array が必要です/, :composite) do
      invariant(:i) { |s| s.t == [1] }
    end
    rejected(/配列で書いた値は、int の式とは比べられません/, :composite) do
      invariant(:i) { |s| s.n == [1, 2] }
    end
    rejected(/両側が型の決まらないリテラルでは、比べる型が決まりません/, :composite) do
      invariant(:i) { |_s| [1, 2] == [1, 2] }
    end
    rejected(/両方の枝が型の決まらないリテラルの if は、相手から型が決まる場所/, :composite) do
      invariant(:i) { |s| s.n > 0 ? [1, :red] : [2, :green] }
    end
    rejected(/配列の中に、引数展開やキーと値の組は書けません/, :composite) do
      invariant(:i) { |s| s.t == [*[1], :red] }
    end
    rejected(/Hash で書いた値は、int の式とは比べられません/, :composite) do
      invariant(:i) { |s| s.n == { x: 1 } }
    end
    rejected(/Hash で書いた Map の値 は、record\(/, :composite) do
      invariant(:i) { |s| s.r == { 1 => 1, tag: :red } }
    end
    rejected(/要素が 2 個以下の Array が必要です/, :composite) do
      invariant(:i) { |s| s.l == [1, 1, 1] }
    end
    rejected(/列挙型 color に :blue はありません/, :composite) do
      invariant(:i) { |s| s.m == { blue: 0 } }
    end
    rejected(/構築時の値の Hash は、Map の値として使えません/, :composite) do
      counts = { red: 0 } # rubocop:disable Lint/UselessAssignment
      invariant(:i) { |s| s.m == counts }
    end
    rejected(/フィールド x, tag の Hash が必要です/, :composite) do
      invariant(:i) { |s| s.r == { x: 1 } }
    end
    rejected(/Set\[...\] で書いた Set の値は、int の式とは比べられません/, :composite) do
      invariant(:i) { |s| s.n == Set[] }
    end
    rejected(/Set\[...\] の中に、引数展開やキーと値の組は書けません/, :composite) do
      invariant(:i) { |s| s.set == Set[*[:red]] }
    end
    rejected(/両側が型の決まらないリテラルでは、比べる型が決まりません/, :composite) do
      invariant(:i) { |_s| Set[] == Set[] }
    end
    rejected(/Ruby の定数は、A::B の形では参照できません/, :composite) do
      invariant(:i) { |s| s.set == ::Set[:red] }
    end
    rejected(/nil は、int の式とは比べられません/, :composite) do
      invariant(:i) { |s| s.n == nil } # rubocop:disable Style/NilComparison
    end
    rejected(/型の決まらないリテラルの some\(...\) は、int の式とは比べられません/, :composite) do
      invariant(:i) { |s| s.n == some(:red) }
    end
    rejected(/Enum のラベル :red は、option\(enum\(color\)\) の式とは比べられません。値のある Option は some\(:red\) と書きます/, :composite) do
      invariant(:i) { |s| s.o == :red }
    end
    rejected(/some\(nil\) は書けません/, :composite) do
      invariant(:i) { |s| s.o == some(nil) }
    end
  end

  def test_quantifier_errors_are_reported
    rejected(/列挙型 missing は宣言されていません/, :composite) do
      invariant(:i) { |_s| forall(:missing) { |c| c == c } }
    end
    rejected(/forall の範囲は、Enum の名前のシンボルか、set_of、map_of、list_of の式にします（int の式です）/, :composite) do
      invariant(:i) { |s| forall(s.n) { |c| c > 0 } }
    end
    rejected(/束縛変数 s は、外側の名前と重なっています/, :composite) do
      invariant(:i) { |s| forall(:color) { |s| true } }
    end
    rejected(/束縛変数 c は、外側の名前と重なっています/, :composite) do
      invariant(:i) { |_s| forall(:color) { |c| exists(:color) { |c| true } } }
    end
    rejected(/ブロックは通常の位置引数を1つ/, :composite) do
      invariant(:i) { |_s| forall(:color) { |c, d| true } }
    end
    rejected(/forall の本体: bool の式が必要ですが/, :composite) do
      invariant(:i) { |_s| forall(:color) { |c| c } }
    end
    rejected(/ブロックの本体は式1つにします/, :composite) do
      invariant(:i) do |s|
        forall(:color) do |c|
          s.m[c] > 0
          true
        end
      end
    end
    rejected(/exists には、束縛変数を受け取るブロックを直接付けます/, :composite) do
      invariant(:i) { |_s| exists(:color) }
    end
    body = proc { |_c| true }
    rejected(/forall には、束縛変数を受け取るブロックを直接付けます/, :composite) do
      invariant(:i) { |_s| forall(:color, &body) }
    end
    rejected(/all\? は使えません。forall\(範囲\) \{ \|x\| 式 \} を使います/, :composite) do
      invariant(:i) { |s| s.set.all? { |c| c == :red } }
    end
    # 束縛変数は、ブロックの外では使えない。
    rejected(/呼び出し c は使えません/, :composite) do
      invariant(:i) { |_s| forall(:color) { |c| c == :red } && c == :red }
    end
  end

  # 式の定義（define）の誤り。定義の誤りは、定義の名前と、ファイルの行と列が付く。
  def test_definition_errors_are_reported
    defined = lambda do |pattern, &block|
      error = assert_raises(Fmspec::BuildError) { composite(&block) }
      assert_match pattern, error.message
      assert_match(/定義 \S+: #{Regexp.escape(__FILE__)}:\d+(:\d+)?: /, error.message)
    end
    # 本体は構築時の値を読めるので、本体の中のブロックの引数は、外側のローカル変数と重ねない。
    outer = 1
    defined.(/ブロックの引数 outer が、外側のローカル変数と重なっています/) do
      define(:f) { |x| forall(:color) { |outer| x == outer } }
    end
    defined.(/ブロックの引数 x が、定義の引数と重なっています/) do
      define(:f) { |x| forall(:color) { |x| x == :red } }
    end
    defined.(/定義の本体は式1つにします/) do
      define(:f) do |x|
        x
        x
      end
    end
    defined.(/定義のブロックは、通常の位置引数だけを受け取ります/) { define(:f) { |x, y = 1| x + y } }
    defined.(/implies は式の関数の名前なので、定義の名前にできません/) { define(:implies) { |x| x } }
    defined.(/f は定義済みです/) do
      define(:f) { |x| x }
      define(:f) { |x| x }
    end
    defined.(/define の引数は、定義の名前のシンボル1つです/) { define("f") { |x| x } }

    rejected(/inc の引数は1個です（2個あります）/, :composite) do
      define(:inc) { |x| x + 1 }
      invariant(:i) { |s| inc(s.n, 1) <= 2 }
    end
    rejected(/定義 inc の呼び出しにブロックは渡せません/, :composite) do
      define(:inc) { |x| x + 1 }
      invariant(:i) { |s| inc(s.n) { |y| y } <= 2 }
    end
    rejected(/定義の本体からは、それより前に定義したものだけを呼べます（g）/, :composite) do
      define(:f) { |x| g(x) }
      define(:g) { |x| x + 1 }
      invariant(:i) { |s| f(s.n) <= 2 }
    end
    rejected(/定義の本体からは、それより前に定義したものだけを呼べます（f）/, :composite) do
      define(:f) { |x| f(x) }
      invariant(:i) { |s| f(s.n) <= 2 }
    end
    # 本体のブロックの引数が、呼び出しの引数の名前を捕まえる展開は拒否する。
    rejected(/定義 other を展開すると、ブロックの引数 c が、引数の式の名前 c を捕まえます/, :composite) do
      define(:other) { |x| exists(:color) { |c| c != x } }
      invariant(:i) { |_s| forall(:color) { |c| other(c) } }
    end
    # 引数の式の量化が、展開で本体の同じ名前の束縛変数の量化の中に入る展開も拒否する。
    rejected(/束縛変数 c は、定義か expr の展開で、同じ名前の束縛変数の量化の中に入ります/, :composite) do
      define(:every) { |x| forall(:color) { |c| x } }
      invariant(:i) { |_s| every(every(true)) }
    end
    rejected(/lambda は呼べません。式に名前を付けるには、define\(:名前\)/, :composite) do
      inc = ->(x) { x + 1 }
      invariant(:i) { |s| inc.(s.n) <= 2 }
    end
    # 定義の本体は閉じているので、状態は引数で渡す。
    rejected(/定義の本体では、状態を引数に取って s\.n と参照できません/, :composite) do
      define(:low) { |s| s.n < 2 }
      invariant(:i) { |s| low(s) }
    end
  end

  # 本体の途中の代入 `名前 = 式` は、式ブロックの直下と関数の本体に、最後の式の前にだけ書ける。
  def test_body_local_errors_are_reported
    rejected(/外側のローカル変数 outer には代入できません/) do
      outer = 1
      invariant(:i) do |s|
        outer = s.n
        outer > 0
      end
    end
    rejected(/代入の右辺は、代入する名前 x を参照できません/) do
      invariant(:i) do |s|
        x = s.n + x
        x > 0
      end
    end
    rejected(/x は、この本体ですでに代入しています/) do
      invariant(:i) do |s|
        x = s.n
        x = s.n + 1
        x > 0
      end
    end
    rejected(/s は、ブロックの引数か外側の名前と重なっています/) do
      invariant(:i) do |s|
        s = 1
        s > 0
      end
    end
    rejected(/ready は関数か定義の名前なので、代入する名前にできません/) do
      define(:ready) { |x| x > 0 }
      invariant(:i) do |s|
        ready = s.n
        ready > 0
      end
    end
    rejected(/代入の右辺には、ブロック（量化や繰り返し）を書けません/) do
      invariant(:i) do |s|
        every = forall(:color) { |c| c == s.c }
        every
      end
    end
    rejected(/本体の最後には、代入ではなく式を書きます/) do
      invariant(:i) do |s|
        x = s.n > 0
        y = x
      end
    end
    rejected(/ブロックの本体は式1つにします（文が 2 個あります）/) do
      invariant(:i) do |s|
        s.n > 0
        s.on
      end
    end
    # 量化などの内側のブロックの中には書けない。
    rejected(/ブロックの本体は式1つにします（文が 2 個あります）/) do
      invariant(:i) do |s|
        forall(:color) do |c|
          same = c == s.c
          same
        end
      end
    end
    # 量化のブロックの引数は、本体の途中の値の名前とも、その右辺が参照する名前とも重ねられない。
    rejected(/束縛変数 x は、外側の名前と重なっています/) do
      invariant(:i) do |s|
        x = s.n
        forall(:color) { |x| x == s.c } && x >= 0
      end
    end
    rejected(/束縛変数 k は、本体の途中の値 y の右辺が参照する名前と重なっています/) do
      k = 2
      invariant(:i) do |s|
        y = s.n + k
        forall(int(0..2)) { |k| y >= k - 5 }
      end
    end
    # まだ代入していない名前は、Ruby ではメソッドの呼び出しになる。
    rejected(/呼び出し later は使えません/) do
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
    assert_match(/ブロックの本体は式1つにします（文が 2 個あります）。expr の途中の値は、別の expr に分けて名前を付けます/, error.message)
    error = assert_raises(Fmspec::BuildError) do
      base do
        define(:f) do |x|
          y = x
          y
        end
      end
    end
    assert_match(/定義の本体は式1つにします（文が 2 個あります）/, error.message)
    error = assert_raises(Fmspec::BuildError) do
      base do
        function(:f, x: int(0..3), returns: int(0..3)) do |x|
          y = x
          decreases(0) { y }
        end
      end
    end
    assert_match(/decreases の前には代入を書けません。代入は decreases のブロックの中に書きます/, error.message)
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
    assert_match(/操作 go の guard: .*束縛変数 c は、定義か expr の展開で、同じ名前の束縛変数の量化の中に入ります/, error.message)
  end

  def test_process_state_errors_are_reported
    rejected(/プロセス worker の状態は、worker\[番号\]\.名前 の形で参照します/, :composite) do
      invariant(:i) { |s| s.worker == 0 }
    end
    rejected(/プロセス worker の状態は、worker\[番号\]\.名前 の形で参照します/, :composite) do
      invariant(:i) { |s| s.worker[0] == 0 }
    end
    rejected(/プロセス worker のインスタンスの番号は、整数リテラル、プロセスのブロックの引数、整数の構築時の値で書きます/, :composite) do
      invariant(:i) { |s| s.worker[s.n].holding }
    end
    rejected(/プロセス worker のインスタンスの番号は 0\.\.1 です/, :composite) do
      invariant(:i) { |s| s.worker[2].holding }
    end
    rejected(/未定義の状態変数または定数です: worker\[0\]\.missing/, :composite) do
      invariant(:i) { |s| s.worker[0].missing }
    end
    rejected(/worker\[0\]\.crashed は crash: :abort か retries: のプロセスで使えます/, :composite) do
      invariant(:i) { |s| s.worker[0].crashed }
    end
    rejected(/\[\] は x\[k\] の形で書きます/, :composite) do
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
    rejected(/all\? には、インスタンスを受け取るブロックを直接付けます/, :composite) do
      invariant(:i) { |s| s.worker.all? }
    end
    body = proc { |_w| true }
    rejected(/count には、インスタンスを受け取るブロックを直接付けます/, :composite) do
      invariant(:i) { |s| s.worker.count(&body) == 0 }
    end
    rejected(/count の引数は0個です（1個あります）/, :composite) do
      invariant(:i) { |s| s.worker.count(1) { |w| w.holding } == 0 }
    end
    rejected(/ブロックは、インスタンスと、その番号（省略できる）を受け取ります/, :composite) do
      invariant(:i) { |s| s.worker.all? { |w, i, extra| true } }
    end
    rejected(/ブロックは、インスタンスと、その番号（省略できる）を受け取ります/, :composite) do
      invariant(:i) { |s| s.worker.all? { true } }
    end
    rejected(/束縛変数 s は、外側の名前と重なっています/, :composite) do
      invariant(:i) { |s| s.worker.all? { |s| true } }
    end
    rejected(/束縛変数 w は、外側の名前と重なっています/, :composite) do
      invariant(:i) { |s| s.worker.all? { |w| s.worker.any? { |w| w.holding } } }
    end
    rejected(/束縛変数 i は、外側の名前と重なっています/, :composite) do
      invariant(:i) { |s| s.worker.all? { |w, i| forall(:color) { |i| w.holding } } }
    end
    rejected(/w はプロセス worker のインスタンスです。w\.名前 で状態を参照します/, :composite) do
      invariant(:i) { |s| s.worker.all? { |w| w } }
    end
    rejected(/未定義の状態変数または定数です: worker\[0\]\.missing/, :composite) do
      invariant(:i) { |s| s.worker.all? { |w| w.missing } }
    end
    rejected(/any\? の本体: bool の式が必要ですが、int の式です/, :composite) do
      invariant(:i) { |s| s.worker.any? { |_w, i| i } }
    end
    rejected(/メソッド呼び出し count は使えません/, :composite) do
      invariant(:i) { |s| s.set.count { |c| c == :red } == 0 }
    end
    rejected(/メソッド呼び出し map は使えません/, :composite) do
      invariant(:i) { |s| s.worker.map { |w| w.holding } }
    end
    # インスタンスの変数は、ブロックの外では使えない。
    rejected(/メソッド呼び出し holding は使えません/, :composite) do
      invariant(:i) { |s| s.worker.all? { |w| w.holding } && w.holding }
    end
  end

end
