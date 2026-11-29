# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"

# docs/plans/invariant_ast.md の試行。invariant_ast のブロックを、Prism の構文木から IR の式へ変換する。
# ブロックは実行しないので、Ruby のヘルパーの副作用も起きない。
class InvariantAstTest < Minitest::Test
  def test_the_plan_example_lowers_to_the_ir
    lines = {}
    model = Fmspec.define(:tickets) do
      state :sold, int(0..4), initial: 0
      constant :capacity, 3

      lines[:declaration] = __LINE__
      invariant_ast(:within_capacity) do |s|
        s.sold >= 0 && s.sold <= s.capacity
      end
    end
    invariant = model.to_ir["invariants"].first
    assert_equal "within_capacity", invariant["name"]
    assert_equal({
      "all" => [
        { "ge" => [{ "var" => 0 }, { "int" => 0 }] },
        { "le" => [{ "var" => 0 }, { "const" => "capacity" }] }
      ]
    }, invariant["expr"])
    assert_equal lines[:declaration] + 1, invariant["source"]["line"]
    assert_match(/invariant_ast_test\.rb\z/, invariant["source"]["file"])
    # 参照した定数を、IR の定数の節に出す。
    assert_equal [{ "name" => "capacity",
                    "type" => { "int" => { "min" => Fmspec::I64_MIN, "max" => Fmspec::I64_MAX } },
                    "value" => { "int" => 3 } }], model.to_ir["constants"]
  end

  def test_matches_the_tracing_invariant_exactly_when_no_constants_are_involved
    dsl = Fmspec.define(:bounded) do
      state :sold, int(0..4), initial: 0
      invariant(:bounded) { |s| (s.sold >= 0) & (s.sold <= 3) }
    end
    ast = Fmspec.define(:bounded) do
      state :sold, int(0..4), initial: 0
      invariant_ast(:bounded) { |s| s.sold >= 0 && s.sold <= 3 }
    end
    assert_equal without_sources(dsl.to_ir), without_sources(ast.to_ir)
    assert_equal dsl.check.status, ast.check.status
    assert ast.check.verified?
  end

  def test_agrees_with_the_tracing_invariant_on_the_tickets_model
    dsl = Fmspec.define(:tickets) do
      state :sold, int(0..4), initial: 0
      constant :capacity, 3

      action :purchase, quantity: 1..2 do |s, quantity|
        guard s.sold + quantity <= s.capacity
        update sold: s.sold + quantity
      end

      invariant(:capacity_respected) { |s| s.sold <= s.capacity }
    end
    ast = Fmspec.define(:tickets) do
      state :sold, int(0..4), initial: 0
      constant :capacity, 3

      action :purchase, quantity: 1..2 do |s, quantity|
        guard s.sold + quantity <= s.capacity
        update sold: s.sold + quantity
      end

      invariant_ast(:capacity_respected) { |s| s.sold <= s.capacity }
    end
    assert_equal dsl.check.status, ast.check.status
    assert_equal dsl.check.visited_states, ast.check.visited_states
    assert_equal dsl.with(capacity: 2).check.status, ast.with(capacity: 2).check.status
  end

  def test_violations_report_the_name_and_the_declaration_site
    lines = {}
    model = Fmspec.define(:tickets) do
      state :sold, int(0..4), initial: 0
      constant :capacity, 3

      action(:purchase) { |_s| update sold: 4 }

      lines[:declaration] = __LINE__
      invariant_ast(:within_capacity) { |s| s.sold <= s.capacity }
    end
    result = model.check
    assert_equal :violated, result.status
    assert_equal "within_capacity", result.property["name"]
    assert_equal lines[:declaration] + 1, result.property["source"]["line"]
    assert_match(/invariant_ast_test\.rb\z/, result.property["source"]["file"])
  end

  def test_rebuilt_models_evaluate_the_overridden_constant
    model = Fmspec.define(:tickets) do
      state :sold, int(0..4), initial: 0
      constant :capacity, 3

      invariant_ast(:within_capacity) { |s| s.sold <= s.capacity }
    end
    # 式の定数参照は同じ名前を指し、作り直したモデルの宣言値で評価される。
    overridden = model.with(capacity: 2)
    assert_equal({ "le" => [{ "var" => 0 }, { "const" => "capacity" }] },
                 overridden.to_ir["invariants"][0]["expr"])
    assert_equal({ "int" => 2 }, overridden.to_ir["constants"][0]["value"])
    assert overridden.check.verified?
    assert_equal :violated, model.with(capacity: -1).check.status
  end

  def test_models_that_do_not_reference_constants_keep_the_ir_unchanged
    model = Fmspec.define(:tickets) do
      state :sold, int(0..4), initial: 0
      constant :capacity, 3
      invariant(:capacity_respected) { |s| s.sold <= s.capacity }
    end
    assert_nil model.to_ir["constants"]
  end

  def test_the_engine_accepts_the_registered_ir_and_selects_it
    model = TestModels.ast_tickets
    assert model.check.verified?
    assert model.check(invariants: [:within_capacity]).verified?

    both = Fmspec.define(:pair) do
      state :n, int(0..3), initial: 0
      invariant_ast(:broken) { |s| s.n > 100 }
      invariant_ast(:fine) { |s| s.n <= 3 }
    end
    assert both.check(invariants: [:fine]).verified?
    assert_equal :violated, both.check(invariants: [:broken]).status
  end

  def test_duplicate_names_are_rejected_across_the_two_forms
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.define(:m) do
        state :n, int(0..3), initial: 0
        invariant(:x) { |s| s.n > 0 }
        invariant_ast(:x) { |s| s.n > 0 }
      end
    end
    assert_match(/不変条件 x は、不変条件として定義済みです/, error.message)
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.define(:m) do
        state :n, int(0..3), initial: 0
        invariant_ast(:x) { |s| s.n > 0 }
        invariant(:x) { |s| s.n > 0 }
      end
    end
    assert_match(/不変条件 x は、不変条件として定義済みです/, error.message)
  end

  def test_mixes_with_the_tracing_invariant
    model = Fmspec.define(:m) do
      state :n, int(0..3), initial: 0
      invariant(:traced) { |s| s.n <= 3 }
      invariant_ast(:converted) { |s| s.n >= 0 }
    end
    assert model.check.verified?
    assert_equal %w[traced converted], model.to_ir["invariants"].map { |i| i["name"] }
  end

  def test_helper_calls_are_rejected_without_running_the_block
    calls = []
    helper = ->(x) { calls << x; true }
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.define(:m) do
        state :n, int(0..3), initial: 0
        check = helper
        invariant_ast(:x) { |s| check.call(s.n.eq(0)) && s.n > 0 }
      end
    end
    assert_match(/メソッド呼び出し \.call は使えません/, error.message)
    assert_empty calls

    error = assert_raises(Fmspec::BuildError) do
      Fmspec.define(:m) do
        state :n, int(0..3), initial: 0
        invariant_ast(:x) { |s| acceptable(s.n.eq(0)) }
      end
    end
    assert_match(/呼び出し acceptable\(\.\.\.\) は使えません/, error.message)
  end

  def test_short_circuit_skips_the_division_and_reports_it_when_evaluated
    skipped = Fmspec.define(:m) do
      state :n, int(0..3), initial: 0
      invariant_ast(:divides) { |s| false && (1 / 0).eq(s.n) }
    end
    # 左辺が偽なので、割り算は評価しない。式は偽を返す。
    assert_equal :violated, skipped.check.status

    divided = Fmspec.define(:m) do
      state :n, int(0..3), initial: 0
      invariant_ast(:divides) { |s| true && (1 / 0).eq(s.n) }
    end
    result = divided.check
    assert_equal :error, result.status
    assert_equal "division_by_zero", result.property["error"]["kind"]
    assert_equal "divides", result.property["name"]
  end

  def test_eq_and_ne_match_the_operator_forms
    model = Fmspec.define(:orders) do
      status = enum(:status, :open, :closed)
      state :status, status, initial: :open

      invariant_ast(:eq_operator) { |s| s.status == :closed }
      invariant_ast(:eq_method) { |s| s.status.eq(:closed) }
      invariant_ast(:eq_label_left) { |s| :closed == s.status }
      invariant_ast(:ne_operator) { |s| s.status != :closed }
      invariant_ast(:ne_method) { |s| s.status.ne(:closed) }
      invariant_ast(:ne_label_left) { |s| :closed != s.status }
    end
    exprs = model.to_ir["invariants"].to_h { |i| [i["name"], i["expr"]] }
    label = { "enum" => { "type" => "status", "variant" => "closed" } }
    assert_equal({ "eq" => [{ "var" => 0 }, label] }, exprs["eq_operator"])
    assert_equal exprs["eq_operator"], exprs["eq_method"]
    assert_equal({ "eq" => [label, { "var" => 0 }] }, exprs["eq_label_left"])
    assert_equal({ "ne" => [{ "var" => 0 }, label] }, exprs["ne_operator"])
    assert_equal exprs["ne_operator"], exprs["ne_method"]
    assert_equal({ "ne" => [label, { "var" => 0 }] }, exprs["ne_label_left"])
  end

  def test_enum_labels_are_resolved_by_the_other_side_of_the_comparison
    model = Fmspec.define(:orders) do
      status = enum(:status, :open, :closed)
      state :status, status, initial: :open
      state :pending, int(0..3), initial: 0
      constant :settled, :closed
      closed = :closed

      invariant_ast(:settled_is_closed) { |s| s.settled == s.status }
      invariant_ast(:captured_label, capture: { closed: closed }) { |s| s.pending.eq(0) && s.status != closed }
    end
    exprs = model.to_ir["invariants"].to_h { |i| [i["name"], i["expr"]] }
    label = { "enum" => { "type" => "status", "variant" => "closed" } }
    assert_equal({ "eq" => [{ "const" => "settled" }, { "var" => 0 }] }, exprs["settled_is_closed"])
    assert_equal({ "all" => [{ "eq" => [{ "var" => 1 }, { "int" => 0 }] }, { "ne" => [{ "var" => 0 }, label] }] },
                 exprs["captured_label"])
    assert_equal({ "name" => "settled", "type" => { "enum" => "status" },
                    "value" => label }, model.to_ir["constants"].first)
  end

  def test_unresolvable_enum_comparisons_are_rejected
    rejected(/列挙型 status に :shipped はありません/) do
      status = enum(:status, :open, :closed)
      state :status, status, initial: :open
      invariant_ast(:x) { |s| s.status == :shipped }
    end
    rejected(/比較の両側がシンボルリテラルでは、Enum の型が決まりません/) do
      invariant_ast(:x) { |s| :open == :closed }
    end
    rejected(/シンボル :open は Enum の式と比べます（int の式です）/) do
      invariant_ast(:x) { |s| s.n == :open }
    end
    rejected(/==: 同じ型の式どうしを比べます（enum\(one\) と enum\(two\)）/) do
      one = enum(:one, :x)
      two = enum(:two, :x)
      state :a, one, initial: :x
      state :b, two, initial: :x
      invariant_ast(:x) { |s| s.a == s.b }
    end
    rejected(/取り込んだ Enum のラベル :closed は ==、!=、eq、ne の比較の中で使います/) do
      status = enum(:status, :open, :closed)
      state :status, status, initial: :open
      closed = :closed
      invariant_ast(:x, capture: { closed: closed }) { |s| closed && s.status == closed }
    end
  end

  def test_capture_takes_values_at_declaration_time
    outer = 3
    model = Fmspec.define(:bounded) do
      state :n, int(0..3), initial: 0
      bound = outer
      invariant_ast(:bounded, capture: { bound: bound }) { |s| s.n <= bound }
    end
    assert_equal({ "le" => [{ "var" => 0 }, { "int" => 3 }] }, model.to_ir["invariants"][0]["expr"])
    # 外側の変数を後で代入し直しても、構築済みのモデルの IR は変わらない。
    outer = 1
    assert_equal({ "le" => [{ "var" => 0 }, { "int" => 3 }] }, model.to_ir["invariants"][0]["expr"])

    flags = Fmspec.define(:flags) do
      state :on, bool, initial: false
      enabled = true
      invariant_ast(:x, capture: { enabled: enabled }) { |s| s.on || enabled }
    end
    assert_equal({ "any" => [{ "var" => 0 }, { "bool" => true }] }, flags.to_ir["invariants"][0]["expr"])
    assert flags.check.verified?
  end

  def test_capture_rejects_unknown_names_and_values
    rejected(/取り込んでいないローカル変数です: bound。capture: に/) do
      bound = 3
      invariant_ast(:bounded) { |s| s.n <= bound }
    end
    rejected(/capture: のキー :s はブロックの引数名と同じにはできません/) do
      invariant_ast(:x, capture: { s: 1 }) { |s| s.n > 0 }
    end
    rejected(/capture: の :bound が符号付き64ビット整数に収まりません/) do
      bound = 2**63
      invariant_ast(:x, capture: { bound: bound }) { |s| s.n <= bound }
    end
    rejected(/capture: の :bound は整数、真偽値、または Enum のラベルの Symbol にします: "3"/) do
      bound = "3"
      invariant_ast(:x, capture: { bound: bound }) { |s| s.n <= bound }
    end
    rejected(/capture: のキーは Symbol で書きます: "bound"/) do
      bound = 3
      invariant_ast(:x, capture: { "bound" => bound }) { |s| s.n <= bound }
    end
  end

  def test_ite_lowers_and_checks_the_branches
    model = Fmspec.define(:m) do
      state :n, int(0..3), initial: 0
      state :on, bool, initial: false
      invariant_ast(:pick) { |s| ite(s.on, s.n <= 3, s.n >= 0) }
    end
    assert_equal({ "ite" => [{ "var" => 1 }, { "le" => [{ "var" => 0 }, { "int" => 3 }] },
                             { "ge" => [{ "var" => 0 }, { "int" => 0 }] }] },
                 model.to_ir["invariants"][0]["expr"])
    assert model.check.verified?

    rejected(/ite: 2つの枝は同じ型にします（int と bool）/) do
      invariant_ast(:x) { |s| ite(s.on, 1, true) }
    end
    rejected(/ite の条件: bool の式が必要ですが、int の式です/) do
      invariant_ast(:x) { |s| ite(s.n, 1, 2) }
    end
    rejected(/Enum のラベルは ==、!=、eq、ne の比較の中で使います/) do
      status = enum(:status, :open, :closed)
      state :status, status, initial: :open
      invariant_ast(:x) { |s| ite(s.on, :closed, s.status) == s.status }
    end
  end

  def test_conversion_errors_report_the_position
    rejected(/不変条件 x: .*:\d+:\d+: 未定義の状態変数または定数です: missing/) do
      invariant_ast(:x) { |s| s.missing > 0 }
    end
    rejected(/add: int の式が必要ですが、bool の式です/) do
      invariant_ast(:x) { |s| s.on + 1 > 0 }
    end
    rejected(/all: bool の式が必要ですが、int の式です/) do
      invariant_ast(:x) { |s| s.n && s.n < 3 }
    end
    rejected(/invariant_ast の本体: bool の式が必要ですが、int の式です/) do
      invariant_ast(:x) { |s| s.n + 1 }
    end
    rejected(/ブロックの本体は式1つにします（文が 2 個あります）/) do
      invariant_ast(:x) { |s|
        s.n > 0
        s.n < 3
      }
    end
    rejected(/if と条件演算子は使えません。条件式は ite\(条件, 真の値, 偽の値\) で書きます/) do
      invariant_ast(:x) { |s| if s.on then true else false end }
    end
    rejected(/and は使えません。&& を使います/) do
      invariant_ast(:x) { |s| s.on and true }
    end
    rejected(/not は使えません。! を使います/) do
      invariant_ast(:x) { |s| not s.on }
    end
    rejected(/:s は記号的な状態です。s\.名前 で状態変数と定数を参照します/) do
      invariant_ast(:x) { |s| s }
    end
    rejected(/状態の参照 :n には引数もブロックも渡せません/) do
      invariant_ast(:x) { |s| s.n(1) > 0 }
    end
    rejected(/整数リテラルが符号付き64ビット整数に収まりません/) do
      invariant_ast(:x) { |s| s.n < 9223372036854775808 }
    end
  end

  def test_the_block_and_the_name_are_located_on_the_source
    rejected(/ブロックは \|s\| のように、通常の位置引数を1つだけ受け取ります/) do
      invariant_ast(:x) { |s, t| s.n > 0 }
    end
    rejected(/別に作った Proc を &block で渡すことはできません/) do
      check = ->(s) { s.n > 0 }
      invariant_ast(:x, &check)
    end
    rejected(/invariant_ast の呼び出しが見つかりません。/) do
      __send__(:invariant_ast, :x) { |s| s.n > 0 }
    end
    rejected(/不変条件の名前はシンボルリテラルで書きます（:a を渡しています）/) do
      %i[a b].each { |k| invariant_ast(k) { |s| s.n > 0 } }
    end
    rejected(/不変条件の名前はシンボルリテラルで書きます（"x" を渡しています）/) do
      invariant_ast("x") { |s| s.n > 0 }
    end
    rejected(/ブロックのソースを読めません/) do
      instance_eval("invariant_ast(:x) { |s| s.n > 0 }", "generated")
    end
  end

  private

  # `rejected` に渡すブロックは、Fmspec.define の中身として実行する。
  def rejected(pattern, &block)
    error = assert_raises(Fmspec::BuildError) { define_model(&block) }
    assert_match pattern, error.message
  end

  def define_model(&block)
    Fmspec.define(:m) do
      enum(:status, :open, :closed)
      state :n, int(0..3), initial: 0
      state :on, bool, initial: false
      instance_eval(&block)
    end
  end
end
