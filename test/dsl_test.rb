# frozen_string_literal: true

require_relative "test_helper"
require "fmspec/dsl"

# 仕様の記述の誤りを、仕様の構築時に診断する。
class DslTest < Minitest::Test
  def base(&block)
    Fmspec.define(:m) do
      enum(:color, :red, :green)
      state :n, int(0..3), initial: 0
      state :on, bool, initial: false
      state :c, enum(:color, :red, :green), initial: :red
      constant :limit, 3
      instance_eval(&block)
    end
  end

  def rejected(pattern, &block)
    error = assert_raises(Fmspec::BuildError) { base(&block) }
    assert_match pattern, error.message
  end

  def test_types_and_initial_values
    rejected(/整数型の範囲が不正です/) { state :x, int(3..0), initial: 0 }
    rejected(/符号付き64ビット整数に収めます/) { state :x, int(0..(2**63)), initial: 0 }
    # 終わりを含まない範囲も、1を引く前の終わりが64ビット整数に収まることを確かめる。
    rejected(/符号付き64ビット整数に収めます: 0\.\.\.9223372036854775808/) { state :x, int(0...(2**63)), initial: 0 }
    rejected(/整数型の範囲が不正です: 0\.\.\.0/) { state :x, int(0...0), initial: 0 }
    rejected(/整数型の範囲が不正です: -9223372036854775808\.\.\.-9223372036854775808/) do
      state :x, int(Fmspec::I64_MIN...Fmspec::I64_MIN), initial: 0
    end
    rejected(/初期値 4 が int\(0\.\.3\) の範囲外/) { state :x, int(0..3), initial: 4 }
    rejected(/整数が必要です/) { state :x, int(0..3), initial: true }
    rejected(/true か false が必要です/) { state :x, bool, initial: 0 }
    rejected(/列挙型 color に :blue はありません/) { state :x, enum(:color, :red, :green), initial: :blue }
    rejected(/型が必要です/) { state :x, :int, initial: 0 }
    rejected(/別のラベルで宣言済み/) { enum(:color, :red) }
    rejected(/ラベルが1つ以上必要/) { enum(:empty) }
    model = base { state :x, 1...4, initial: 3 }
    assert_equal({ "int" => { "min" => 1, "max" => 3 } }, model.to_ir["states"][3]["type"])
  end

  def test_duplicate_and_undefined_names
    rejected(/状態変数 n は、状態変数として定義済み/) { state :n, bool, initial: true }
    rejected(/定数 n は、状態変数として定義済み/) { constant :n, 1 }
    rejected(/操作 a は、操作として定義済み/) do
      action(:a) { |_s| unchanged }
      action(:a) { |_s| unchanged }
    end
    rejected(/不変条件 i は、不変条件として定義済み/) do
      invariant(:i) { |_s| true }
      invariant(:i) { |_s| true }
    end
    rejected(/遷移契約 e は、遷移契約として定義済み/) do
      action :a do |_s|
        ensures(:e) { |_after| true }
        ensures(:e) { |_after| true }
      end
    end
    rejected(/未定義の状態変数です: missing/) { invariant(:i) { |s| s.missing > 0 } }
    # 定数は const(:名前) で参照する。s.名前 と t.名前 は状態変数だけを指す。
    rejected(/定数 limit は const\(:limit\) で参照します/) { invariant(:i) { |s| s.n <= s.limit } }
    rejected(/定数 limit は const\(:limit\) で参照します/) do
      action :a do |s|
        update(:n) { s.n }
        ensures(:e) { |t| t.n <= t.limit }
      end
    end
    rejected(/未定義の定数です: missing/) { invariant(:i) { |s| s.n <= const(:missing) } }
    rejected(/未定義の状態変数です: missing/) { action(:a) { |_s| update(:missing) { 1 } } }
    rejected(/terminal は1つだけ/) do
      terminal { |_s| true }
      terminal { |_s| true }
    end
  end

  def test_expression_types
    rejected(/\+: int の式が必要ですが、bool の式です/) { invariant(:i) { |s| (s.on + 1) > 0 } }
    rejected(/&&: bool の式が必要ですが、int の式です/) { invariant(:i) { |s| s.n && s.on } }
    rejected(/不変条件 i の本体: bool の式が必要ですが、int の式です/) { invariant(:i) { |s| s.n + 1 } }
    rejected(/eq: 同じ型の式どうしを比べます（int と bool）/) { invariant(:i) { |s| s.n == s.on } }
    rejected(/列挙型 color に :blue はありません/) { invariant(:i) { |s| s.c == :blue } }
    rejected(/if: 2つの枝は同じ型にします/) { invariant(:i) { |s| (s.on ? 1 : true) == 1 } }
    rejected(/if の条件: bool の式が必要/) { invariant(:i) { |s| (s.n ? 1 : 2) == 1 } }
    rejected(/invariant の式に使えない構文です（StringNode）/) { invariant(:i) { |s| s.n == "x" } }
    rejected(/整数リテラルが符号付き64ビット整数に収まりません/) { invariant(:i) { |s| s.n < 9_223_372_036_854_775_808 } }
    rejected(/状態の参照 s.n には、引数もブロックも付けられません/) { invariant(:i) { |s| s.n(1) > 0 } }
  end

  def test_actions
    rejected(/操作 a の guard の本体: bool の式が必要/) { action(:a) { |s| guard { s.n } } }
    rejected(/操作 a の n の更新 の本体: int の式が必要ですが、bool の式です/) { action(:a) { |s| update(:n) { s.on } } }
    rejected(/n への代入が重複/) do
      action :a do |s|
        update(:n) { 1 }
        update(:n) { s.n }
      end
    end
    rejected(/操作 a のブロックは \|s, x, y\| を受け取ります/) { action(:a, x: 0..1, y: bool) { |s, x| guard { s.on } } }
    rejected(/操作 a の引数 x: 型が必要です/) { action(:a, x: [1, 2]) { |_s, _x| unchanged } }
    rejected(/引数 x は定義済み/) { action(:a, x: 0..1) { |_s, _x| x = choose(bool) } }
    rejected(/returns が重複/) do
      action :a do |s|
        returns { s.n }
        returns { s.n }
      end
    end
    rejected(/操作 a の出力 の本体: bool の式が必要ですが、int の式です/) { action(:a) { |s| returns(bool) { s.n } } }
    # AST版の Enum のラベルは、相手から型が決まる場所にだけ書ける。出力の式のラベルだけでは、型を決めない。
    rejected(/Enum のラベル :red は、相手から型が決まる場所/) do
      enum(:shade, :red, :dark)
      action(:a) { |_s| returns { :red } }
    end
    rejected(/遷移契約 e の本体: bool の式が必要/) { action(:a) { |_s| ensures(:e) { |after| after.n } } }
  end

  def test_accept_and_reject
    rejected(/on_accept の前に accept_if を書きます/) { action(:a) { |_s| on_accept { unchanged } } }
    rejected(/accept_if は1つだけ/) do
      action :a do |s|
        accept_if { s.on }
        accept_if { s.on }
      end
    end
    rejected(/returns は on_accept と on_reject の両方に書きます/) do
      action :a do |s|
        accept_if { s.on }
        on_accept { returns { 1 } }
      end
    end
    rejected(/n への代入が重複/) do
      action :a do |s|
        accept_if { s.on }
        update(:n) { 0 }
        on_accept { update(:n) { 1 } }
      end
    end
    rejected(/guard は on_accept と on_reject の外に書きます/) do
      action :a do |s|
        accept_if { s.on }
        on_accept { guard { s.on } }
      end
    end
    rejected(/出力の型が合いません/) do
      action :a do |s|
        accept_if { s.on }
        on_accept { returns { 1 } }
        on_reject { returns { false } }
      end
    end
  end

  # ラベルだけの出力は型が決まらないので（test_actions）、label はラベルと Enum の式の条件演算子を返す。
  def test_output_types_are_inferred_from_the_expression
    model = base do
      action(:count) { |s| returns { s.n + 1 } }
      action(:flag) { |s| returns { s.on } }
      action(:shade) { |s| returns { s.c } }
      action(:label) { |s| returns { s.on ? s.c : :green } }
      action(:ranged) { |s| returns(int(0..3)) { s.n } }
    end
    types = model.to_ir["actions"].map { |a| a["output"]["type"] }
    assert_equal [
      { "int" => { "min" => Fmspec::I64_MIN, "max" => Fmspec::I64_MAX } },
      { "bool" => {} }, { "enum" => "color" }, { "enum" => "color" }, { "int" => { "min" => 0, "max" => 3 } }
    ], types
  end

  # 操作のブロックが受け取る状態、引数、内部選択は値を持たず、式ブロックの外で式に使うと拒否する。
  def test_block_arguments_are_names_for_expression_blocks
    uses = {
      "s.n + 1" => proc { |s, _x| s.n + 1 },
      "x == 1" => proc { |_s, x| x == 1 },
      "!x" => proc { |_s, x| !x }
    }
    uses.each do |name, block|
      error = assert_raises(Fmspec::BuildError, name) do
        base { action(:a, x: int(0..1), &block) }
      end
      assert_match(/値を持ちません/, error.message, name)
      # 値に名前を付けて使い回す方法（expr と define）を案内する。
      assert_match(/`名前 = expr \{ 式 \}`.*`define`/, error.message, name)
    end
    rejected(/値を持ちません/) do
      action :a do |_s|
        c = choose(bool)
        c.to_s
      end
    end
  end

  # 内部選択の名前は、`名前 = choose(型)` の代入先の局所変数の名前になる。
  def test_choice_names_come_from_the_assignment
    model = base do
      action :a do |s|
        allowed = choose(bool)
        victim = choose(
          int(0..2)
        )
        guard { allowed && victim > 0 }
        unchanged
      end
    end
    assert_equal %w[allowed victim], model.to_ir["actions"][0]["choices"].map { |c| c["name"] }
  end

  # choose の名前は、VM の節点の番号で写しの構文木を引いて決める。番号の付け方が写しと違えば、名前を決めずに拒否する。
  def test_choice_names_need_the_same_node_numbering
    snapshot = Fmspec::InvariantAST::Snapshot.take(__FILE__, anchor: proc { 1 })
    assert snapshot.numbered?
    shifted = Fmspec::InvariantAST::Snapshot.new(snapshot.path, File.binread(__FILE__),
                                                 { parser: :prism, node_id: 1, code_location: [1, 0, 1, 1] })
    refute shifted.numbered?
    refute Fmspec::InvariantAST::Snapshot.new(snapshot.path, File.binread(__FILE__), nil).numbered?
    original = Fmspec::InvariantAST::Snapshot.instance_method(:numbered?)
    Fmspec::InvariantAST::Snapshot.define_method(:numbered?) { false }
    rejected(/構文木の節点の番号が一致しません/) { action(:a) { |_s| x = choose(bool) } }
  ensure
    Fmspec::InvariantAST::Snapshot.define_method(:numbered?, original) if original
  end

  def test_choice_errors
    rejected(/choose\(:x, 型\) は、x = choose\(型\) と書きます/) { action(:a) { |_s| x = choose(:x, bool) } }
    rejected(/choose の引数は、型か domain/) { action(:a) { |_s| x = choose(bool, bool) } }
    rejected(/choose の引数は、型か domain/) { action(:a) { |_s| x = choose } }
    rejected(/action のブロックの直下に、名前 = choose\(型\) の文として書きます/) do
      action(:a) { |_s| (x = choose(bool)) if true }
    end
    rejected(/action のブロックの直下に、名前 = choose\(型\) の文として書きます/) { action(:a) { |_s| choose(bool) } }
    rejected(/action のブロックの直下に、名前 = choose\(型\) の文として書きます/) do
      action(:a) { |_s| [1].each { x = choose(bool) } }
    end
    rejected(/同じ choose が2回以上実行されました/) do
      runs = 0
      action :a do |_s|
        x = choose(bool)
        redo if (runs += 1) < 2
      end
    end
  end
end
