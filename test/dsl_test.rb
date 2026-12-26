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
    rejected(/invalid integer range/) { state :x, int(3..0), initial: 0 }
    rejected(/must fit in a signed 64-bit integer/) { state :x, int(0..(2**63)), initial: 0 }
    # 終わりを含まない範囲も、1を引く前の終わりが64ビット整数に収まることを確かめる。
    rejected(/must fit in a signed 64-bit integer: 0\.\.\.9223372036854775808/) { state :x, int(0...(2**63)), initial: 0 }
    rejected(/invalid integer range: 0\.\.\.0/) { state :x, int(0...0), initial: 0 }
    rejected(/invalid integer range: -9223372036854775808\.\.\.-9223372036854775808/) do
      state :x, int(Fmspec::I64_MIN...Fmspec::I64_MIN), initial: 0
    end
    rejected(/initial value 4 of state variable x is out of range for int\(0\.\.3\)/) { state :x, int(0..3), initial: 4 }
    rejected(/an integer is required as a value of int\(0\.\.3\): true/) { state :x, int(0..3), initial: true }
    rejected(/true or false is required as a bool value: 0/) { state :x, bool, initial: 0 }
    rejected(/enum color has no label :blue \(:red, :green\)/) { state :x, enum(:color, :red, :green), initial: :blue }
    rejected(/state variable x: a type is required \(int\(0\.\.3\), bool, enum, tuple, record, option, set_of, map_of, list_of, or an integer range\): :int/) { state :x, :int, initial: 0 }
    rejected(/enum color is already declared with different labels/) { enum(:color, :red) }
    rejected(/enum empty needs at least one label/) { enum(:empty) }
    model = base { state :x, 1...4, initial: 3 }
    assert_equal({ "int" => { "min" => 1, "max" => 3 } }, model.to_ir["states"][3]["type"])
  end

  def test_duplicate_and_undefined_names
    rejected(/state variable n is already defined/) { state :n, bool, initial: true }
    rejected(/constant n is already defined/) { constant :n, 1 }
    rejected(/action a is already defined as action/) do
      action(:a) { |_s| }
      action(:a) { |_s| }
    end
    rejected(/invariant i is already defined as invariant/) do
      invariant(:i) { |_s| true }
      invariant(:i) { |_s| true }
    end
    rejected(/transition contract e is already defined as transition contract/) do
      action :a do |_s|
        ensures(:e) { |_after| true }
        ensures(:e) { |_after| true }
      end
    end
    rejected(/undefined state variable: missing/) { invariant(:i) { |s| s.missing > 0 } }
    # 定数は const(:名前) で参照する。s.名前 と t.名前 は状態変数だけを指す。
    rejected(/constant limit is referenced as const\(:limit\) \(s\.name and t\.name refer to state variables only\)/) { invariant(:i) { |s| s.n <= s.limit } }
    rejected(/constant limit is referenced as const\(:limit\) \(s\.name and t\.name refer to state variables only\)/) do
      action :a do |s|
        update(:n) { s.n }
        ensures(:e) { |t| t.n <= t.limit }
      end
    end
    rejected(/undefined constant: missing/) { invariant(:i) { |s| s.n <= const(:missing) } }
    rejected(/undefined state variable: missing/) { action(:a) { |_s| update(:missing) { 1 } } }
    rejected(/only one terminal is allowed/) do
      terminal { |_s| true }
      terminal { |_s| true }
    end
  end

  def test_expression_types
    rejected(/\+: an expression of int is required, but this is an expression of bool/) { invariant(:i) { |s| (s.on + 1) > 0 } }
    rejected(/&&: an expression of bool is required, but this is an expression of int/) { invariant(:i) { |s| s.n && s.on } }
    rejected(/body of invariant i: an expression of bool is required, but this is an expression of int/) { invariant(:i) { |s| s.n + 1 } }
    rejected(/eq: compares expressions of the same type \(int and bool\)/) { invariant(:i) { |s| s.n == s.on } }
    rejected(/enum color has no label :blue \(:red, :green\)/) { invariant(:i) { |s| s.c == :blue } }
    rejected(/if: both branches must have the same type \(int and bool\)/) { invariant(:i) { |s| (s.on ? 1 : true) == 1 } }
    rejected(/condition of if: an expression of bool is required, but this is an expression of int/) { invariant(:i) { |s| (s.n ? 1 : 2) == 1 } }
    rejected(/syntax that cannot be used in an invariant expression \(StringNode\)/) { invariant(:i) { |s| s.n == "x" } }
    rejected(/integer literal does not fit in a signed 64\-bit integer: 9223372036854775808/) { invariant(:i) { |s| s.n < 9_223_372_036_854_775_808 } }
    rejected(/the state reference s\.n takes neither arguments nor a block/) { invariant(:i) { |s| s.n(1) > 0 } }
  end

  def test_actions
    rejected(/body of guard of action a: an expression of bool is required/) { action(:a) { |s| guard { s.n } } }
    rejected(/body of update of n in action a: an expression of int is required, but this is an expression of bool/) { action(:a) { |s| update(:n) { s.on } } }
    rejected(/action a: n is assigned more than once/) do
      action :a do |s|
        update(:n) { 1 }
        update(:n) { s.n }
      end
    end
    rejected(/the block of action a takes \|s, x, y\|/) { action(:a, x: 0..1, y: bool) { |s, x| guard { s.on } } }
    rejected(/parameter x of action a: a type is required \(int\(0\.\.3\), bool, enum, tuple, record, option, set_of, map_of, list_of, or an integer range\): \[1, 2\]/) { action(:a, x: [1, 2]) { |_s, _x| } }
    rejected(/action a: parameter x is already defined/) { action(:a, x: 0..1) { |_s, _x| x = one_of(bool) } }
    rejected(/action a: returns is given more than once/) do
      action :a do |s|
        returns { s.n }
        returns { s.n }
      end
    end
    rejected(/body of output of action a: an expression of bool is required, but this is an expression of int/) { action(:a) { |s| returns(bool) { s.n } } }
    # AST版の Enum のラベルは、相手から型が決まる場所にだけ書ける。出力の式のラベルだけでは、型を決めない。
    rejected(/Enum label :red can be written only where the type is decided by the other side \(operands of == and !=, a Map index, an argument of include\?, a branch of an if whose other branch is an expression\)/) do
      enum(:shade, :red, :dark)
      action(:a) { |_s| returns { :red } }
    end
    rejected(/body of transition contract e: an expression of bool is required, but this is an expression of int/) { action(:a) { |_s| ensures(:e) { |after| after.n } } }
  end

  def test_choose_is_renamed
    rejected(/action a: choose was renamed to one_of/) { action(:a) { |_s| choose(bool) } }
  end

  def test_unchanged_is_removed
    rejected(/action a: unchanged was removed/) { action(:a) { |_s| unchanged } }
    rejected(/action a: unchanged was removed/) { action(:a) { |_s| unchanged(:n) } }
  end

  def test_accept_and_reject
    rejected(/write accept_if before on_accept/) { action(:a) { |_s| on_accept {} } }
    rejected(/only one accept_if is allowed/) do
      action :a do |s|
        accept_if { s.on }
        accept_if { s.on }
      end
    end
    rejected(/action a: write returns in both on_accept and on_reject/) do
      action :a do |s|
        accept_if { s.on }
        on_accept { returns { 1 } }
      end
    end
    rejected(/action a: n is assigned more than once/) do
      action :a do |s|
        accept_if { s.on }
        update(:n) { 0 }
        on_accept { update(:n) { 1 } }
      end
    end
    rejected(/action a: write guard outside on_accept and on_reject/) do
      action :a do |s|
        accept_if { s.on }
        on_accept { guard { s.on } }
      end
    end
    rejected(/action a: the output types of on_accept and on_reject differ/) do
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
      assert_match(/has no value/, error.message, name)
      # 値に名前を付けて使い回す方法（expr と define）を案内する。
      assert_match(/`name = expr \{ \.\.\. \}`.*`define`/, error.message, name)
    end
    rejected(/has no value/) do
      action :a do |_s|
        c = one_of(bool)
        c.to_s
      end
    end
  end

  # 内部選択の名前は、`名前 = one_of(型)` の代入先の局所変数の名前になる。
  def test_choice_names_come_from_the_assignment
    model = base do
      action :a do |s|
        allowed = one_of(bool)
        victim = one_of(
          int(0..2)
        )
        guard { allowed && victim > 0 }
      end
    end
    assert_equal %w[allowed victim], model.to_ir["actions"][0]["choices"].map { |c| c["name"] }
  end

  # one_of の名前は、VM の節点の番号で写しの構文木を引いて決める。番号の付け方が写しと違えば、名前を決めずに拒否する。
  def test_choice_names_need_the_same_node_numbering
    snapshot = Fmspec::InvariantAST::Snapshot.take(__FILE__, anchor: proc { 1 })
    assert snapshot.numbered?
    shifted = Fmspec::InvariantAST::Snapshot.new(snapshot.path, File.binread(__FILE__),
                                                 { parser: :prism, node_id: 1, code_location: [1, 0, 1, 1] })
    refute shifted.numbered?
    refute Fmspec::InvariantAST::Snapshot.new(snapshot.path, File.binread(__FILE__), nil).numbered?
    original = Fmspec::InvariantAST::Snapshot.instance_method(:numbered?)
    Fmspec::InvariantAST::Snapshot.define_method(:numbered?) { false }
    rejected(/node numbers of the syntax tree differ/) { action(:a) { |_s| x = one_of(bool) } }
  ensure
    Fmspec::InvariantAST::Snapshot.define_method(:numbered?, original) if original
  end

  def test_choice_errors
    rejected(/write x = one_of\(type\) instead of one_of\(:x, type\)/) { action(:a) { |_s| x = one_of(:x, bool) } }
    rejected(/one_of takes a type or domain/) { action(:a) { |_s| x = one_of(bool, bool) } }
    rejected(/one_of takes a type or domain/) { action(:a) { |_s| x = one_of } }
    rejected(/write one_of directly in the block of action, as a statement name = one_of\(type\)/) do
      action(:a) { |_s| (x = one_of(bool)) if true }
    end
    rejected(/write one_of directly in the block of action, as a statement name = one_of\(type\)/) { action(:a) { |_s| one_of(bool) } }
    rejected(/write one_of directly in the block of action, as a statement name = one_of\(type\)/) do
      action(:a) { |_s| [1].each { x = one_of(bool) } }
    end
    rejected(/the same one_of ran more than once\. Write one_of as a statement directly in the block of action, run exactly once/) do
      runs = 0
      action :a do |_s|
        x = one_of(bool)
        redo if (runs += 1) < 2
      end
    end
  end
end
