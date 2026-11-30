# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"

# invariant_ast の構文木とIRの対応を、中核の検証済みの検査（crates/fmspec-core/src/ir/ast_check.rs）で
# 確かめる経路（docs/plans/ast_unification.md の段階2）。
class InvariantAstCheckTest < Minitest::Test
  Compiler = Fmspec::InvariantAST::Compiler

  def model(&block)
    Fmspec.define(:checked) do
      color = enum(:color, :red, :green)
      state :n, int(0..3), initial: 0
      state :on, bool, initial: false
      state :c, color, initial: :red
      constant :limit, 3
      instance_eval(&block)
    end
  end

  # 射影の形を固定する契約テスト。射影は信頼基盤に含まれ、中核の受理文法（ast.rs の冒頭）と一致させる。
  # Prism の表現が変わって射影が変われば、ここで失敗する。
  def test_the_projection_of_a_block_is_fixed
    block = nil
    Fmspec.define(:projection) do
      state :n, int(0..3), initial: 0
      state :on, bool, initial: false
      invariant_ast(:p) { |s| ((s.n + -1 <= 2) && !s.on || true) && false }
      block = @ast_records.first.last
    end
    state = ->(name) { call({ "local" => "s" }, name, []) }
    sum = call(state.("n"), "+", [{ "integer" => -1 }])
    le = call(sum, "<=", [{ "integer" => 2 }])
    left = { "and" => [{ "parentheses" => [le] }, call(state.("on"), "!", [])] }
    body = { "and" => [{ "parentheses" => [{ "or" => [left, { "true" => {} }] }] }, { "false" => {} }] }
    assert_equal({ "block" => { "parameters" => ["s"], "body" => [body] } }, block)
  end

  def call(receiver, name, arguments)
    { "call" => { "receiver" => receiver, "name" => name, "arguments" => arguments, "block" => nil,
                  "safe_navigation" => false } }
  end

  def test_declarations_in_the_relation_are_verified_and_the_others_are_reported
    checked = model do
      invariant_ast(:arithmetic) { |s| (s.n + 1) * 2 - s.limit / 2 % 3 >= -1 }
      invariant_ast(:logic) { |s| !(s.n < 3) && s.on || s.n != s.limit && (s.on == false) }
      invariant_ast(:label) { |s| s.c == :red }
      invariant_ast(:conditional) { |s| ite(s.on, s.n, 0) == 0 }
      invariant(:traced) { |s| s.n <= 3 }
    end
    assert_equal({ "arithmetic" => "verified", "logic" => "verified", "label" => "unsupported",
                   "conditional" => "unsupported" }, checked.ast_checks)
    assert_equal checked.ast_checks, checked.with(limit: 2).ast_checks
  end

  # 変換器が誤ったIRを出せば、構築時に InternalError になる。誤りは、変換の結果のIRを書き換えて作る。
  def test_a_converter_error_is_detected_at_build_time
    tampers = {
      "演算子" => ->(node) { node.key?("le") ? { "lt" => node["le"] } : node },
      "状態変数" => ->(node) { node == { "var" => 0 } ? { "var" => 1 } : node },
      "整数" => ->(node) { node == { "int" => 1 } ? { "int" => 2 } : node },
      "定数" => ->(node) { node == { "const" => "limit" } ? { "int" => 3 } : node },
      "オペランドの順" => ->(node) { node.key?("add") ? { "add" => node["add"].reverse } : node },
      "&& と ||" => ->(node) { node.key?("all") ? { "any" => node["all"] } : node }
    }
    tampers.each do |what, tamper|
      error = assert_raises(Fmspec::InternalError, what) do
        with_converter(tamper) { model { invariant_ast(:i) { |s| s.n + 1 <= s.limit && !s.on } } }
      end
      assert_match(/不変条件 i: 構文木から作ったIRが、構文木と対応しません/, error.message)
    end
  end

  # 変換器の出したIRの各節点に `tamper` を当てる。
  def with_converter(tamper)
    original = Compiler.instance_method(:convert)
    rewrite = lambda do |node|
      case node
      when Hash then tamper.(node.transform_values { |value| rewrite.(value) })
      when Array then node.map { |item| rewrite.(item) }
      else node
      end
    end
    Compiler.define_method(:convert) { |block| rewrite.(original.bind(self).call(block)) }
    yield
  ensure
    Compiler.define_method(:convert, original)
  end

  def test_models_without_invariant_ast_have_no_checks
    assert_equal({}, model { invariant(:i) { |s| s.n <= 3 } }.ast_checks)
  end
end
