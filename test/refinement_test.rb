# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"

# 詳細化の検査（docs/plans/refinement_symmetry_constants.md の2）。
class RefinementTest < Minitest::Test
  # 抽象モデル。increment は atomic で、終えた回数を数える。
  ATOMIC = Fmspec.define(:atomic) do
    state :count, int(0..2), initial: 0
    state :finished, int(0..2), initial: 0

    action :incr do |s|
      guard { s.finished < 2 }
      update(:count) { s.count + 1 }
      update(:finished) { s.finished + 1 }
    end

    invariant(:counted) { |s| s.count == s.finished }
  end

  # 具体モデル。2つの作業者が、読んでから書く。`locked` なら、読んでから書くまでをロックで守る。
  # AST版の更新式は、更新する状態変数の名前をシンボルリテラルで書くので、作業者ごとに書き下す。
  def counter(locked:)
    Fmspec.define(:counter) do
      pc = enum(:pc, :load, :store, :done)
      constant :locked, locked
      state :count, int(0..2), initial: 0
      state :lock, bool, initial: false
      state :pc_a, pc, initial: :load
      state :seen_a, int(0..2), initial: 0
      state :pc_b, pc, initial: :load
      state :seen_b, int(0..2), initial: 0

      action :load_a do |s|
        guard { s.pc_a == :load }
        guard { !s.lock || !const(:locked) }
        update(:seen_a) { s.count }
        update(:pc_a) { :store }
        update(:lock) { const(:locked) }
      end

      action :store_a do |s|
        guard { s.pc_a == :store }
        update(:count) { s.seen_a + 1 }
        update(:pc_a) { :done }
        update(:lock) { false }
      end

      action :load_b do |s|
        guard { s.pc_b == :load }
        guard { !s.lock || !const(:locked) }
        update(:seen_b) { s.count }
        update(:pc_b) { :store }
        update(:lock) { const(:locked) }
      end

      action :store_b do |s|
        guard { s.pc_b == :store }
        update(:count) { s.seen_b + 1 }
        update(:pc_b) { :done }
        update(:lock) { false }
      end
    end
  end

  # 写像は、構文木から作る（map）。中核は、写像の式を具体モデルの状態を参照する式として、構文木と照らす。
  def refinement(concrete, abstract = ATOMIC, &block)
    return Fmspec.refinement(:r, concrete: concrete, abstract: abstract, &block) if block

    Fmspec.refinement(:r, concrete: concrete, abstract: abstract) do
      map(:count) { |s| s.count }
      map(:finished) { |s| (s.pc_a == :done ? 1 : 0) + (s.pc_b == :done ? 1 : 0) }
    end
  end

  def test_a_model_refines_itself
    r = Fmspec.refinement(:identity, concrete: ATOMIC, abstract: ATOMIC) do
      map(:count) { |s| s.count }
      map(:finished) { |s| s.finished }
    end
    result = r.check
    assert_predicate result, :refines?, result.to_s
    assert_equal 3, result.visited_states
    assert_match(/\ARefines: identity \(atomic → atomic\)/, result.to_s)
  end

  def test_the_locked_counter_refines_the_atomic_increment
    result = refinement(counter(locked: true)).check
    assert_predicate result, :refines?, result.to_s
  end

  def test_the_lost_update_does_not_refine_the_atomic_increment
    result = refinement(counter(locked: false)).check
    assert_predicate result, :not_refines?, result.to_s
    assert_equal "step", result.property["violation"]
    assert_equal "store_b", result.property["action"]
    trace = result.trace
    assert_equal %i[load_a load_b store_a store_b], trace.steps.map(&:action)
    # 最後の遷移は、抽象モデルの (1, 1) から (1, 2) への移動になり、increment ではない。
    assert_equal [{ "count" => 0, "finished" => 0 }, { "count" => 0, "finished" => 0 },
                  { "count" => 0, "finished" => 0 }, { "count" => 1, "finished" => 1 },
                  { "count" => 1, "finished" => 2 }], result.abstract_states
    assert_match(/NotRefines: r \(counter → atomic\)/, result.to_s)
    assert_match(/\(abstract /, result.to_s)
  end

  def test_steps_that_do_not_change_the_mapped_state_are_stutter_steps
    # 読むだけの操作は、抽象モデルの状態を変えない。
    result = refinement(counter(locked: true)).check(actions: %i[load_a])
    assert_predicate result, :refines?, result.to_s
  end

  def test_an_initial_state_that_maps_outside_the_abstract_initial_states
    concrete = Fmspec.define(:one) do
      state :count, int(0..2), initial: 1
      state :finished, int(0..2), initial: 0
    end
    r = Fmspec.refinement(:init, concrete: concrete, abstract: ATOMIC) do
      map(:count) { |s| s.count }
      map(:finished) { |s| s.finished }
    end
    result = r.check
    assert_predicate result, :not_refines?, result.to_s
    assert_equal "initial", result.property["violation"]
    assert_equal 0, result.trace.length
  end

  def test_a_mapping_out_of_the_abstract_type_is_an_error
    concrete = Fmspec.define(:big) do
      state :n, int(0..5), initial: 0
      action :up do |s|
        guard { s.n < 5 }
        update(:n) { s.n + 1 }
      end
    end
    abstract = Fmspec.define(:small) do
      state :m, int(0..2), initial: 0
      action :up do |s|
        guard { s.m < 2 }
        update(:m) { s.m + 1 }
      end
    end
    r = Fmspec.refinement(:range, concrete: concrete, abstract: abstract) { map(:m) { |s| s.n } }
    result = r.check
    assert_predicate result, :error?, result.to_s
    assert_equal "mapping", result.property["violation"]
    assert_equal "m", result.property["state"]
    assert_equal 3, result.trace.length
    assert_nil result.abstract_states.last
  end

  def test_an_error_in_the_concrete_model_is_an_error
    concrete = Fmspec.define(:divides) do
      state :n, int(0..2), initial: 0
      action :up do |s|
        update(:n) { 2 / s.n }
      end
    end
    abstract = Fmspec.define(:any) { state :n, int(0..2), initial: 0 }
    result = Fmspec.refinement(:div, concrete: concrete, abstract: abstract) { map(:n) { |s| s.n } }.check
    assert_predicate result, :error?, result.to_s
    assert_equal "update", result.property["site"]
  end

  def test_the_search_limit_is_inconclusive
    result = refinement(counter(locked: true)).check(max_states: 2)
    assert_predicate result, :inconclusive?, result.to_s
    assert_equal :max_states, result.reason
  end

  def test_the_depth_limit_is_inconclusive
    result = refinement(counter(locked: true)).check(max_depth: 1)
    assert_predicate result, :inconclusive?, result.to_s
    assert_equal :max_depth, result.reason
    assert_predicate refinement(counter(locked: false)).check(max_depth: 4), :not_refines?
    assert_predicate refinement(counter(locked: false)).check(max_depth: 3), :inconclusive?
  end

  def test_an_abstract_model_that_fails_at_the_mapped_state_is_inconclusive
    concrete = Fmspec.define(:c) do
      state :n, int(0..1), initial: 0
      action :up do |s|
        guard { s.n == 0 }
        update(:n) { 1 }
      end
    end
    # 写した状態 0 で、抽象モデルの唯一の操作の評価が失敗する。移れないとは言えない。
    abstract = Fmspec.define(:a) do
      state :n, int(0..1), initial: 0
      action :broken do |s|
        update(:n) { 1 / s.n }
      end
    end
    result = Fmspec.refinement(:fails, concrete: concrete, abstract: abstract) { map(:n) { |s| s.n } }.check
    assert_predicate result, :inconclusive?, result.to_s
    assert_equal :abstract_failed, result.reason
  end

  def test_enumerations_are_shared_by_name
    concrete = Fmspec.define(:c) do
      color = enum(:color, :red, :green)
      state :x, color, initial: :red
      action :flip do |s|
        update(:x) { s.x == :red ? :green : :red }
      end
    end
    abstract = Fmspec.define(:a) do
      color = enum(:color, :red, :green)
      state :y, color, initial: :red
      action :flip do |s|
        update(:y) { s.y == :red ? :green : :red }
      end
    end
    result = Fmspec.refinement(:colors, concrete: concrete, abstract: abstract) { map(:y) { |s| s.x } }.check
    assert_predicate result, :refines?, result.to_s

    other = Fmspec.define(:o) { state :y, enum(:color, :red, :blue), initial: :red }
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.refinement(:clash, concrete: concrete, abstract: other) { map(:y) { |s| s.x } }
    end
    assert_match(/labels of enum color/, error.message)
  end

  def test_the_mapping_must_cover_every_abstract_state_variable
    assert_match(/no mapping for state variables of the abstract model: finished/, assert_raises(Fmspec::BuildError) do
      refinement(counter(locked: true)) { map(:count) { |s| s.count } }
    end.message)
    assert_match(/has no state variable nope/, assert_raises(Fmspec::BuildError) do
      refinement(counter(locked: true)) { map(:nope) { |s| s.count } }
    end.message)
    assert_match(/concrete model counter has no state variable missing/, assert_raises(Fmspec::BuildError) do
      refinement(counter(locked: true)) do
        map(:count) { |s| s.missing }
      end
    end.message)
    assert_match(/the mapping of state variable count is already defined/, assert_raises(Fmspec::BuildError) do
      refinement(counter(locked: true)) do
        map(:count) { |s| s.count }
        map(:count) { |s| s.count }
      end
    end.message)
    assert_match(/body of mapping count: an expression of int is required, but this is an expression of bool/, assert_raises(Fmspec::BuildError) do
      refinement(counter(locked: true)) do
        map(:count) { |s| s.lock }
        map(:finished) { |s| s.count }
      end
    end.message)
  end

  # 写像の式は、具体モデルの状態を参照する式になる。状態変数の添字は具体モデルのIRで決まる。
  # 期待するIRは、書き換える前のトレーシング版の map が作ったIRと同じである。
  def test_map_ast_is_verified_and_lowers_to_the_mapping
    r = refinement(counter(locked: true))
    assert_equal({ "count" => "verified", "finished" => "verified" }, r.ast_checks)
    done = ->(var) { { "ite" => [{ "eq" => [{ "var" => var }, { "enum" => { "type" => "pc", "variant" => "done" } }] }, { "int" => 1 }, { "int" => 0 }] } }
    assert_equal [{ "state" => "count", "expr" => { "var" => 0 } }, { "state" => "finished", "expr" => { "add" => [done.(2), done.(4)] } }],
                 r.to_ir["mapping"]
    assert_predicate r.check, :refines?
    refute_predicate refinement(counter(locked: false)).check, :refines?
  end

  def test_a_wrong_map_ast_is_detected
    # 具体モデルも AST版で書いているので、変換器を差し替える前に組み立てる。
    concrete = counter(locked: true)
    compiler = Fmspec::InvariantAST::Compiler
    original = compiler.instance_method(:convert_value)
    # 具体モデルの状態変数の添字を取り違えると、検出する。
    compiler.define_method(:convert_value) do |block, kind = :bool|
      value = original.bind(self).call(block, kind)
      value.node == { "var" => 0 } ? Fmspec::Expr.new({ "var" => 1 }, value.kind) : value
    end
    error = assert_raises(Fmspec::InternalError) { refinement(concrete) }
    assert_match(/mapping count: the IR built from the syntax tree does not correspond to the syntax tree/, error.message)
  ensure
    compiler.define_method(:convert_value, original) if original
  end

  def test_map_ast_errors_are_reported
    concrete = counter(locked: true)
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.refinement(:r, concrete: concrete, abstract: ATOMIC) { map(:count) { |s| s.missing } }
    end
    assert_match(/concrete model counter has no state variable missing/, error.message)
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.refinement(:r, concrete: concrete, abstract: ATOMIC) { map(:count) { |s| s.lock } }
    end
    assert_match(/mapping count/, error.message)
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.refinement(:r, concrete: concrete, abstract: ATOMIC) { map(:nope) { |s| s.count } }
    end
    assert_match(/abstract model atomic has no state variable nope/, error.message)
    name = :count
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.refinement(:r, concrete: concrete, abstract: ATOMIC) { map(name) { |s| s.count } }
    end
    assert_match(/map takes a single symbol literal, the name of the state variable of the abstract model/, error.message)
  end

  def test_the_document_has_both_models_and_the_mapping
    ir = refinement(counter(locked: true)).to_ir
    assert_equal %w[abstract concrete ir_version mapping name], ir.keys.sort
    assert_equal %w[count finished], ir["mapping"].map { |m| m["state"] }
    assert_equal "counter", ir["concrete"]["name"]
  end

  def test_an_unknown_action_is_a_usage_error
    assert_raises(ArgumentError) { refinement(counter(locked: true)).check(actions: %i[nope]) }
  end
end
