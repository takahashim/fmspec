# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"
require "json_schemer"
require "set"
require_relative "models"
require_relative "../reference/fmspec_reference"
require_relative "../reference/test/model_generator"
require_relative "../reference/test/composite_generator"

# docs/ir.schema.json が、エンジンの受理するIRをすべて受け入れることを確かめる。
# スキーマは構造だけを定めるので、スキーマを満たしてもIR検証で拒否されるIRはある。逆は起きてはならない。
class SchemaTest < Minitest::Test
  # json_schemer は Pathname を既定の外部エンコーディングで読むので、UTF-8 として読んだものを渡す。参照はすべて文書内（#/...）。
  SCHEMA_JSON = JSON.parse(File.read(File.join(ROOT, "docs/ir.schema.json"), encoding: Encoding::UTF_8))
  SCHEMA = JSONSchemer.schema(SCHEMA_JSON)

  def errors(ir) = SCHEMA.validate(ir).map { |e| e["error"] }

  def assert_schema_valid(ir, label)
    assert_empty errors(ir), "#{label}\n#{JSON.generate(ir)}"
  end

  def loads?(ir) = !Fmspec::Native::Model.load(JSON.generate(ir)).is_a?(String)

  def test_the_schema_is_a_valid_schema
    assert_empty JSONSchemer.validate_schema(SCHEMA_JSON).to_a
  end

  def test_examples_follow_the_schema
    Dir[File.join(ROOT, "examples/models/*.json")].each do |path|
      ir = JSON.parse(File.read(path, encoding: Encoding::UTF_8))
      assert loads?(ir), path
      assert_schema_valid(ir, path)
    end
  end

  # DSL の語彙をひととおり使う仕様。
  # AST版の量化は整数の型を範囲にとれないので、0..1 の集合の定数 bits を範囲にする。
  def everything
    Fmspec.define(:everything) do
      user = enum(:user, :ann, :bob)
      constant :limit, 2
      constant :staff, set_of(user), Set[:ann]
      constant :bits, set_of(int(0..1)), Set[0, 1]
      state :n, int(0..3), initial_in: 0..1
      state :who, option(user), initial: nil
      state :seen, set_of(user), initial_in: [Set[], Set[:bob]]
      state :log, list_of(user, max: 2), initial: []
      state :tally, map_of(user, int(0..2)), initial: {}
      state :pos, record(x: int(0..1), y: int(0..1)), initial: { x: 0, y: 0 }
      ghost :calls, int(0..3), initial: 0
      initially_ast { |s| s.n < 1 || !s.seen.empty? }

      action :visit, u: user, d: tuple(0..1, bool) do |s, u, d|
        guard_ast { s.n < s.limit && s.log.size < 2 }
        update_ast(:n) { s.n + d[0] }
        update_ast(:who) { some(u) }
        update_ast(:seen) { s.seen.add(u) }
        update_ast(:log) { s.log.push(u) }
        update_ast(:tally) { s.tally.put(u, ite(s.tally.key?(u), s.tally[u], 0)) }
        update_ast(:calls) { ite(d[1], s.calls, s.calls) }
        returns_ast(int(0..3)) { s.n }
        ensures_ast(:grows) { |after, out| after.n >= out }
      end

      action :leave, u: domain_ast { |s| s.seen } do |s, u|
        victim = choose(:victim, domain_ast { s.seen })
        guard_ast { !s.staff.include?(u) && s.who.some? }
        update_ast(:seen) { s.seen.delete(victim) }
        update_ast(:who) { nil }
        update_ast(:log) { ite(s.log.empty?, s.log, s.log.shift) }
        update_ast(:tally) { s.tally.delete(u) }
        update_ast(:pos) { { x: s.pos[:y], y: s.pos[:x] } }
      end

      invariant_ast(:bounded) { |s| forall(:user) { |x| exists(s.bits) { |k| k + s.n >= 0 } || x == :ann } }
      invariant_ast(:arith) { |s| s.n / 2 + s.n % 2 <= 3 && s.seen.size <= 2 }
      terminal_ast { |s| s.n == 3 }
    end
  end

  def test_dsl_output_follows_the_schema
    assert_schema_valid(everything.to_ir, "everything")
    assert loads?(everything.to_ir)
    TestModels.singleton_methods.each do |name|
      method = TestModels.method(name)
      next unless method.parameters.none? { |kind, _| %i[req block].include?(kind) }

      ir = method.call.to_ir
      assert_schema_valid(ir, name) if loads?(ir)
    end
  end

  def test_ast_invariants_follow_the_schema_and_load
    ir = TestModels.tickets_ast.to_ir
    assert loads?(ir)
    assert_schema_valid(ir, "tickets_ast")
    assert_equal "capacity", ir["invariants"][0]["expr"]["le"][1]["const"]
  end

  def test_ast_constant_types_and_composition_follow_the_schema
    model = Fmspec.define(:ast_types) do
      color = enum(:color, :red, :green)
      constant :enabled, false
      constant :default, color, :red
      state :c, color, initial: :red
      invariant_ast(:constants) { |s| s.enabled || s.c != s.default }
      invariant_ast(:labelled) { |s| !s.enabled && s.c == :red }
    end
    composed = Fmspec.compose(:pair, left: model, right: model)

    [model, composed].each do |target|
      assert loads?(target.to_ir), target.name
      assert_schema_valid(target.to_ir, target.name)
    end
    assert_equal %w[left.enabled left.default right.enabled right.default], composed.to_ir["constants"].map { |c| c["name"] }
  end

  def test_symmetry_declarations_follow_the_schema
    model = Fmspec.define(:pair) do
      state :left, bool, initial: false
      state :right, bool, initial: false
      symmetric [:left], [:right]
    end

    assert loads?(model.to_ir)
    assert_schema_valid(model.to_ir, "symmetric pair")
  end

  def test_generated_models_follow_the_schema
    300.times do |n|
      [ModelGenerator, CompositeGenerator].each do |generator|
        ir = generator.new(7_000_000 + n).model
        assert loads?(ir), "#{generator} #{n}"
        assert_schema_valid(ir, "#{generator} #{n}")
      end
    end
  end

  # 生成したモデルを1か所だけ壊す。エンジンが受理したなら、スキーマも受理しなければならない。
  def test_the_schema_accepts_every_mutant_the_engine_accepts
    rejected_by_schema = 0
    300.times do |n|
      rng = Random.new(8_000_000 + n)
      generator = n.even? ? ModelGenerator : CompositeGenerator
      ir = mutate(generator.new(8_000_000 + n).model, rng)
      if loads?(ir)
        assert_schema_valid(ir, "mutant #{n}")
      elsif !errors(ir).empty?
        rejected_by_schema += 1
      end
    end
    # スキーマが何も拒否しないほど緩い、ということがないようにする。
    assert_operator rejected_by_schema, :>, 100
  end

  def nodes(value, path = [], &block)
    block.call(value, path)
    case value
    when Hash then value.each { |k, v| nodes(v, path + [k], &block) }
    when Array then value.each_with_index { |v, i| nodes(v, path + [i], &block) }
    end
  end

  def mutate(ir, rng)
    ir = JSON.parse(JSON.generate(ir))
    containers = []
    nodes(ir) { |v, path| containers << path if v.is_a?(Hash) || v.is_a?(Array) }
    path = containers[rng.rand(containers.length)]
    node = path.empty? ? ir : ir.dig(*path)
    replacement = ["x", 1.5, nil, [], {}, -1, true, { "int" => 0 }][rng.rand(8)]
    if node.is_a?(Hash)
      key = node.keys.sample(random: rng)
      case rng.rand(3)
      when 0 then node.delete(key)
      when 1 then node["zzz"] = replacement
      else node[key] = replacement if key
      end
    elsif node.empty? || rng.rand < 0.5
      node << replacement
    else
      node.delete_at(rng.rand(node.length))
    end
    ir
  end
end
