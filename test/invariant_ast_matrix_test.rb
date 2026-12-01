# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"
require "prism"
require "tmpdir"

# invariant_ast の変換を、トレーシング版と比べる試験（docs/plans/ast_unification.md の段階1）。
#
# - 網羅：構文表の行（演算子×オペランドの型と形）を生成し、同じ意味のトレーシング版とIRを比べる。
#   演算子は変換器の表（Compiler::ARITHMETIC など）から取るので、表に行を足すと試験の行も増える。
#   表の名前のうち、行を持たないものがあれば失敗する。
# - 有界生成：深さを制限した受理ASTを乱数で生成し、AST版とトレーシング版の2通りに書き出して、IRを比べる。
#
# どちらも、束縛変数の名前と定数の参照を除いて比べる（canonical_expr）。
# 宣言はソースの写しから読むので、生成したソースをファイルに書いてから読み込む。
class InvariantAstMatrixTest < Minitest::Test
  Compiler = Fmspec::InvariantAST::Compiler

  MODEL = <<~RUBY
    Fmspec.define(:matrix) do
      color = enum(:color, :red, :green)
      state :n, int(0..3), initial: 0
      state :k, int(0..3), initial: 1
      state :on, bool, initial: false
      state :up, bool, initial: true
      state :c, color, initial: :red
      state :d, color, initial: :green
      state :t, tuple(int(0..2), color), initial: [1, :red]
      state :u, tuple(int(0..2), color), initial: [0, :green]
      state :o, option(color), initial: nil
      state :p, option(color), initial: :red
      state :r, record(x: int(0..2), tag: color), initial: { x: 0, tag: :red }
      state :q, record(x: int(0..2), tag: color), initial: { x: 1, tag: :green }
      state :set, set_of(color), initial: Set[:red]
      state :set2, set_of(color), initial: Set[]
      state :m, map_of(color, int(0..2)), initial: { red: 0, green: 1 }
      state :m2, map_of(color, int(0..2)), initial: { red: 1, green: 1 }
      state :l, list_of(int(0..2), max: 2), initial: [1]
      state :l2, list_of(int(0..2), max: 2), initial: []
      constant :limit, 3
      constant :enabled, true
      constant :default, :green
      constant :origin, tuple(int(0..2), color), [0, :red]
      process :worker, count: 2 do |_id|
        local :holding, bool, initial: false
        step(:take) { |_s| update holding: true }
        step(:drop) { |_s| update holding: false }
      end
    %<declarations>s
    end
  RUBY

  # 型ごとの、オペランドの書き方。[AST版, トレーシング版]。
  # トレーシング版のリテラルは Expr.lift で式にする（Rubyの値のままだと、Rubyが先に計算してしまう）。
  INT = {
    state: ["s.n", "s.n"],
    state2: ["s.k", "s.k"],
    constant: ["s.limit", "s.limit"],
    literal: ["2", "Fmspec::Expr.lift(2)"],
    compound: ["(s.n + s.k)", "(s.n + s.k)"]
  }.freeze

  # == と != のオペランド。型ごとに、左に置く状態変数と、右に置く式の形。
  EQUALITY_OPERANDS = {
    int: ["s.n", { state: "s.k", constant: "s.limit", literal: "1" }],
    bool: ["s.on", { state: "s.up", constant: "s.enabled", literal: "true" }],
    enum: ["s.c", { state: "s.d", constant: "s.default", literal: ":red" }],
    tuple: ["s.t", { state: "s.u", constant: "s.origin", literal: "[1, :red]", expressions: "[s.r[:x], s.c]" }],
    option: ["s.o", { state: "s.p", expression: "some(s.c)", empty: "nil" }],
    record: ["s.r", { state: "s.q", literal: "{ tag: :green, x: 1 }", expressions: "{ x: s.n - 1, tag: s.c }" }],
    set: ["s.set", { state: "s.set2", empty: "Set[]", literal: "Set[:red, :green]", expressions: "Set[s.c, s.d]" }],
    map: ["s.m", { state: "s.m2" }],
    list: ["s.l", { state: "s.l2" }]
  }.freeze

  # 表の名前ごとに、手で書いた行。[AST版, トレーシング版]。
  HAND_WRITTEN = {
    "!" => [["!s.on", "s.on.not_"], ["!(s.n < 2)", "(s.n < 2).not_"]],
    "&&" => [["s.on && s.up", "s.on & s.up"], ["s.on && true", "s.on & Fmspec::Expr.lift(true)"],
             ["s.enabled && (s.n > 0)", "s.enabled & (s.n > 0)"]],
    "||" => [["s.on || s.up", "s.on | s.up"], ["false || s.on", "Fmspec::Expr.lift(false) | s.on"]],
    ite: [["ite(s.on, s.n, 2) == 0", "ite(s.on, s.n, 2).eq(0)"],
          ["ite(s.on, s.c, s.d) == :red", "ite(s.on, s.c, s.d).eq(:red)"],
          ["ite(s.on, s.up, false)", "ite(s.on, s.up, false)"],
          ["ite(s.on, :green, s.c) == s.d", "ite(s.on, :green, s.c).eq(s.d)"],
          ["s.d == ite(s.on, :red, :green)", "s.d.eq(ite(s.on, :red, :green))"]],
    all: [["all(s.on, s.up, s.n > 0)", "all(s.on, s.up, s.n > 0)"],
          ["all(s.n > 0, any(s.on, s.up, s.c == :red), s.enabled, !s.up)", "all(s.n > 0, any(s.on, s.up, s.c.eq(:red)), s.enabled, s.up.not_)"]],
    any: [["any(s.on, s.up, s.n == s.k)", "any(s.on, s.up, s.n.eq(s.k))"]],
    implies: [["implies(s.on, s.up)", "s.on.implies(s.up)"], ["implies(s.n > 0, s.enabled)", "(s.n > 0).implies(s.enabled)"]],
    some: [["s.o == some(s.c)", "s.o.eq(some(s.c))"]],
    forall: [["forall(:color) { |x| s.m[x] <= 2 }", "forall(enums[:color]) { |x| s.m[x] <= 2 }"],
             ["forall(s.set) { |x| s.c == x }", "forall(s.set) { |x| s.c.eq(x) }"],
             ["forall(s.m) { |x| s.m[x] > 0 }", "forall(s.m) { |x| s.m[x] > 0 }"],
             ["forall(s.l) { |x| x < s.n }", "forall(s.l) { |x| x < s.n }"]],
    exists: [["exists(:color) { |x| s.c == x }", "exists(enums[:color]) { |x| s.c.eq(x) }"],
             ["exists(s.set) { |x| exists(s.m) { |y| x == y } }", "exists(s.set) { |x| exists(s.m) { |y| x.eq(y) } }"],
             ["exists(s.l) { |x| x == 0 }", "exists(s.l) { |x| x.eq(0) }"]],
    "[]" => [["s.m[:red] == 0", "s.m[:red].eq(0)"], ["s.m[s.c] < s.m[s.d]", "s.m[s.c] < s.m[s.d]"],
             ["s.l[0] == s.l[s.n]", "s.l[0].eq(s.l[s.n])"], ["s.r[:x] < 2 && s.r[:tag] == :red", "(s.r[:x] < 2) & s.r[:tag].eq(:red)"],
             ["s.t[0] == 1 && s.t[1] == s.c", "s.t[0].eq(1) & s.t[1].eq(s.c)"]],
    include?: [["s.set.include?(:red)", "s.set.include?(:red)"], ["s.set.include?(s.c)", "s.set.include?(s.c)"],
               ["s.l.include?(s.n)", "s.l.include?(s.n)"], ["s.l.include?(1)", "s.l.include?(1)"]],
    some?: [["s.o.some?", "s.o.some?"]],
    none?: [["s.o.none?", "s.o.none?"]],
    empty?: [["s.set.empty?", "s.set.empty?"], ["s.m.empty?", "s.m.empty?"], ["s.l.empty?", "s.l.empty?"]],
    all?: [["s.worker.all? { |w| w.holding }", "all(s.worker[0].holding, s.worker[1].holding)"],
           ["s.worker.all? { |w, i| implies(w.pc == :take, s.n != i) }",
            "all(*[0, 1].map { |i| s.worker[i].pc.eq(:take).implies(s.n.ne(i)) })"]],
    any?: [["s.worker.any? { |w| w.done }", "any(s.worker[0].done, s.worker[1].done)"]],
    count: [["s.worker.count { |w| !w.holding } == s.n",
             "(ite(s.worker[0].holding.not_, 1, 0) + ite(s.worker[1].holding.not_, 1, 0)).eq(s.n)"]],
    literals: [["true", "Fmspec::Expr.lift(true)"], ["s.c == s.default && s.t != s.origin", "s.c.eq(s.default) & s.t.ne(s.origin)"]],
    process: [["s.worker[0].pc == :take || s.worker[1].holding", "s.worker[0].pc.eq(:take) | s.worker[1].holding"]],
    min: [["min(s.n, s.k) == 1", "min(s.n, s.k).eq(1)"], ["min(s.n + 1, 2) < s.limit", "min(s.n + 1, 2) < s.limit"]],
    max: [["max(s.n, 2) >= s.k", "max(s.n, 2) >= s.k"]],
    size: [["s.set.size + s.m.size + s.l.size == 2", "(s.set.size + s.m.size + s.l.size).eq(2)"]],
    first: [["s.l.first == 1", "s.l.first.eq(1)"]],
    last: [["s.l.last == s.n", "s.l.last.eq(s.n)"]],
    pop: [["s.l.pop == s.l2", "s.l.pop.eq(s.l2)"]],
    shift: [["s.l.shift == s.l2", "s.l.shift.eq(s.l2)"]],
    unwrap: [["s.p.unwrap == :red", "s.p.unwrap.eq(:red)"]],
    keys: [["s.m.keys == s.set", "s.m.keys.eq(s.set)"]],
    add: [["s.set.add(:green) == s.set2", "s.set.add(:green).eq(s.set2)"], ["s.set.add(s.c).include?(s.d)", "s.set.add(s.c).include?(s.d)"]],
    push: [["s.l.push(s.n) == s.l2", "s.l.push(s.n).eq(s.l2)"]],
    delete: [["s.set.delete(:red).empty?", "s.set.delete(:red).empty?"], ["s.m.delete(s.c) == s.m2", "s.m.delete(s.c).eq(s.m2)"]],
    key?: [["s.m.key?(:red)", "s.m.key?(:red)"]],
    put: [["s.m.put(:red, 2) == s.m2", "s.m.put(:red, 2).eq(s.m2)"],
          ["s.m.put(s.c, s.m[s.d]) != s.m", "s.m.put(s.c, s.m[s.d]).ne(s.m)"]],
    union: [["s.set.union(s.set2) == s.set", "s.set.union(s.set2).eq(s.set)"]],
    intersection: [["s.set.intersection(s.set2).empty?", "s.set.intersection(s.set2).empty?"]],
    difference: [["s.set.difference(s.set2) == s.set", "s.set.difference(s.set2).eq(s.set)"]],
    subset?: [["s.set2.subset?(s.set)", "s.set2.subset?(s.set)"]]
  }.freeze

  # 2項の演算子の行を、変換器の表から生成する。リテラルどうしの組は、トレーシング版でも IR になるよう lift する。
  def generated_rows
    rows = []
    Compiler::ARITHMETIC.merge(Compiler::ORDERING).each_key do |operator|
      INT.each do |lname, (la, lt)|
        INT.each do |rname, (ra, rt)|
          ast = "#{la} #{operator} #{ra}"
          tracing = "#{lt} #{operator} #{rt}"
          if Compiler::ARITHMETIC.key?(operator)
            ast = "(#{ast}) >= 0"
            tracing = "(#{tracing}) >= 0"
          end
          rows << ["#{operator} #{lname} #{rname}", ast, tracing]
        end
      end
    end
    Compiler::EQUALITY.each do |operator, method|
      EQUALITY_OPERANDS.each do |type, (left, rights)|
        rights.each do |form, right|
          rows << ["#{operator} #{type} #{form}", "#{left} #{operator} #{right}", "#{left}.#{method}(#{right})"]
        end
      end
      # 型の決まらないリテラルを左に置く書き方。トレーシング版は、型からリテラルを作る。
      rows << ["#{operator} enum label-left", ":red #{operator} s.c", "enums[:color][:red].#{method}(s.c)"]
      rows << ["#{operator} int literal-left", "1 #{operator} s.n", "Fmspec::Expr.lift(1).#{method}(s.n)"]
    end
    rows
  end

  def hand_written_rows
    HAND_WRITTEN.flat_map do |name, pairs|
      pairs.each_with_index.map { |(ast, tracing), i| ["#{name} #{i}", ast, tracing] }
    end
  end

  # 行を宣言にして読み込み、AST版とトレーシング版のIRの組の列と、AST版の対応の検査の結果（行の順）を返す。
  def build(rows)
    declarations = rows.each_with_index.flat_map do |(_, ast, tracing), i|
      ["  invariant_ast(:a#{i}) { |s| #{ast} }", "  invariant(:t#{i}) { |s| #{tracing} }"]
    end
    source = format(MODEL, declarations: declarations.join("\n"))
    Dir.mktmpdir("fmspec-invariant-ast-matrix") do |directory|
      path = File.join(directory, "matrix.rb")
      File.write(path, source)
      model = eval(source, TOPLEVEL_BINDING, path) # rubocop:disable Security/Eval
      ir = model.to_ir
      constants = (ir["constants"] || []).to_h { |constant| [constant["name"], constant["value"]] }
      by_name = ir["invariants"].to_h { |invariant| [invariant["name"], canonical_expr(invariant["expr"], constants)] }
      pairs = rows.each_index.map { |i| [by_name.fetch("a#{i}"), by_name.fetch("t#{i}")] }
      [pairs, rows.each_index.map { |i| model.ast_checks.fetch("a#{i}") }]
    end
  end

  # AST版とトレーシング版のIRが一致することを確かめ、AST版の対応の検査の結果を返す。
  # 検査は構築時に行われ、対応しなければ InternalError で構築が失敗する。
  def assert_same_ir(rows)
    pairs, checks = build(rows)
    mismatches = rows.zip(pairs).reject { |_, (ast, tracing)| ast == tracing }
    message = mismatches.first(5).map do |(name, ast, tracing), (ast_ir, tracing_ir)|
      "#{name}\n  AST版: #{ast}\n    #{ast_ir.inspect}\n  トレーシング版: #{tracing}\n    #{tracing_ir.inspect}"
    end.join("\n")
    assert_empty mismatches, message
    checks
  end

  # 変換器が受け付ける構文には、すべて中核の対応（crates/fmspec-core/src/ir/ast.rs）を定めているので、
  # どの行も対応を確かめられる。
  def assert_checked(rows, checks)
    rows.zip(checks).each do |(name, ast, _), status|
      assert_equal("verified", status, "#{name}: #{ast}")
    end
  end

  def test_every_row_of_the_syntax_table_matches_the_tracing_form
    rows = generated_rows + hand_written_rows
    checks = assert_same_ir(rows)
    assert_checked(rows, checks)
  end

  # 変換器の表のどの名前にも、行がある。表に名前を足して行を足し忘れると失敗する。
  def test_every_name_in_the_converter_tables_has_rows
    called = (generated_rows + hand_written_rows).flat_map { |_, ast, _| calls_in(ast) }.uniq
    names = Compiler::ARITHMETIC.keys + Compiler::ORDERING.keys + Compiler::EQUALITY.keys + Compiler::FUNCTIONS.keys +
            Compiler::ITERATIONS + Compiler::PREDICATES + Compiler::ACCESSORS + Compiler::COLLECTION_METHODS.keys +
            %i[[] include? ! && ||]
    assert_empty names - called
    # == と != は、受理するすべての型で行を持つ。
    assert_equal %i[int bool enum tuple option record set map list].sort, EQUALITY_OPERANDS.keys.sort
  end

  # AST版のソースに現れる呼び出しと、&&、||。
  def calls_in(source)
    found = []
    stack = [Prism.parse(source).value]
    until stack.empty?
      node = stack.pop
      case node
      when Prism::CallNode then found << node.name
      when Prism::AndNode then found << :"&&"
      when Prism::OrNode then found << :"||"
      end
      stack.concat(node.compact_child_nodes)
    end
    found
  end

  # --- 有界生成 ---

  # 生成する式の文法。整数の式と真偽値の式を、深さ `depth` まで組み合わせる。
  # 返り値は [AST版, トレーシング版]。どちらも完全に括弧を付ける。
  class Generator
    INT_LEAVES = [["s.n", "s.n"], ["s.k", "s.k"], ["s.limit", "s.limit"]].freeze
    BOOL_LEAVES = [["s.on", "s.on"], ["s.up", "s.up"], ["s.enabled", "s.enabled"],
                   ["(s.c == :red)", "s.c.eq(:red)"], ["(s.c != s.default)", "s.c.ne(s.default)"],
                   ["(s.c == s.d)", "s.c.eq(s.d)"]].freeze

    def initialize(random) = @random = random

    def int(depth)
      return int_leaf if depth.zero? || @random.rand < 0.3

      case @random.rand(6)
      when 0..4
        operator = Compiler::ARITHMETIC.keys.sample(random: @random)
        binary(operator, int(depth - 1), int(depth - 1))
      else
        (c, ct), (a, at), (b, bt) = bool(depth - 1), int(depth - 1), int(depth - 1)
        ["ite(#{c}, #{a}, #{b})", "ite(#{ct}, #{at}, #{bt})"]
      end
    end

    def bool(depth)
      return bool_leaf if depth.zero? || @random.rand < 0.2

      case @random.rand(8)
      when 0 then logical("&&", "&", depth)
      when 1 then logical("||", "|", depth)
      when 2
        a, t = bool(depth - 1)
        ["!(#{a})", "(#{t}).not_"]
      when 3, 4 then binary(Compiler::ORDERING.keys.sample(random: @random), int(depth - 1), int(depth - 1))
      when 5 then equality(int(depth - 1), int(depth - 1))
      when 6 then equality(bool(depth - 1), bool(depth - 1))
      else
        (a, at), (b, bt) = bool(depth - 1), bool(depth - 1)
        ["implies(#{a}, #{b})", "(#{at}).implies(#{bt})"]
      end
    end

    private

    def int_leaf
      return INT_LEAVES.sample(random: @random) if @random.rand < 0.6

      value = @random.rand(4)
      [value.to_s, "Fmspec::Expr.lift(#{value})"]
    end

    def bool_leaf
      return BOOL_LEAVES.sample(random: @random) if @random.rand < 0.8

      value = @random.rand < 0.5
      [value.to_s, "Fmspec::Expr.lift(#{value})"]
    end

    def binary(operator, (a, at), (b, bt)) = ["(#{a} #{operator} #{b})", "(#{at} #{operator} #{bt})"]

    def logical(ast, tracing, depth)
      (a, at), (b, bt) = bool(depth - 1), bool(depth - 1)
      ["(#{a} #{ast} #{b})", "(#{at} #{tracing} #{bt})"]
    end

    def equality((a, at), (b, bt))
      operator, method = Compiler::EQUALITY.to_a.sample(random: @random)
      ["(#{a} #{operator} #{b})", "(#{at}).#{method}(#{bt})"]
    end
  end

  # 既定は固定の種で、毎回同じ式を生成する。FMSPEC_AST_SEED と FMSPEC_AST_COUNT で、種と数を変えて長く回せる。
  def test_generated_expressions_match_the_tracing_form
    seed = Integer(ENV.fetch("FMSPEC_AST_SEED", "20261130"))
    count = Integer(ENV.fetch("FMSPEC_AST_COUNT", "300"))
    generator = Generator.new(Random.new(seed))
    rows = Array.new(count) do |i|
      ast, tracing = generator.bool(4)
      ["生成 #{i}（種 #{seed}）", ast, tracing]
    end
    checks = assert_same_ir(rows)
    assert_checked(rows, checks)
  end
end
