# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"
require "prism"
require "tmpdir"

# invariant の変換の網羅の試験（git の履歴の docs/plans/ast_unification.md の段階1）。
#
# 構文表の行（演算子×オペランドの型と形）を生成し、どの行も変換でき、中核の対応の検査（verified）を通ることを確かめる。
# 演算子は変換器の表（Compiler::ARITHMETIC など）から取るので、表に行を足すと試験の行も増える。
# 表の名前のうち、行を持たないものがあれば失敗する。式の意味は、DSLの比較テスト（dsl_concrete_test.rb）が
# 解釈器と照らす。宣言はソースの写しから読むので、生成したソースをファイルに書いてから読み込む。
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
        step(:take) { |_s| update(:holding) { true } }
        step(:drop) { |_s| update(:holding) { false } }
      end
    %<declarations>s
    end
  RUBY

  # 型ごとの、整数のオペランドの書き方。
  INT = {
    state: "s.n",
    state2: "s.k",
    constant: "const(:limit)",
    literal: "2",
    compound: "(s.n + s.k)"
  }.freeze

  # == と != のオペランド。型ごとに、左に置く状態変数と、右に置く式の形。
  EQUALITY_OPERANDS = {
    int: ["s.n", { state: "s.k", constant: "const(:limit)", literal: "1" }],
    bool: ["s.on", { state: "s.up", constant: "const(:enabled)", literal: "true" }],
    enum: ["s.c", { state: "s.d", constant: "const(:default)", literal: ":red" }],
    tuple: ["s.t", { state: "s.u", constant: "const(:origin)", literal: "[1, :red]", expressions: "[s.r[:x], s.c]" }],
    option: ["s.o", { state: "s.p", expression: "some(s.c)", empty: "nil" }],
    record: ["s.r", { state: "s.q", literal: "{ tag: :green, x: 1 }", expressions: "{ x: s.n - 1, tag: s.c }" }],
    set: ["s.set", { state: "s.set2", empty: "Set[]", literal: "Set[:red, :green]", expressions: "Set[s.c, s.d]" }],
    map: ["s.m", { state: "s.m2", empty: "{}", literal: "{ red: 1, green: 2 }", expressions: "{ s.c => s.n - 1, :green => 0 }" }],
    list: ["s.l", { state: "s.l2", empty: "[]", literal: "[1, 2]", expressions: "[s.n - 1, s.l.first]" }]
  }.freeze

  # 表の名前ごとに、手で書いた行。AST版のソース。
  HAND_WRITTEN = {
    "!" => ["!s.on", "!(s.n < 2)"],
    "&&" => ["s.on && s.up", "s.on && true",
             "const(:enabled) && (s.n > 0)"],
    "||" => ["s.on || s.up", "false || s.on"],
    const: ["const(:limit) == s.n", "const(:enabled)", "const(:origin) == s.t", "const(:default) == :red"],
    if: ["(s.on ? s.n : 2) == 0",
         "(s.on ? s.c : s.d) == :red",
         "s.on ? s.up : false",
         "(s.on ? :green : s.c) == s.d",
         "s.d == (s.on ? :red : :green)",
         "if s.on then s.n elsif s.up then 1 else 2 end == 0"],
    all: ["all(s.on, s.up, s.n > 0)",
          "all(s.n > 0, any(s.on, s.up, s.c == :red), const(:enabled), !s.up)"],
    any: ["any(s.on, s.up, s.n == s.k)"],
    implies: ["implies(s.on, s.up)", "implies(s.n > 0, const(:enabled))"],
    some: ["s.o == some(s.c)", "s.p != some(:red)", "s.o == (s.on ? some(:green) : nil)"],
    forall: ["forall(:color) { |x| s.m[x] <= 2 }",
             "forall(s.set) { |x| s.c == x }",
             "forall(s.m) { |x| s.m[x] > 0 }",
             "forall(s.l) { |x| x < s.n }"],
    exists: ["exists(:color) { |x| s.c == x }",
             "exists(s.set) { |x| exists(s.m) { |y| x == y } }",
             "exists(s.l) { |x| x == 0 }"],
    "[]" => ["s.m[:red] == 0", "s.m[s.c] < s.m[s.d]",
             "s.l[0] == s.l[s.n]", "s.r[:x] < 2 && s.r[:tag] == :red",
             "s.t[0] == 1 && s.t[1] == s.c"],
    include?: ["s.set.include?(:red)", "s.set.include?(s.c)",
               "s.l.include?(s.n)", "s.l.include?(1)"],
    some?: ["s.o.some?"],
    none?: ["s.o.none?"],
    empty?: ["s.set.empty?", "s.m.empty?", "s.l.empty?"],
    all?: ["s.worker.all? { |w| w.holding }",
           "s.worker.all? { |w, i| implies(w.pc == :take, s.n != i) }"],
    any?: ["s.worker.any? { |w| w.done }"],
    count: ["s.worker.count { |w| !w.holding } == s.n"],
    literals: ["true", "s.c == const(:default) && s.t != const(:origin)"],
    process: ["s.worker[0].pc == :take || s.worker[1].holding"],
    min: ["min(s.n, s.k) == 1", "min(s.n + 1, 2) < const(:limit)"],
    max: ["max(s.n, 2) >= s.k"],
    size: ["s.set.size + s.m.size + s.l.size == 2"],
    first: ["s.l.first == 1"],
    last: ["s.l.last == s.n"],
    pop: ["s.l.pop == s.l2"],
    shift: ["s.l.shift == s.l2"],
    unwrap: ["s.p.unwrap == :red"],
    keys: ["s.m.keys == s.set"],
    add: ["s.set.add(:green) == s.set2", "s.set.add(s.c).include?(s.d)"],
    push: ["s.l.push(s.n) == s.l2"],
    delete: ["s.set.delete(:red).empty?", "s.m.delete(s.c) == s.m2"],
    key?: ["s.m.key?(:red)"],
    put: ["s.m.put(:red, 2) == s.m2",
          "s.m.put(s.c, s.m[s.d]) != s.m"],
    union: ["s.set.union(s.set2) == s.set"],
    intersection: ["s.set.intersection(s.set2).empty?"],
    difference: ["s.set.difference(s.set2) == s.set"],
    subset?: ["s.set2.subset?(s.set)"]
  }.freeze

  # 2項の演算子の行を、変換器の表から生成する。[行の名前, AST版のソース] の列。
  def generated_rows
    rows = []
    Compiler::ARITHMETIC.merge(Compiler::ORDERING).each_key do |operator|
      INT.each do |lname, left|
        INT.each do |rname, right|
          ast = "#{left} #{operator} #{right}"
          ast = "(#{ast}) >= 0" if Compiler::ARITHMETIC.key?(operator)
          rows << ["#{operator} #{lname} #{rname}", ast]
        end
      end
    end
    Compiler::EQUALITY.each_key do |operator|
      EQUALITY_OPERANDS.each do |type, (left, rights)|
        rights.each { |form, right| rows << ["#{operator} #{type} #{form}", "#{left} #{operator} #{right}"] }
      end
      # 型の決まらないリテラルを左に置く書き方。
      rows << ["#{operator} enum label-left", ":red #{operator} s.c"]
      rows << ["#{operator} int literal-left", "1 #{operator} s.n"]
    end
    rows
  end

  def hand_written_rows
    HAND_WRITTEN.flat_map do |name, sources|
      sources.each_with_index.map { |ast, i| ["#{name} #{i}", ast] }
    end
  end

  # 行を宣言にして読み込み、対応の検査の結果を行の順に返す。検査は構築時に行われ、対応しなければ
  # InternalError で構築が失敗する。
  def build(rows)
    declarations = rows.each_with_index.map { |(_, ast), i| "  invariant(:a#{i}) { |s| #{ast} }" }
    source = format(MODEL, declarations: declarations.join("\n"))
    Dir.mktmpdir("fmspec-invariant-ast-matrix") do |directory|
      path = File.join(directory, "matrix.rb")
      File.write(path, source)
      model = eval(source, TOPLEVEL_BINDING, path) # rubocop:disable Security/Eval
      rows.each_index.map { |i| model.ast_checks.fetch("a#{i}") }
    end
  end

  # 変換器が受け付ける構文には、すべて中核の対応（crates/fmspec-core/src/ir/ast.rs）を定めているので、
  # どの行も対応を確かめられる。
  def test_every_row_of_the_syntax_table_is_checked
    rows = generated_rows + hand_written_rows
    rows.zip(build(rows)).each do |(name, ast), status|
      assert_equal("verified", status, "#{name}: #{ast}")
    end
  end

  # 変換器の表のどの名前にも、行がある。表に名前を足して行を足し忘れると失敗する。
  def test_every_name_in_the_converter_tables_has_rows
    called = (generated_rows + hand_written_rows).flat_map { |_, ast| calls_in(ast) }.uniq
    names = Compiler::ARITHMETIC.keys + Compiler::ORDERING.keys + Compiler::EQUALITY.keys + Compiler::FUNCTIONS.keys +
            Compiler::ITERATIONS + Compiler::PREDICATES + Compiler::ACCESSORS + Compiler::COLLECTION_METHODS.keys +
            %i[[] include? ! && || if]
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
      when Prism::IfNode then found << :if
      end
      stack.concat(node.compact_child_nodes)
    end
    found
  end
end
