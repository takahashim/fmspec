# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"

# 関数（docs/plans/recursive_define.md）。引数と戻り値の型を書いた function は、展開せず IR の関数になる。
class RecursiveDefineTest < Minitest::Test
  # List の i 番目以降の要素の和と、それを呼ぶ展開する定義。
  def sums(&block)
    Fmspec.define(:sums) do
      constant :bonus, int(0..5), 2
      define(:double) { |x| x * 2 }
      function(:sum_from, l: list_of(int(0..9), max: 3), i: int(0..3), returns: int(0..29)) do |l, i|
        decreases(l.size - i) { ite(i >= l.size, const(:bonus), l[i] + sum_from(l, i + 1)) }
      end
      function(:twice, l: list_of(int(0..9), max: 3), returns: int(0..58)) do |l|
        decreases(0) { double(sum_from(l, 0)) }
      end
      # 自分自身を呼ばない定義は、減少量を省ける。
      function(:half, l: list_of(int(0..9), max: 3), returns: int(0..29)) { |l| twice(l) / 2 }
      state :queue, list_of(int(0..9), max: 3), initial: []
      action :push, x: int(0..9) do |s, x|
        guard { s.queue.size < 3 }
        update(:queue) { s.queue.push(x) }
      end
      instance_eval(&block) if block
    end
  end

  def test_a_recursive_definition_becomes_an_ir_function
    model = sums do
      invariant(:total) { |s| twice(s.queue) == 2 * sum_from(s.queue, 0) }
      invariant(:bonus) { |s| const(:bonus) == const(:bonus) }
    end
    functions = model.to_ir.fetch("functions")
    assert_equal %w[sum_from twice half], functions.map { |f| f["name"] }
    sum_from = functions.first
    assert_equal [{ "name" => "l", "type" => { "list" => { "of" => { "int" => { "min" => 0, "max" => 9 } }, "max" => 3 } } },
                  { "name" => "i", "type" => { "int" => { "min" => 0, "max" => 3 } } }], sum_from["params"]
    assert_equal({ "int" => { "min" => 0, "max" => 29 } }, sum_from["returns"])
    assert_equal({ "sub" => [{ "size" => [{ "local" => "l" }] }, { "local" => "i" }] }, sum_from["decreases"])
    assert_includes JSON.generate(sum_from["body"]), '{"call":{"fn":"sum_from","args":[{"local":"l"},{"add":[{"local":"i"},{"int":1}]}]}}'
    # 減少量を省いた定義の減少量は 0 で、decreases(0) と書いた定義と同じIRになる。
    assert_equal({ "int" => 0 }, functions.last["decreases"])
    assert_includes JSON.generate(sum_from["body"]), '{"const":"bonus"}'
    # 展開する定義 double は、twice の本体の中で展開する。
    assert_equal({ "mul" => [{ "call" => { "fn" => "sum_from", "args" => [{ "local" => "l" }, { "int" => 0 }] } }, { "int" => 2 }] },
                 functions[1]["body"])
    assert_equal({ "int" => 0 }, functions[1]["decreases"])
    assert_equal({ "file" => __FILE__, "line" => 13 }, sum_from["source"])
    assert_equal "verified", model.ast_checks[[:function, "sum_from"]]
    assert_equal "verified", model.ast_checks[[:function, "twice"]]
    assert_equal "verified", model.ast_checks[[:function, "half"]]

    result = model.check
    assert_equal :verified, result.status
  end

  def test_a_recursive_definition_can_violate_an_invariant
    model = sums { invariant(:small) { |s| sum_from(s.queue, 0) <= 20 } }
    result = model.check
    assert_equal :violated, result.status
    assert_equal "small", result.property["name"]
    assert_equal :violated, model.replay(result.trace).status
  end

  def test_a_result_outside_the_return_type_is_an_error
    model = Fmspec.define(:narrow) do
      function(:sum_from, l: list_of(int(0..9), max: 3), i: int(0..3), returns: int(0..10)) do |l, i|
        decreases(l.size - i) { ite(i >= l.size, 0, l[i] + sum_from(l, i + 1)) }
      end
      state :queue, list_of(int(0..9), max: 3), initial: []
      action(:push, x: int(0..9)) { |s, x| update(:queue) { ite(s.queue.size < 3, s.queue.push(x), s.queue) } }
      invariant(:any) { |s| sum_from(s.queue, 0) >= 0 }
    end
    result = model.check
    assert_equal :error, result.status
    assert_equal({ "kind" => "not_in_domain" }, result.property["error"])
  end

  # 正規表現の表 RE の r 番目の節点の言語に、入力の区間 [i, j) が属するか（docs/plans/recursive_define.md の例）。
  Language = Fmspec.define(:language) do
    kind = enum(:kind, :empty, :byte, :cat, :alt, :star)
    node = record(kind: kind, c: int(0..255), a: int(0..7), b: int(0..7))
    bytes = list_of(int(0..255), max: 6)
    # (a|b)*c
    constant :re, list_of(node, max: 8), [
      { kind: :byte, c: 97, a: 0, b: 0 }, { kind: :byte, c: 98, a: 0, b: 0 }, { kind: :alt, c: 0, a: 0, b: 1 },
      { kind: :star, c: 0, a: 2, b: 0 }, { kind: :byte, c: 99, a: 0, b: 0 }, { kind: :cat, c: 0, a: 3, b: 4 }
    ]
    constant :input, bytes, []
    constant :expected, true
    function(:matches, inp: bytes, r: int(0..7), i: int(0..6), j: int(0..6), returns: bool) do |inp, r, i, j|
      decreases(r * 7 + (j - i)) do
        ite(const(:re)[r][:kind] == :empty, i == j,
            ite(const(:re)[r][:kind] == :byte, j == i + 1 && inp[i] == const(:re)[r][:c],
                ite(const(:re)[r][:kind] == :cat,
                    exists(int(0..6)) { |k| i <= k && k <= j && matches(inp, const(:re)[r][:a], i, k) && matches(inp, const(:re)[r][:b], k, j) },
                    ite(const(:re)[r][:kind] == :alt,
                        matches(inp, const(:re)[r][:a], i, j) || matches(inp, const(:re)[r][:b], i, j),
                        i == j || exists(int(0..6)) { |k| i < k && k <= j && matches(inp, const(:re)[r][:a], i, k) && matches(inp, r, k, j) }))))
      end
    end
    state :done, bool, initial: false
    invariant(:accepts) { |s| matches(const(:input), 5, 0, const(:input).size) == const(:expected) }
  end

  def test_a_recursive_definition_states_the_language_of_a_regular_expression
    ["c", "abc", "bbac", "", "ab", "ca", "abcc", "aaaaac"].each do |text|
      expected = text.match?(/\A(a|b)*c\z/)
      result = Language.with(input: text.bytes, expected: expected).check
      assert_equal :verified, result.status, "#{text.inspect}: #{result}"
    end
  end

  # 表が「子の番号は親より小さい」を破ると、減少量の検査が評価エラーとして報告する。
  def test_a_measure_that_does_not_decrease_is_an_error
    table = Language.to_ir.fetch("constants").find { |c| c["name"] == "re" }
    refute_nil table
    looping = [{ kind: :byte, c: 97, a: 0, b: 0 }, { kind: :byte, c: 98, a: 0, b: 0 }, { kind: :alt, c: 0, a: 2, b: 1 },
               { kind: :star, c: 0, a: 2, b: 0 }, { kind: :byte, c: 99, a: 0, b: 0 }, { kind: :cat, c: 0, a: 3, b: 4 }]
    result = Language.with(re: looping, input: "ac".bytes).check
    assert_equal :error, result.status
    assert_equal({ "kind" => "not_decreasing" }, result.property["error"])
  end

  def test_the_evaluation_budget_is_an_option
    model = sums { invariant(:total) { |s| sum_from(s.queue, 0) >= 0 } }
    result = model.check(max_eval_depth: 2)
    assert_equal :inconclusive, result.status
    assert_equal :eval_budget, result.reason
    assert_equal :verified, model.check(max_eval_depth: 4).status
    assert_equal :inconclusive, model.check(max_eval_calls: 1).status
    assert_raises(ArgumentError) { model.check(max_eval_depth: 0) }
  end

  # examples/recursion/longest_match.rb：字句解析の1歩は決定的で、トークンは位置の順に並ぶ。
  def test_the_longest_match_example_is_verified
    path = File.expand_path("../examples/recursion/longest_match.rb", __dir__)
    model = eval(File.read(path), TOPLEVEL_BINDING, path) # rubocop:disable Security/Eval
    assert_equal %w[matches], model.to_ir.fetch("functions").map { |f| f["name"] }
    result = model.check(deadlock: true)
    assert_equal :verified, result.status, result.to_s
  end

  def test_composition_prefixes_the_functions
    part = Fmspec.define(:part) do
      function(:depth, n: int(0..3), returns: int(0..3)) do |n|
        decreases(n) { ite(n == 0, 0, 1 + depth(n - 1)) }
      end
      state :n, int(0..3), initial: 0
      action(:inc) { |s| guard { s.n < 3 }; update(:n) { s.n + 1 } }
      invariant(:same) { |s| depth(s.n) == s.n }
    end
    composed = Fmspec.compose(:both, left: part, right: part)
    assert_equal %w[left.depth right.depth], composed.to_ir.fetch("functions").map { |f| f["name"] }
    assert_includes JSON.generate(composed.to_ir.fetch("functions")), '"fn":"right.depth"'
    assert_equal :verified, composed.check.status

    # 合成のブロックの式と詳細化の写像は、関数を持つモデルの上でも、構文木とIRの対応を検査できる。
    with_block = Fmspec.compose(:both, left: part, right: part) { invariant(:same_n) { |s| s.left.n >= 0 } }
    assert_equal :verified, with_block.check.status
    counter = Fmspec.define(:counter) do
      state :n, int(0..3), initial: 0
      action(:inc) { |s| guard { s.n < 3 }; update(:n) { s.n + 1 } }
    end
    refinement = Fmspec.refinement(:r, concrete: part, abstract: counter) { map(:n) { |s| s.n } }
    assert_equal :refines, refinement.check(max_eval_depth: 4).status
  end

  def test_definition_errors_are_reported
    rejected = lambda do |pattern, &block|
      error = assert_raises(Fmspec::BuildError) do
        Fmspec.define(:bad) do
          constant :limit, 3
          state :n, int(0..3), initial: 0
          instance_eval(&block)
        end
      end
      assert_match pattern, error.message
    end
    # 型を書いた定義は function で書く。define は展開する定義だけである。
    rejected.(/引数と戻り値の型を書いた定義は、function で書きます/) do
      define(:f, n: int(0..3), returns: int(0..3)) { |n| decreases(n) { n } }
    end
    rejected.(/戻り値の型を returns: に書きます/) do
      function(:f, n: int(0..3)) { |n| decreases(n) { n } }
    end
    rejected.(/ブロックの引数は、型を書いた引数と同じ名前を同じ順に書きます（n, m）/) do
      function(:f, n: int(0..3), m: int(0..3), returns: int(0..3)) { |m, n| decreases(n) { m } }
    end
    rejected.(/自分自身を呼ぶ定義には、本体を decreases\(減少量\) \{ 式 \} の形にして減少量を書きます/) do
      function(:f, n: int(0..3), returns: int(0..3)) { |n| ite(n == 0, 0, f(n - 1)) }
    end
    rejected.(/自分自身を呼ぶ定義には、本体を decreases\(減少量\) \{ 式 \} の形にして減少量を書きます/) do
      function(:f, n: int(0..3), returns: bool) { |n| exists(int(0..3)) { |k| k < n && f(k) } }
    end
    rejected.(/展開する定義の本体からは、それより前に定義したものだけを呼べます（f）/) do
      define(:g) { |x| f(x) }
      function(:f, n: int(0..3), returns: int(0..3)) { |n| g(n) }
    end
    rejected.(/decreases\(減少量\) \{ 式 \} は、括弧で囲まずに本体に書きます/) do
      function(:f, n: int(0..3), returns: int(0..3)) { |n| (decreases(n) { n }) }
    end
    rejected.(/decreases\(減少量\) \{ 式 \} は、括弧で囲まずに本体に書きます/) do
      function(:f, n: int(0..3), returns: int(0..3)) { |n| ((decreases(n) { n })) }
    end
    rejected.(/定義 f の本体: int の式が必要です/) do
      function(:f, n: int(0..3), returns: int(0..3)) { |n| n == 0 }
    end
    rejected.(/decreases のブロックは引数を取りません/) do
      function(:f, n: int(0..3), returns: int(0..3)) { |n| decreases(n) { |x| x } }
    end
    rejected.(/定義 f の減少量: int の式が必要です/) do
      function(:f, n: int(0..3), returns: int(0..3)) { |n| decreases(n == 0) { n } }
    end
    rejected.(/減少量からは自分自身も呼べません（f）/) do
      function(:f, n: int(0..3), returns: int(0..3)) { |n| decreases(f(n)) { n } }
    end
    rejected.(/呼び出し g は使えません/) do
      function(:f, n: int(0..3), returns: int(0..3)) { |n| decreases(n) { g(n) } }
      function(:g, n: int(0..3), returns: int(0..3)) { |n| decreases(n) { n } }
    end
    rejected.(/定義 f の本体: int の式が必要です/) do
      function(:f, n: int(0..3), returns: int(0..3)) { |n| decreases(n) { n == 0 } }
    end
    rejected.(/番号付きのブロックの引数（_1）は使えません。ブロックの引数に名前を付けます/) do
      function(:f, n: int(0..3), returns: bool) { |n| exists(int(0..3)) { _1 < n } }
    end
    rejected.(/番号付きのブロックの引数（_1）は使えません/) do
      define(:g) { |x| exists(int(0..3)) { _1 < x } }
    end
    label = "one"
    rejected.(/ローカル変数 label の値（String）は埋め込めません/) do
      function(:f, n: int(0..3), returns: int(0..3)) { |n| decreases(n) { ite(label == :one, n, 0) } }
    end
    rejected.(/decreases は、再帰的な定義の本体の最も外側にだけ書けます/) do
      function(:f, n: int(0..3), returns: int(0..3)) { |n| decreases(n) { decreases(n) { n } } }
    end
    rejected.(/decreases は、再帰的な定義の本体の最も外側にだけ書けます/) do
      invariant(:i) { |s| decreases(s.n) { true } }
    end
    rejected.(/引数の名前 _10 は、量化の変数の名前と重なるので使えません/) do
      function(:f, _10: int(0..3), returns: int(0..3)) { |_10| decreases(_10) { _10 } }
    end
    rejected.(/const は式の関数の名前なので、定義の名前にできません/) do
      function(:const, n: int(0..3), returns: int(0..3)) { |n| decreases(n) { n } }
    end
    rejected.(/decreases は式の関数の名前なので、定義の名前にできません/) do
      define(:decreases) { |n| n }
    end
    rejected.(/未定義の定数です: nope/) do
      invariant(:i) { |s| const(:nope) == s.n }
    end
    rejected.(/const の引数は、定数の名前のシンボルリテラルです/) do
      invariant(:i) { |s| const("limit") == s.n }
    end
    rejected.(/未定義の定数です: n/) do
      invariant(:i) { |s| const(:n) == s.n }
    end
    rejected.(/定義 f の引数 n: int の式が必要です/) do
      function(:f, n: int(0..3), returns: int(0..3)) { |n| decreases(n) { n } }
      invariant(:i) { |s| f(s.n == 0) == 0 }
    end
    rejected.(/f の引数は1個です（2個あります）/) do
      function(:f, n: int(0..3), returns: int(0..3)) { |n| decreases(n) { n } }
      invariant(:i) { |s| f(s.n, 1) == 0 }
    end
  end

  # 再帰的な定義の本体と減少量は、外側の Ruby のローカル変数と定数を、構築時の値として読む。
  # 量化の範囲の両端にも書ける。
  WIDTH = 3

  def test_a_recursive_definition_reads_build_time_values
    model = Fmspec.define(:built) do
      last = WIDTH - 1
      bytes = list_of(int(0..9), max: WIDTH)
      function(:big_from, l: bytes, i: int(0..WIDTH), returns: bool) do |l, i|
        decreases(WIDTH - i) { i < l.size && (l[i] > last || big_from(l, i + 1)) }
      end
      function(:big_at, l: bytes, returns: bool) { |l| exists(int(0..last)) { |k| k < l.size && l[k] > last } }
      state :q, bytes, initial: []
      action :push, x: int(0..9) do |s, x|
        guard { s.q.size < WIDTH }
        update(:q) { s.q.push(x) }
      end
      invariant(:same) { |s| big_from(s.q, 0) == big_at(s.q) }
    end
    assert_equal :verified, model.check.status
    big_from, big_at = model.to_ir.fetch("functions")
    assert_equal({ "sub" => [{ "int" => 3 }, { "local" => "i" }] }, big_from["decreases"])
    assert_equal({ "int" => { "min" => 0, "max" => 2 } }, big_at["body"]["exists"]["type"])
  end

  # Ruby の定数は、量化の範囲の両端にも書ける。作り直したモデルと合成したモデルでも、値はリテラルのまま残る。
  def test_build_time_values_survive_rebuilds_and_composition
    model = Fmspec.define(:built) do
      function(:any_big, l: list_of(int(0..9), max: WIDTH), returns: bool) do |l|
        exists(int(0..WIDTH)) { |k| k < l.size && l[k] > WIDTH }
      end
      constant :cap, int(0..3), 3
      state :q, list_of(int(0..9), max: WIDTH), initial: []
      action :push, x: int(0..9) do |s, x|
        guard { s.q.size < const(:cap) }
        update(:q) { s.q.push(x) }
      end
      invariant(:ok) { |s| any_big(s.q) || forall(int(0..WIDTH)) { |k| k >= s.q.size || s.q[k] <= WIDTH } }
    end
    rebuilt = model.with(cap: 2)
    composed = Fmspec.compose(:both, left: model, right: rebuilt)
    [model, rebuilt, composed].each do |m|
      assert_equal :verified, m.check.status
      body = JSON.generate(m.to_ir.fetch("functions").first["body"])
      assert_includes body, '"type":{"int":{"min":0,"max":3}}'
    end
    assert_equal %w[left.any_big right.any_big], composed.to_ir.fetch("functions").map { |f| f["name"] }
  end

  # プロセスのインスタンスの番号にも、整数の Ruby の定数を書ける。記録の値を書き換えれば、中核が拒否する。
  SECOND = 1

  def test_a_constant_names_a_process_instance
    build = lambda do
      Fmspec.define(:racy) do
        state :count, int(0..2), initial: 0
        process :incr, count: 2 do
          local :seen, int(0..2), initial: 0
          step(:load) { |s| update(:seen) { s.count } }
          step(:store) { |s| update(:count) { s.seen + 1 } }
        end
        invariant(:second_done) { |s| implies(s.incr[SECOND].done, s.count >= 1) }
      end
    end
    model = build.call
    assert_includes JSON.generate(model.to_ir), "incr[1].pc"
    assert_equal :verified, model.check.status

    original = Fmspec::InvariantAST.method(:convert)
    Fmspec::InvariantAST.define_singleton_method(:convert) do |**options|
      expr, record, values = original.call(**options)
      [expr, record, values.transform_values { { "integer" => 0 } }]
    end
    error = assert_raises(Fmspec::InternalError) { build.call }
    assert_match(/構文木と対応しません/, error.message)
  ensure
    Fmspec::InvariantAST.define_singleton_method(:convert, original) if original
  end

  # 記録に添えた構築時の値が、IRのリテラルと合わなければ、中核が拒否する。本体の値も、減少量の値も確かめる。
  def test_a_wrong_build_time_value_of_a_function_is_detected
    original = Fmspec::InvariantAST::Function.instance_method(:record)
    Fmspec::InvariantAST::Function.define_method(:record) do
      record = original.bind(self).call
      record.merge("values" => record["values"].map { |v| v.merge("value" => { "integer" => 7 }) })
    end
    limit = 2
    top = 3
    {
      "本体" => -> { function(:capped, n: int(0..3), returns: int(0..3)) { |n| ite(n > limit, limit, n) } },
      "減少量" => -> { function(:capped, n: int(0..3), returns: int(0..3)) { |n| decreases(top - n) { n } } }
    }.each do |what, definition|
      error = assert_raises(Fmspec::InternalError, what) do
        Fmspec.define(:built) do
          instance_exec(&definition)
          state :n, int(0..3), initial: 0
          invariant(:i) { |s| capped(s.n) <= 3 }
        end
      end
      assert_match(/構文木と対応しません/, error.message, what)
    end
  ensure
    Fmspec::InvariantAST::Function.define_method(:record, original)
  end

  # 中核は、再帰的な定義の記録をIRの同じ名前の関数と照らす。記録の本体を書き換えれば対応せず、
  # 記録のないIRの関数があれば、宣言の記録の検査を受け付けない。
  def test_a_wrong_function_record_is_detected
    original = Fmspec::InvariantAST::Function.instance_method(:record)
    tampers = {
      "本体" => [->(r) { r.merge("body" => JSON.parse(JSON.generate(r["body"]).sub('{"integer":1}', '{"integer":2}'))) }, /構文木と対応しません/],
      "定数" => [->(r) { r.merge("body" => JSON.parse(JSON.generate(r["body"]).sub('"bonus"', '"other"'))) }, /対応を定めていない構文/],
      "引数の名前" => [->(r) { r.merge("parameters" => %w[i l]) }, /構文木と対応しません/],
      "名前" => [->(r) { r.merge("name" => "other") }, /検査できません/]
    }
    tampers.each do |what, (tamper, message)|
      Fmspec::InvariantAST::Function.define_method(:record) { tamper.(original.bind(self).call) }
      error = assert_raises(Fmspec::InternalError, what) { sums { invariant(:i) { |s| sum_from(s.queue, 0) >= 0 } } }
      assert_match message, error.message, what
    end
  ensure
    Fmspec::InvariantAST::Function.define_method(:record, original)
  end

  # 減少量を省いた定義の記録は、IRの減少量が 0 のリテラルのときだけ対応する。
  def test_a_measure_left_out_must_be_zero_in_the_ir
    original = Fmspec::InvariantAST::Function.instance_method(:ir)
    Fmspec::InvariantAST::Function.define_method(:ir) do
      ir = original.bind(self).call
      ir["name"] == "half" ? ir.merge("decreases" => { "int" => 1 }) : ir
    end
    error = assert_raises(Fmspec::InternalError) { sums { invariant(:i) { |s| half(s.queue) >= 0 } } }
    assert_match(/構文木と対応しません/, error.message)
  ensure
    Fmspec::InvariantAST::Function.define_method(:ir, original)
  end
end
