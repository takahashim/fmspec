# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"
require "json"
require "tmpdir"

# invariant の構文木とIRの対応を、中核の検証済みの検査（crates/fmspec-core/src/ir/ast_check.rs）で
# 確かめる経路（git の履歴の docs/plans/ast_unification.md の段階2）。
class InvariantAstCheckTest < Minitest::Test
  Compiler = Fmspec::InvariantAST::Compiler
  FIXTURES = File.expand_path("fixtures/ast_check", __dir__)

  # 期待するIR。削除したトレーシング版の DSL で同じモデルを書いて作ったIRを、ソース位置を除いて固定したもの。
  def fixture(name) = JSON.parse(File.read(File.join(FIXTURES, "#{name}.json")))

  # IRの `keys` の要素から、要素ごとのソース位置を除く。
  def without_source(built, *keys)
    built.to_ir.slice(*keys).transform_values { |v| v.is_a?(Array) ? v.map { |x| x.except("source") } : v }
  end

  def actions_of(built) = built.to_ir["actions"].map { |x| x.except("source") }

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
      invariant(:p) { |s| ((s.n + -1 <= 2) && !s.on || true) && false }
      block = @ast_records.first[1]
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

  def test_declarations_are_verified
    checked = model do
      invariant(:arithmetic) { |s| (s.n + 1) * 2 - const(:limit) / 2 % 3 >= -1 }
      invariant(:logic) { |s| !(s.n < 3) && s.on || s.n != const(:limit) && (s.on == false) }
      invariant(:label) { |s| s.c == :red && :green != s.c }
      invariant(:conditional) { |s| implies(s.on, (s.n > 0 ? s.c : s.c) == :red) }
    end
    assert_equal({ "arithmetic" => "verified", "logic" => "verified", "label" => "verified",
                   "conditional" => "verified" }, checked.ast_checks)
    assert_equal checked.ast_checks, checked.with(limit: 2).ast_checks
  end

  # 複合型の式。[] は、受け手の型で Map の get、List の at、Record の field、Tuple の nth のどれかになる。
  def test_composite_expressions_are_verified
    checked = Fmspec.define(:composite) do
      color = enum(:color, :red, :green)
      state :m, map_of(color, int(0..2)), initial: { red: 0, green: 1 }
      state :l, list_of(int(0..2), max: 2), initial: [1]
      state :r, record(x: int(0..2), tag: color), initial: { x: 0, tag: :red }
      state :t, tuple(int(0..2), color), initial: [1, :red]
      state :o, option(color), initial: nil
      state :set, set_of(color), initial: Set[:red]
      invariant(:index) { |s| s.m[:red] + s.l[0] >= s.r[:x] && s.t[1] == s.r[:tag] }
      invariant(:predicates) { |s| implies(s.o.some?, s.o == some(s.t[1])) || s.o.none? && !s.set.empty? }
      invariant(:membership) { |s| s.set.include?(:green) || s.l.include?(1) || s.t != [2, :green] }
    end
    assert_equal({ "index" => "verified", "predicates" => "verified", "membership" => "verified" }, checked.ast_checks)
  end

  # Record と Set の値のリテラル。IR の Record のフィールドは型の順に並び、Hash に書いた順とは限らない。
  def literals
    Fmspec.define(:literals) do
      color = enum(:color, :red, :green)
      state :r, record(x: int(0..2), y: int(0..2)), initial: { x: 0, y: 1 }
      state :set, set_of(color), initial: Set[:red]
      state :o, option(color), initial: nil
      invariant(:record) { |s| s.r != { y: 1, x: 2 } }
      invariant(:set) { |s| s.set != Set[:red, :green] || s.set == Set[] }
      invariant(:none) { |s| s.o == nil || s.o.some? } # rubocop:disable Style/NilComparison
    end
  end

  def test_record_and_set_literals_are_verified
    assert_equal({ "record" => "verified", "set" => "verified", "none" => "verified" }, literals.ast_checks)
  end

  def test_a_wrong_record_or_set_literal_is_detected
    swap = ->(fields) { [fields[0].merge("expr" => fields[1]["expr"]), fields[1].merge("expr" => fields[0]["expr"])] }
    tampers = {
      "フィールドの値" => ->(node) { node.key?("record") ? { "record" => swap.(node["record"]) } : node },
      "フィールドの名前" => lambda do |node|
        node.key?("record") ? { "record" => node["record"].map { |f| f.merge("name" => "x") } } : node
      end,
      "フィールドの数" => ->(node) { node.key?("record") ? { "record" => node["record"].take(1) } : node },
      "Set の要素" => lambda do |node|
        node.key?("set") ? { "set" => node["set"].merge("items" => node["set"]["items"].reverse) } : node
      end,
      "Set の要素の数" => lambda do |node|
        node.key?("set") ? { "set" => node["set"].merge("items" => node["set"]["items"].take(1)) } : node
      end,
      "nil" => ->(node) { node.key?("none") ? { "some" => [{ "enum" => { "type" => "color", "variant" => "red" } }] } : node }
    }
    tampers.each do |what, tamper|
      assert_raises(Fmspec::InternalError, what) { with_converter(tamper) { literals } }
    end
  end

  # 変換器が誤ったIRを出せば、構築時に InternalError になる。誤りは、変換の結果のIRを書き換えて作る。
  def test_a_converter_error_is_detected_at_build_time
    tampers = {
      "演算子" => ->(node) { node.key?("le") ? { "lt" => node["le"] } : node },
      "状態変数" => ->(node) { node == { "var" => 0 } ? { "var" => 1 } : node },
      "整数" => ->(node) { node == { "int" => 1 } ? { "int" => 2 } : node },
      "定数" => ->(node) { node == { "const" => "limit" } ? { "int" => 3 } : node },
      "オペランドの順" => ->(node) { node.key?("add") ? { "add" => node["add"].reverse } : node },
      "&& と ||" => ->(node) { node.key?("all") ? { "any" => node["all"] } : node },
      "ラベル" => ->(node) { node["enum"] ? { "enum" => node["enum"].merge("variant" => "green") } : node },
      "if の枝" => ->(node) { node.key?("ite") ? { "ite" => node["ite"].values_at(0, 2, 1) } : node },
      "implies の向き" => ->(node) { node.key?("implies") ? { "implies" => node["implies"].reverse } : node }
    }
    tampers.each do |what, tamper|
      error = assert_raises(Fmspec::InternalError, what) do
        with_converter(tamper) do
          model { invariant(:i) { |s| s.n + 1 <= const(:limit) && !s.on && implies(s.on, (s.on ? s.n : 2) == 1 && s.c == :red) } }
        end
      end
      assert_match(/invariant i: the IR built from the syntax tree does not correspond to the syntax tree \(a bug in the invariant converter\)/, error.message)
    end
  end

  # 量化。型の全体をたどるものと、Set、Map、List をたどるもの。入れ子の量化は外側の束縛変数を参照する。
  def quantifiers
    Fmspec.define(:quantifiers) do
      color = enum(:color, :red, :green)
      state :c, color, initial: :red
      state :set, set_of(color), initial: Set[:red]
      state :m, map_of(color, int(0..2)), initial: { red: 0, green: 1 }
      state :l, list_of(int(0..2), max: 2), initial: [1]
      invariant(:type) { |s| forall(:color) { |x| x == s.c || exists(s.set) { |y| y != x } } }
      invariant(:collections) { |s| forall(s.m) { |k| s.m[k] >= 0 } && exists(s.l) { |v| v <= 2 } }
    end
  end

  def test_quantifiers_are_verified
    assert_equal({ "type" => "verified", "collections" => "verified" }, quantifiers.ast_checks)
  end

  def test_a_wrong_quantifier_is_detected
    tampers = {
      "forall と exists" => ->(node) { node.key?("forall") ? { "exists" => node["forall"] } : node },
      "束縛変数の取り違え" => ->(node) { node.key?("ne") ? { "ne" => node["ne"].reverse } : node },
      "束縛変数のIRの名前" => ->(node) { node.key?("exists") ? { "exists" => node["exists"].merge("name" => "_x") } : node },
      "範囲の型" => ->(node) { node["type"] == { "enum" => "color" } ? node.merge("type" => { "enum" => "other" }) : node },
      "範囲の式" => ->(node) { node["in"] == { "var" => 1 } ? node.merge("in" => { "var" => 3 }) : node }
    }
    tampers.each do |what, tamper|
      assert_raises(Fmspec::InternalError, what) { with_converter(tamper) { quantifiers } }
    end
  end

  # プロセスの状態。インスタンスの参照と、インスタンスをたどる書き方（変換時に、インスタンスの数だけ本体を並べる）。
  def processes(count = 3)
    Fmspec.define(:processes) do
      state :x, int(0..3), initial: 0
      process :worker, count: count do |_id|
        local :holding, bool, initial: false
        step(:take) { |_s| update(:holding) { true } }
        step(:drop) { |_s| update(:holding) { false } }
      end
      process :aborter, count: 1, crash: :abort do |_id|
        step(:run) { |_s| update(:x) { 1 } }
        step(:finish) { |_s| update(:x) { 2 } }
      end
      invariant(:reference) { |s| s.worker[1].done || s.worker[0].pc == :take || !s.aborter[0].crashed }
      invariant(:all) { |s| s.worker.all? { |w, i| implies(w.pc == :take, s.x != i) } }
      invariant(:any) { |s| s.worker.any? { |w| w.holding && !w.done } }
      invariant(:count) { |s| s.worker.count { |w| w.holding } <= 1 }
      invariant(:nested) { |s| s.worker.all? { |w| s.worker.count { |v| v.holding == w.holding } >= 1 } }
    end
  end

  def test_process_state_is_verified_for_any_instance_count
    [2, 3].each do |count|
      checks = processes(count).ast_checks
      assert_equal %w[all any count nested reference].to_h { |name| [name, "verified"] }, checks.select { |key, _| key.is_a?(String) }.sort.to_h, count
    end
    # インスタンスが1つのときは worker[1] を参照できない。
    error = assert_raises(Fmspec::BuildError) { processes(1) }
    assert_match(/the instance index of process worker must be in 0\.\.0: 1/, error.message)
  end

  def test_a_wrong_instance_is_detected
    tampers = {
      "インスタンスの取り違え" => ->(node) { node == { "var" => 1 } ? { "var" => 4 } : node },
      "番号の取り違え" => ->(node) { node.key?("ne") && node["ne"][1] == { "int" => 0 } ? { "ne" => [node["ne"][0], { "int" => 1 }] } : node },
      "all? と any?" => ->(node) { node.key?("all") && node["all"].length == 3 ? { "any" => node["all"] } : node },
      "本体の数" => ->(node) { node.key?("any") && node["any"].length == 3 ? { "any" => node["any"].first(2) } : node }
    }
    tampers.each do |what, tamper|
      assert_raises(Fmspec::InternalError, what) { with_converter(tamper) { processes } }
    end
  end

  # 型によってIRが変わる構文は、候補のどれかに対応すればよいと定めている。型の合わない候補を選んだ変換は、
  # 対応の検査は通るが、モデルの読み込みで型の誤りとして拒否される（黙った誤りにはならない）。
  def test_an_ill_typed_candidate_is_rejected_when_the_model_is_loaded
    list_as_map = ->(node) { node.key?("at") ? { "get" => node["at"] } : node }
    built = with_converter(list_as_map) do
      Fmspec.define(:typed) do
        state :l, list_of(int(0..2), max: 2), initial: [1]
        invariant(:i) { |s| s.l[0] <= 2 }
      end
    end
    assert_equal({ "i" => "verified" }, built.ast_checks)
    assert_raises(Fmspec::InvalidModelError) { built.check }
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

  # 終端条件。定数は値を埋め込まず、名前で参照する。
  def test_terminal_ast_is_verified
    ast = model { terminal { |s| s.n == const(:limit) || s.c == :green } }
    assert_equal({ terminal: "verified" }, ast.ast_checks)
    green = { "enum" => { "type" => "color", "variant" => "green" } }
    assert_equal({ "any" => [{ "eq" => [{ "var" => 0 }, { "const" => "limit" }] }, { "eq" => [{ "var" => 2 }, green] }] },
                 ast.to_ir["terminal"])
  end

  def test_a_wrong_terminal_is_detected
    error = assert_raises(Fmspec::InternalError) do
      with_converter(->(node) { node.key?("any") ? { "all" => node["any"] } : node }) do
        model { terminal { |s| s.n == 3 || s.on } }
      end
    end
    assert_match(/terminal condition: the IR built from the syntax tree does not correspond to the syntax tree \(a bug in the invariant converter\)/, error.message)
  end

  # 初期条件。有界応答性は、初期条件をモニタの初期条件との all で包む。
  def initials(monitors: 0)
    Fmspec.define(:initials) do
      state :n, int(0..3), initial_in: 0..3
      state :on, bool, initial_in: [false, true]
      initially { |s| s.n < 2 && (s.on || s.n == 0) }
      action(:step) { |s| update(:n) { s.n < 3 ? s.n + 1 : 0 } }
      monitors.times do |i|
        responds(:"done#{i}", within: 3) do
          trigger { |s| s.on }
          response { |s| s.n == 3 }
        end
      end
    end
  end

  def test_initially_ast_is_verified_and_matches_the_expected_ir
    expected = fixture(:initials)
    [0, 1, 2].each do |monitors|
      ast = initials(monitors: monitors)
      assert_equal "verified", ast.ast_checks[:initial], monitors
      assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
      assert_equal expected.fetch(monitors.to_s), without_source(ast, "actions", "initial_constraint"), monitors
    end
  end

  # 中核は、記録の wrapped の数だけ、初期条件の all の1つ目をたどった式と照らす。
  def test_a_wrong_initially_is_detected
    error = assert_raises(Fmspec::InternalError) do
      with_converter(->(node) { node.key?("lt") ? { "le" => node["lt"] } : node }) { initials }
    end
    assert_match(/initial condition: the IR built from the syntax tree does not correspond to the syntax tree \(a bug in the invariant converter\)/, error.message)

    original = Fmspec::Native.method(:check_invariant_ast)
    { "少ない" => 0, "多い" => 2 }.each do |what, wrapped|
      Fmspec::Native.define_singleton_method(:check_invariant_ast) do |document, ir|
        records = JSON.parse(document)
        records["declarations"].each { |d| d["wrapped"] = wrapped if d["kind"] == "initial" }
        original.(JSON.generate(records), ir)
      end
      assert_raises(Fmspec::InternalError, what) { initials(monitors: 1) }
    end
  ensure
    Fmspec::Native.define_singleton_method(:check_invariant_ast, original) if original
  end

  def test_initially_ast_is_declared_once_with_a_direct_block
    assert_raises(Fmspec::BuildError) { model { initially(:x) { |s| s.on } } }
    error = assert_raises(Fmspec::BuildError) do
      model do
        initially { |s| s.on }
        initially { |s| s.on }
      end
    end
    assert_match(/only one initially is allowed/, error.message)
  end

  # 公開引数の動的ドメイン。ブロックの2つ目以降の引数は、前の公開引数を指す。
  def domains
    Fmspec.define(:domains) do
      item = enum(:item, :a, :b, :c)
      state :items, set_of(item), initial: Set[:a, :b]
      state :seen, set_of(item), initial: Set[]
      extra = :c
      action :swap, out: domain { |s| s.items }, inn: domain { |s, out| s.seen.add(out).add(extra) } do |s, out, inn|
        update(:items) { s.items.delete(out) }
        update(:seen) { s.seen.add(inn) }
      end
    end
  end

  def test_domain_ast_is_verified_and_matches_the_expected_ir
    ast = domains
    assert_equal({ [:domain, "swap", 0] => "verified", [:domain, "swap", 1] => "verified",
                   [:update, "swap", "items"] => "verified", [:update, "swap", "seen"] => "verified" }, ast.ast_checks)
    assert_equal fixture(:domains), actions_of(ast)
  end

  # 中核は、記録の番号の公開引数のドメインと照らし、ブロックの2つ目以降の引数を前の公開引数の参照と照らす。
  def test_a_wrong_domain_is_detected
    original = Fmspec::Native.method(:check_invariant_ast)
    # IRの側のドメインで、前の公開引数の参照を状態変数の参照にする。
    Fmspec::Native.define_singleton_method(:check_invariant_ast) do |document, ir|
      original.(document, ir.sub('{"param":0}', '{"var":0}'))
    end
    error = assert_raises(Fmspec::InternalError) { domains }
    assert_match(/domain of parameter 1 of action swap: the IR built from the syntax tree does not correspond to the syntax tree \(a bug in the invariant converter\)/, error.message)

    tampers = {
      "番号" => [->(d) { d.merge("index" => 1 - d["index"]) }, :mismatch],
      "範囲外の番号" => [->(d) { d.merge("index" => 2) }, :mismatch],
      "引数の数" => [->(d) { d["index"].zero? ? d.merge("block" => { "block" => d["block"]["block"].merge("parameters" => %w[s x]) }) : d }, :unsupported]
    }
    tampers.each do |what, (tamper, outcome)|
      Fmspec::Native.define_singleton_method(:check_invariant_ast) do |document, ir|
        records = JSON.parse(document)
        records["declarations"] = records["declarations"].map { |d| d["kind"] == "domain" ? tamper.(d) : d }
        original.(JSON.generate(records), ir)
      end
      if outcome == :mismatch
        assert_raises(Fmspec::InternalError, what) { domains }.then { |e| assert_match(/does not correspond to the syntax tree/, e.message) }
      else
        assert_raises(Fmspec::InternalError, what) { domains }.then { |e| assert_match(/construct without a defined correspondence/, e.message) }
      end
    end
  ensure
    Fmspec::Native.define_singleton_method(:check_invariant_ast, original) if original
  end

  def test_domain_ast_errors_are_reported
    cases = {
      /the block of a domain takes the state and the earlier parameters \(e\.g\. \|s\| or \|s, a\|\)/ => lambda do
        Fmspec.define(:domains) do
          state :items, set_of(int(0..2)), initial: Set[0]
          action(:drop, x: domain { |s, y| s.items }) { |s, x| update(:items) { s.items.delete(x) } }
        end
      end,
      /parameter x of action drop: the domain must be a set_of or list_of expression \(got int\)/ => lambda do
        Fmspec.define(:domains) do
          state :n, int(0..2), initial: 0
          action(:drop, x: domain { |s| s.n }) { |_s, x| update(:n) { x } }
        end
      end,
      /domain takes no arguments/ => lambda do
        Fmspec.define(:domains) do
          state :items, set_of(int(0..2)), initial: Set[0]
          action(:drop, x: domain(:x) { |s| s.items }) { |s, x| update(:items) { s.items.delete(x) } }
        end
      end,
      /the block is not attached directly to domain \(it is attached to proc\)\. Attach the block directly to the declaration method\. A separately built Proc passed with &, send, an alias, or a wrapper method cannot be used/ => lambda do
        Fmspec.define(:domains) do
          state :items, set_of(int(0..2)), initial: Set[0]
          body = proc { |s| s.items }
          action(:drop, x: domain(&body)) { |s, x| update(:items) { s.items.delete(x) } }
        end
      end
    }
    cases.each do |pattern, run|
      error = assert_raises(Fmspec::BuildError, pattern.source) { run.call }
      assert_match pattern, error.message
    end
  end

  # クラッシュの遷移。guard は、クラッシュの位置（と回数の上限）の条件と、on_crash の guard の連言になる。
  def crashes(mode)
    Fmspec.define(:crashes) do
      state :queue, int(0..3), initial: 2
      state :faults, int(0..2), initial: 0
      options = mode == :retries ? { crash: :restart, retries: 1 } : { crash: mode }
      process :worker, count: 2, **options do |id|
        local :holding, bool, initial: false
        step(:fetch) do |s|
          guard { s.queue > 0 }
          update(:queue) { s.queue - 1 }
          update(:holding) { true }
        end
        step(:ack) do |_s|
          update(:holding) { false }
          goto :fetch
        end
        on_crash do |s|
          guard { s.faults < 2 }
          guard { s.queue < 3 || id == 0 }
          update(:queue) { s.holding ? s.queue + 1 : s.queue }
          update(:faults) { s.faults + 1 }
        end
      end
    end
  end

  def test_on_crash_blocks_are_verified_and_match_the_expected_ir
    expected = fixture(:crashes)
    %i[abort restart retries].each do |mode|
      ast = crashes(mode)
      assert_equal 6, ast.ast_checks.count { |key, _| key[1].end_with?(".crash") }, mode
      assert(ast.ast_checks.values.all?("verified"), "#{mode}: #{ast.ast_checks}")
      assert_equal expected.fetch(mode.to_s), actions_of(ast), mode
    end
  end

  # 中核は、記録の "prefix" の数の後ろの要素を、on_crash の guard と照らす。
  def test_a_wrong_crash_guard_is_detected
    original = Fmspec::Native.method(:check_invariant_ast)
    [[:restart, 1], [:abort, 2], [:retries, 0]].each do |mode, prefix|
      Fmspec::Native.define_singleton_method(:check_invariant_ast) do |document, ir|
        records = JSON.parse(document)
        records["declarations"].each { |d| d["prefix"] = prefix if d.key?("prefix") }
        original.(JSON.generate(records), ir)
      end
      assert_raises(Fmspec::InternalError, mode.to_s) { crashes(mode) }
    end
  ensure
    Fmspec::Native.define_singleton_method(:check_invariant_ast, original) if original
  end

  # 有界応答性のトリガーと応答。モニタの初期条件は、宣言した順に、それまでの初期条件と all でまとめられる。
  def monitors(initially: false)
    Fmspec.define(:monitors) do
      state :n, int(0..3), initial_in: 0..3
      state :on, bool, initial_in: [false, true]
      initially { |s| s.n < 3 } if initially
      action :step do |s|
        update(:n) { s.n < 3 ? s.n + 1 : 0 }
        update(:on) { !s.on }
      end
      responds(:first, within: 3) do
        trigger { |s| s.on && s.n > 0 }
        response { |s| s.n == 3 }
      end
      responds(:second, within: 3) do
        trigger(:step) { |s| s.n > 1 }
        response(:step)
      end
    end
  end

  def test_trigger_and_response_ast_are_verified_and_match_the_expected_ir
    expected = fixture(:monitors)
    [false, true].each do |initially|
      ast = monitors(initially: initially)
      monitor_checks = ast.ast_checks.select { |key, _| key.is_a?(Array) && %i[trigger response].include?(key[0]) }
      assert_equal({ %i[trigger first] => "verified", %i[response first] => "verified", %i[trigger second] => "verified" },
                   monitor_checks.transform_keys { |kind, name| [kind, name.to_sym] })
      assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
      assert_equal expected.fetch(initially ? "with_initially" : "without_initially"),
                   without_source(ast, "actions", "initial_constraint", "invariants")
    end
  end

  # 中核は、記録の深さと leaf で指したモニタの初期条件の、状態変数が `名前.elapsed` であることを確かめて照らす。
  def test_a_wrong_trigger_or_response_is_detected
    original = Fmspec::Native.method(:check_invariant_ast)
    tampers = {
      "深さ" => ->(d) { d.merge("depth" => 1 - d["depth"]) },
      "leaf" => ->(d) { d.merge("leaf" => !d["leaf"]) },
      "名前" => ->(d) { d.merge("name" => d["name"] == "first" ? "second" : "first") },
      "種類" => ->(d) { d["name"] == "first" ? d.merge("kind" => d["kind"] == "trigger" ? "response" : "trigger") : d }
    }
    tampers.each do |what, tamper|
      Fmspec::Native.define_singleton_method(:check_invariant_ast) do |document, ir|
        records = JSON.parse(document)
        records["declarations"] = records["declarations"].map { |d| %w[trigger response].include?(d["kind"]) ? tamper.(d) : d }
        original.(JSON.generate(records), ir)
      end
      assert_raises(Fmspec::InternalError, what) { monitors }
    end
  ensure
    Fmspec::Native.define_singleton_method(:check_invariant_ast, original) if original
  end

  def test_trigger_ast_errors_are_reported
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.define(:monitors) do
        state :on, bool, initial: false
        action(:step) { |s| update(:on) { !s.on } }
        responds(:first, within: 3) do
          trigger
          response(:step)
        end
      end
    end
    assert_match(/bounded response first: trigger takes action names or a block/, error.message)
  end

  # 移行。advance の guard は段階の条件との連言で、holds は段階の条件を前提にした含意になる。
  def migrations
    Fmspec.define(:migrations) do
      state :old_name, int(0..2), initial: 1
      state :new_name, int(0..2), initial: 0
      state :unmigrated, int(0..1), initial: 1
      action :backfill do |s|
        guard { s.unmigrated > 0 }
        update(:new_name) { s.old_name }
        update(:unmigrated) { 0 }
      end
      migration :rename, phases: %i[initial dual_write backfilled contracted] do
        advance(:backfilled) do |s|
          guard { s.unmigrated == 0 }
          update(:new_name) { s.old_name }
        end
        holds(:copied, during: %i[backfilled contracted]) { |s| s.new_name == s.old_name }
      end
    end
  end

  def test_migration_blocks_are_verified_and_match_the_expected_ir
    ast = migrations
    assert_equal({ [:guard, "backfill"] => "verified", [:update, "backfill", "new_name"] => "verified",
                   [:update, "backfill", "unmigrated"] => "verified",
                   [:guard, "rename.backfilled"] => "verified", [:update, "rename.backfilled", "new_name"] => "verified",
                   "rename.copied" => "verified" }, ast.ast_checks)
    assert_equal fixture(:migrations), without_source(ast, "actions", "invariants")
  end

  def test_a_wrong_migration_block_is_detected
    error = assert_raises(Fmspec::InternalError) do
      with_converter(->(node) { node.key?("eq") && node["eq"][0] == { "var" => 1 } ? { "ne" => node["eq"] } : node }) { migrations }
    end
    assert_match(/invariant rename\.copied: the IR built from the syntax tree does not correspond to the syntax tree \(a bug in the invariant converter\)/, error.message)

    original = Fmspec::Native.method(:check_invariant_ast)
    Fmspec::Native.define_singleton_method(:check_invariant_ast) do |document, ir|
      records = JSON.parse(document)
      records["declarations"].each { |d| d.delete("prefix") }
      original.(JSON.generate(records), ir)
    end
    error = assert_raises(Fmspec::InternalError) { migrations }
    assert_match(/guard of action rename\.backfilled: the IR built from the syntax tree does not correspond to the syntax tree \(a bug in the invariant converter\)/, error.message)
  ensure
    Fmspec::Native.define_singleton_method(:check_invariant_ast, original) if original
  end

  # 移行の段階の参照。phase は段階の状態変数、during は書いた段階との比較の any、reached は段階の列のその段階から
  # 後の段階との比較の any になる。
  def phases
    Fmspec.define(:phases) do
      state :x, int(0..1), initial: 0
      migration :flag, phases: %i[off half on] do
        holds(:only_when_on, during: %i[on]) { |s| implies(s.x == 1, s.flag.phase == :on) }
      end
      action(:set) do |s|
        guard { s.flag.reached(:half) && s.x == 0 }
        update(:x) { s.flag.during(:on, :half) ? 1 : 0 }
      end
      invariant(:settled) { |s| implies(s.x == 1, s.flag.reached(:half)) }
    end
  end

  def test_phases_are_verified_and_match_the_expected_ir
    ast = phases
    assert_equal 4, ast.ast_checks.size
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    assert_equal fixture(:phases), without_source(ast, "actions", "invariants")
  end

  def test_a_wrong_phase_is_detected
    # reached が段階の列の最後の段階を落とすと、検出する。
    reached = Fmspec::Migration::Ref.instance_method(:reached)
    Fmspec::Migration::Ref.define_method(:reached) { |p| during(p) }
    assert_raises(Fmspec::InternalError) { phases }
    Fmspec::Migration::Ref.define_method(:reached, reached)
    # 記録の段階の列の順を変えると、IRの列挙型と合わないので検出する。
    original = Fmspec::Native.method(:check_invariant_ast)
    Fmspec::Native.define_singleton_method(:check_invariant_ast) do |document, ir|
      records = JSON.parse(document)
      records["declarations"].each { |d| d["phases"]&.each { |p| p["variants"] = p["variants"].reverse } }
      original.(JSON.generate(records), ir)
    end
    assert_raises(Fmspec::InternalError) { phases }
    # 記録から段階の列を除くと、段階の参照を確かめられない。
    Fmspec::Native.define_singleton_method(:check_invariant_ast) do |document, ir|
      records = JSON.parse(document)
      records["declarations"].each { |d| d.delete("phases") }
      original.(JSON.generate(records), ir)
    end
    assert_raises(Fmspec::InternalError) { phases }
  ensure
    Fmspec::Migration::Ref.define_method(:reached, reached) if reached
    Fmspec::Native.define_singleton_method(:check_invariant_ast, original) if original
  end

  def test_phase_errors_are_reported
    usage = /the phase of migration flag is referenced as flag\.phase, flag\.during\(:phase, \.\.\.\) or flag\.reached\(:phase\)/
    cases = {
      "移行そのもの" => [usage, "s.flag == :on"],
      "知らない書き方" => [usage, "s.flag.phases == :on"],
      "reached の引数が2つ" => [usage, "s.flag.reached(:half, :on)"],
      "during の引数がない" => [usage, "s.flag.during"],
      "シンボルでない引数" => [usage, "s.flag.during(s.x)"],
      "ない段階" => [/migration flag has no phase nope/, "s.flag.reached(:nope)"]
    }
    cases.each do |what, (message, body)|
      source = <<~RUBY
        Fmspec.define(:phase_errors) do
          state :x, int(0..1), initial: 0
          migration :flag, phases: %i[off half on]
          invariant(:i) { |s| #{body} }
        end
      RUBY
      Dir.mktmpdir do |directory|
        path = File.join(directory, "phase_errors.rb")
        File.write(path, source)
        error = assert_raises(Fmspec::BuildError, what) { load path }
        assert_match message, error.message, what
      end
    end
  end

  # 合成のブロックの不変条件、終端条件、初期条件。s.接頭辞.名前 は合成したIRの状態変数 接頭辞.名前 になる。
  # 合成の初期条件は、合成のブロックの初期条件と、部品のモデルの初期条件との all である。
  def shop
    stock = Fmspec.define(:stock) do
      state :reserved, int(0..3), initial: 0
      action(:reserve) do |s|
        guard { s.reserved < 3 }
        update(:reserved) { s.reserved + 1 }
      end
      initially { |s| s.reserved == 0 }
    end
    payment = Fmspec.define(:payment) do
      state :charged, int(0..3), initial: 0
      action(:charge) do |s|
        guard { s.charged < 3 }
        update(:charged) { s.charged + 1 }
      end
    end
    Fmspec.compose(:shop, stock: stock, payment: payment) do
      sync :buy, stock: :reserve, payment: :charge
      invariant(:charged_for_reserved) { |s| s.payment.charged == s.stock.reserved }
      terminal { |s| s.stock.reserved == 3 }
      initially { |s| s.payment.charged <= s.stock.reserved }
    end
  end

  def test_compose_blocks_are_verified_and_match_the_expected_ir
    ast = shop
    assert_equal({ "charged_for_reserved" => "verified", terminal: "verified", initial: "verified" }, ast.ast_checks)
    assert_equal fixture(:shop), without_source(ast, "invariants", "terminal", "initial_constraint")
    assert ast.check.verified?
  end

  def test_a_wrong_compose_block_is_detected
    # 部品の状態変数を取り違えると、検出する。
    tamper = ->(node) { node == { "var" => 0 } ? { "var" => 1 } : node }
    error = assert_raises(Fmspec::InternalError) { with_converter(tamper) { shop } }
    assert_match(/initial condition: the IR built from the syntax tree does not correspond to the syntax tree \(a bug in the invariant converter\)/, error.message)
    # 記録の wrapped を変えると、合成の初期条件の形と合わないので検出する。
    original = Fmspec::Native.method(:check_invariant_ast)
    Fmspec::Native.define_singleton_method(:check_invariant_ast) do |document, ir|
      records = JSON.parse(document)
      records["declarations"].each { |d| d["wrapped"] = 0 if d.key?("wrapped") }
      original.(JSON.generate(records), ir)
    end
    error = assert_raises(Fmspec::InternalError) { shop }
    assert_match(/initial condition: the IR built from the syntax tree does not correspond to the syntax tree \(a bug in the invariant converter\)/, error.message)
  ensure
    Fmspec::Native.define_singleton_method(:check_invariant_ast, original) if original
  end

  def test_compose_errors_are_reported
    cases = {
      "接頭辞だけ" => [/the state of a composed model is referenced as stock\.name/, "s.stock == 0"],
      "ない状態変数" => [/undefined state variable: stock\.nope/, "s.stock.nope == 0"],
      "引数付き" => [/the state of a composed model, stock\.reserved, takes neither arguments nor a block/, "s.stock.reserved(1) == 0"],
      "ないモデル" => [/the state of a composed model is referenced as prefix\.name: nope/, "s.nope == 0"]
    }
    cases.each do |what, (message, body)|
      source = <<~RUBY
        part = Fmspec.define(:part) { state :reserved, int(0..3), initial: 0 }
        Fmspec.compose(:errors, stock: part) { invariant(:i) { |s| #{body} } }
      RUBY
      Dir.mktmpdir do |directory|
        path = File.join(directory, "compose_errors.rb")
        File.write(path, source)
        error = assert_raises(Fmspec::BuildError, what) { load path }
        assert_match message, error.message, what
      end
    end
  end

  # 型を範囲にする量化と、単項のマイナス。int の範囲の両端には、構築時の整数の値も書ける。
  def typed_quantifiers
    top = 1
    size = 3
    Fmspec.define(:typed_quantifiers) do
      enum(:color, :red, :green)
      state :x, int(-1..1), initial: 0
      action(:flip) { |s| update(:x) { -s.x } }
      invariant(:ints) { |s| exists(int(-1..top)) { |i| i == s.x && -i >= -1 } }
      invariant(:bools) { |s| forall(bool) { |b| b || !b } }
      invariant(:options) { |_s| forall(option(:color)) { |o| o.none? || o.some? } && exists(option(int(0..1))) { |o| o.none? } }
      invariant(:below) { |_s| forall(int(0...size)) { |i| i < size } }
    end
  end

  def test_typed_quantifiers_are_verified
    model = typed_quantifiers
    assert(model.ast_checks.values.all?("verified"), model.ast_checks.inspect)
    ir = model.to_ir
    assert_equal({ "int" => { "min" => -1, "max" => 1 } }, ir["invariants"][0]["expr"]["exists"]["type"])
    assert_equal({ "sub" => [{ "int" => 0 }, { "var" => 0 }] }, ir["actions"][0]["updates"][0]["expr"])
    assert_equal({ "int" => { "min" => 0, "max" => 2 } }, ir["invariants"][3]["expr"]["forall"]["type"])
    assert_equal :verified, model.check.status
  end

  def test_a_wrong_typed_quantifier_is_detected
    tampers = {
      "int の上限" => ->(node) { node == { "int" => { "min" => -1, "max" => 1 } } ? { "int" => { "min" => -1, "max" => 0 } } : node },
      "... の終わりを含める" => ->(node) { node == { "int" => { "min" => 0, "max" => 2 } } ? { "int" => { "min" => 0, "max" => 3 } } : node },
      "bool を enum に" => ->(node) { node == { "bool" => {} } ? { "enum" => "color" } : node },
      "option の中" => ->(node) { node == { "option" => { "enum" => "color" } } ? { "option" => { "bool" => {} } } : node },
      "型を in に" => ->(node) { node.key?("type") && node["type"] == { "bool" => {} } ? node.except("type").merge("in" => { "bool" => true }) : node },
      "マイナスを 1 から" => ->(node) { node.key?("sub") && node["sub"][0] == { "int" => 0 } ? { "sub" => [{ "int" => 1 }, node["sub"][1]] } : node }
    }
    tampers.each do |what, tamper|
      assert_raises(Fmspec::InternalError, what) { with_converter(tamper) { typed_quantifiers } }
    end
  end

  def test_typed_quantifier_errors_are_reported
    cases = {
      "端のない範囲" => [/write an int range as low\.\.high or low\.\.\.end/, "forall(int(0..)) { |i| i >= 0 }"],
      "空の範囲" => [/int range: invalid integer range: 0\.\.\.0/, "forall(int(0...0)) { |i| i >= 0 }"],
      "64ビットの外の終わり" => [/int range: an integer range must fit in a signed 64\-bit integer: 0\.\.\.9223372036854775808/,
                                "forall(int(0...9_223_372_036_854_775_808)) { |i| i >= 0 }"],
      "式の端" => [/write both ends of an int range as integer literals, process block parameters, or integer build\-time values/,
                   "forall(int(0..s.x)) { |i| i >= 0 }"],
      "逆の範囲" => [/int range: invalid integer range: 2\.\.0/, "forall(int(2..0)) { |i| i >= 0 }"],
      "option の入れ子" => [/option cannot contain option/, "forall(option(option(bool))) { |o| o.none? }"],
      "bool の引数" => [/bool takes 0 argument\(s\) \(got 1\)/, "forall(bool(1)) { |b| b }"]
    }
    cases.each do |what, (message, body)|
      source = <<~SOURCE
        Fmspec.define(:typed_errors) do
          state :x, int(0..1), initial: 0
          invariant(:i) { |s| #{body} }
        end
      SOURCE
      Dir.mktmpdir do |directory|
        path = File.join(directory, "typed_errors.rb")
        File.write(path, source)
        error = assert_raises(Fmspec::BuildError, what) { load path }
        assert_match message, error.message, what
      end
    end
    source = "Fmspec.define(:typed_errors) { define(:int) { |x| x } }\n"
    Dir.mktmpdir do |directory|
      path = File.join(directory, "typed_errors.rb")
      File.write(path, source)
      assert_match(/int is a type name, so it cannot be a definition name/, assert_raises(Fmspec::BuildError) { load path }.message)
    end
  end

  # 内部選択の動的ドメイン。ブロックは、操作のブロックの引数と、それより前の内部選択を参照する。
  def choices
    Fmspec.define(:choices) do
      item = enum(:item, :a, :b, :c)
      state :items, set_of(item), initial: Set[:a, :b]
      state :seen, set_of(item), initial: Set[]
      action :swap do |s|
        x = choose(domain { s.items })
        y = choose(domain { s.seen.add(x) })
        update(:items) { s.items.delete(x) }
        update(:seen) { s.seen.add(y) }
      end
      process :worker, count: 2 do |id|
        step(:pick) do |s|
          z = choose(domain { id == 0 ? s.items : s.seen })
          update(:seen) { s.seen.add(z) }
        end
      end
    end
  end

  def test_choice_domains_are_verified_and_match_the_expected_ir
    ast = choices
    assert_equal 8, ast.ast_checks.length
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    assert_equal fixture(:choices), actions_of(ast)
  end

  def test_a_wrong_choice_domain_is_detected
    original = Fmspec::Native.method(:check_invariant_ast)
    Fmspec::Native.define_singleton_method(:check_invariant_ast) do |document, ir|
      records = JSON.parse(document)
      records["declarations"].each { |d| d["index"] = 1 - d["index"] if d["kind"] == "choice" && d["name"] == "swap" }
      original.(JSON.generate(records), ir)
    end
    error = assert_raises(Fmspec::InternalError) { choices }
    assert_match(/domain of choice 0 of action swap: the IR built from the syntax tree does not correspond to the syntax tree \(a bug in the invariant converter\)/, error.message)
  ensure
    Fmspec::Native.define_singleton_method(:check_invariant_ast, original) if original
  end

  def test_choice_domain_ast_errors_are_reported
    cases = {
      /domain takes no arguments/ => lambda do
        Fmspec.define(:choices) do
          state :items, set_of(int(0..2)), initial: Set[0]
          action :drop do |s|
            x = choose(domain(:x) { s.items })
            update(:items) { s.items.delete(x) }
          end
        end
      end,
      /choice x of action drop: the domain must be a set_of or list_of expression \(got int\)/ => lambda do
        Fmspec.define(:choices) do
          state :n, int(0..2), initial: 0
          action :drop do |s|
            x = choose(domain { s.n })
            update(:n) { x }
          end
        end
      end
    }
    cases.each do |pattern, run|
      error = assert_raises(Fmspec::BuildError, pattern.source) { run.call }
      assert_match pattern, error.message
    end
  end

  def test_terminal_ast_is_declared_once_with_a_direct_block
    assert_raises(Fmspec::BuildError) { model { terminal(:x) { |s| s.on } } }
    error = assert_raises(Fmspec::BuildError) do
      model do
        terminal { |s| s.on }
        terminal { |s| s.on }
      end
    end
    assert_match(/only one terminal is allowed/, error.message)
    body = proc { |s| s.on }
    assert_raises(Fmspec::BuildError) { model { terminal(&body) } }
  end

  # 操作の guard。操作のブロックの引数と、内部選択を同じ名前で代入した局所変数を参照する。
  def shop_ast
    Fmspec.define(:shop) do
      state :sold, int(0..4), initial: 0
      state :open, bool, initial: true
      action :purchase, quantity: 1..2, gift: bool do |s, quantity, gift|
        allowed = choose(bool)
        guard { s.sold + quantity <= 4 && (gift || allowed) }
        guard { s.open }
        update(:sold) { s.sold + quantity }
      end
    end
  end

  def test_guard_ast_is_verified_and_matches_the_expected_ir
    ast = shop_ast
    assert_equal({ [:guard, "purchase"] => "verified", [:update, "purchase", "sold"] => "verified" }, ast.ast_checks)
    assert_equal fixture(:guards), actions_of(ast)
  end

  def test_a_wrong_guard_is_detected
    tampers = {
      "公開引数" => ->(node) { node == { "param" => 0 } ? { "param" => 1 } : node },
      "内部選択" => ->(node) { node == { "choice" => 0 } ? { "param" => 1 } : node },
      "状態" => ->(node) { node == { "var" => 1 } ? { "var" => 0 } : node }
    }
    tampers.each do |what, tamper|
      error = assert_raises(Fmspec::InternalError, what) { with_converter_value(tamper) { shop_ast } }
      assert_match(/guard/, error.message, what)
    end
  end

  def test_guard_ast_is_written_directly_in_the_action_block
    assert_raises(Fmspec::BuildError) do
      Fmspec.define(:nested) do
        state :open, bool, initial: true
        action :close do |s|
          [1].each { guard { s.open } }
          update(:open) { false }
        end
      end
    end
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.define(:reassigned) do
        state :sold, int(0..4), initial: 0
        action :purchase, quantity: 1..2 do |s, quantity|
          quantity += 0
          guard { s.sold + quantity <= 4 }
          update(:sold) { s.sold + quantity }
        end
      end
    end
    assert_match(/quantity/, error.message)
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.define(:local) do
        state :sold, int(0..4), initial: 0
        action :purchase do |s|
          limit = s.sold + 1
          guard { limit <= 4 }
          update(:sold) { s.sold + 1 }
        end
      end
    end
    # 操作のブロックの引数は、式ブロックの外では値を持たない。
    assert_match(/the state of action purchase has no value \(called sold\)\. Use it only inside an expression block such as guard \{ \.\.\. \}\. To name a value and reuse it, use `name = expr \{ \.\.\. \}` inside an action, or `define` for the whole spec/, error.message)
  end

  # 更新式、出力、受理条件。受理と拒否の枝の update と returns は、accept_if の条件式と合わせて ite に対応する。
  def store(&body)
    Fmspec.define(:store) do
      state :sold, int(0..4), initial: 0
      state :phase, enum(:phase, :open, :closed), initial: :open
      state :rejected, int(0..9), initial: 0
      instance_exec(&body)
    end
  end

  def store_ast
    store do
      action :purchase, quantity: 1..2 do |s, quantity|
        allowed = choose(bool)
        accept_if { s.sold + quantity <= 4 && allowed }
        on_accept do
          update(:sold) { s.sold + quantity }
          returns { true }
        end
        on_reject do
          update(:rejected) { s.rejected < 9 ? s.rejected + 1 : s.rejected }
          returns { false }
        end
      end
      action :close do |s|
        update(:phase) { :closed }
        returns(int(0..4)) { s.sold }
      end
    end
  end

  def test_updates_and_outputs_are_verified_and_match_the_expected_ir
    ast = store_ast
    expected = {
      [:update, "purchase", "sold"] => "verified", [:update, "purchase", "rejected"] => "verified",
      [:output, "purchase"] => "verified", [:update, "close", "phase"] => "verified", [:output, "close"] => "verified"
    }
    assert_equal expected, ast.ast_checks
    assert_equal fixture(:store), actions_of(ast)
  end

  def test_a_wrong_update_or_output_is_detected
    tampers = {
      "公開引数" => ->(node) { node == { "param" => 0 } ? { "int" => 1 } : node },
      "出力" => ->(node) { node == { "bool" => true } ? { "bool" => false } : node },
      "ラベル" => ->(node) { node.dig("enum", "variant") == "closed" ? { "enum" => node["enum"].merge("variant" => "open") } : node }
    }
    tampers.each do |what, tamper|
      assert_raises(Fmspec::InternalError, what) { with_converter_value(tamper) { store_ast } }
    end
    # 受理と拒否の枝をまとめる処理（ActionBuilder#merge）の誤りも、対応しないので検出する。
    # ここでは、出力の ite の枝を入れ替える。
    original = Fmspec::ActionBuilder.instance_method(:merge)
    Fmspec::ActionBuilder.define_method(:merge) do
      updates, output = original.bind(self).call
      if output && output[0].node.key?("ite")
        condition, accept, reject = output[0].node["ite"]
        output = [Fmspec::Expr.new({ "ite" => [condition, reject, accept] }, output[0].kind), output[1]]
      end
      [updates, output]
    end
    assert_raises(Fmspec::InternalError) { store_ast }
  ensure
    Fmspec::ActionBuilder.define_method(:merge, original) if original
  end

  def test_update_ast_errors_are_reported
    cases = {
      /update takes a single symbol literal, the name of the state variable to update/ => lambda do
        store do
          action :x do |s|
            target = :sold
            update(target) { s.sold + 1 }
          end
        end
      end,
      /write update directly in the block of action, or the on_accept and on_reject blocks inside it \(it cannot be inside another block\)/ => lambda do
        store do
          action :x do |s|
            [1].each { update(:sold) { s.sold + 1 } }
          end
        end
      end
    }
    cases.each do |pattern, build|
      error = assert_raises(Fmspec::BuildError, pattern.source) { build.call }
      assert_match pattern, error.message
    end
  end

  # 遷移契約。ブロックの引数は遷移後の状態と出力で、遷移前の状態と引数は操作のブロックの名前で参照する。
  def counter_ast
    Fmspec.define(:counter) do
      state :sold, int(0..4), initial: 0
      action :purchase, quantity: 1..2 do |s, quantity|
        allowed = choose(bool)
        guard { s.sold + quantity <= 4 }
        update(:sold) { allowed ? s.sold + quantity : s.sold }
        returns(bool) { allowed }
        ensures(:grows) { |t, ok| t.sold >= s.sold && implies(ok, t.sold == s.sold + quantity) }
        ensures(:bounded) { |t| t.sold <= 4 || !allowed }
      end
    end
  end

  def test_contracts_are_verified_and_match_the_expected_ir
    ast = counter_ast
    contracts = ast.ast_checks.select { |key, _| key[0] == :contract }
    assert_equal({ [:contract, "grows"] => "verified", [:contract, "bounded"] => "verified" }, contracts)
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    assert_equal fixture(:counter), without_source(ast, "actions", "contracts")
    assert_equal :verified, ast.check.status
  end

  def test_a_wrong_contract_is_detected
    tampers = {
      "遷移後の状態" => ->(node) { node == { "next" => 0 } ? { "var" => 0 } : node },
      "出力" => ->(node) { node == { "output" => {} } ? { "choice" => 0 } : node },
      "内部選択" => ->(node) { node == { "choice" => 0 } ? { "output" => {} } : node }
    }
    tampers.each do |what, tamper|
      assert_raises(Fmspec::InternalError, what) { with_converter_value(tamper) { counter_ast } }
    end
  end

  def test_contract_blocks_take_the_next_state_and_the_output
    cases = {
      /the bound variable s clashes with an outer name\. Use another name/ => lambda do
        Fmspec.define(:shadow) do
          state :sold, int(0..4), initial: 0
          action(:purchase) { |s| ensures(:x) { |s| s.sold >= 0 } } # rubocop:disable Lint/ShadowingOuterLocalVariable
        end
      end,
      /the block takes the next state \(e\.g\. \|t\|\)/ => lambda do
        Fmspec.define(:no_output) do
          state :sold, int(0..4), initial: 0
          action(:purchase) { |_s| ensures(:x) { |t, _out| t.sold >= 0 } }
        end
      end,
      /t is the next state\. Use t\.name for a state variable and const\(:name\) for a constant/ => lambda do
        Fmspec.define(:bare) do
          state :sold, int(0..4), initial: 0
          action(:purchase) { |_s| ensures(:x) { |t| t == t } }
        end
      end,
      /action purchase: ensures takes a single transition contract name symbol/ => lambda do
        Fmspec.define(:named) do
          state :sold, int(0..4), initial: 0
          action(:purchase) { |_s| ensures("x") { |t| t.sold >= 0 } }
        end
      end
    }
    cases.each do |pattern, build|
      error = assert_raises(Fmspec::BuildError, pattern.source) { build.call }
      assert_match pattern, error.message
    end
  end

  # 変換器が作った式（guard の Expr）の IR の各節点に `tamper` を当てる。
  def with_converter_value(tamper)
    original = Compiler.instance_method(:convert_value)
    rewrite = lambda do |node|
      case node
      when Hash then tamper.(node.transform_values { |value| rewrite.(value) })
      when Array then node.map { |item| rewrite.(item) }
      else node
      end
    end
    Compiler.define_method(:convert_value) do |block, *rest|
      expr = original.bind(self).call(block, *rest)
      Fmspec::Expr.new(rewrite.(expr.node), expr.kind)
    end
    yield
  ensure
    Compiler.define_method(:convert_value, original)
  end

  # 構築時の値。式ブロックを作った時点の Ruby の局所変数を、リテラルとして埋め込み、宣言の記録に添える。
  def test_build_time_values_are_verified_and_match_the_expected_ir
    ast = Fmspec.define(:built) do
      color = enum(:color, :red, :green)
      state :n, int(0..5), initial: 0
      state :c, color, initial: :red
      ceiling = 3
      paint_to = :green
      enabled = true
      [[:inc, 1], [:add2, 2]].each do |label, step_by|
        action label do |s|
          guard { s.n + step_by <= ceiling }
          update(:n) { s.n + step_by }
        end
      end
      action :paint do |s|
        guard { enabled && s.c != paint_to }
        update(:c) { paint_to }
      end
      invariant(:bounded) { |s| s.n <= ceiling }
    end
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    assert_equal 7, ast.ast_checks.size
    # 期待するIRは、enabled && を書かずに作ったものなので、guard の all の分だけ違う。それ以外は一致する。
    ast_ir = without_source(ast, "actions", "invariants")
    paint = ast_ir["actions"].find { |act| act["name"] == "paint" }
    assert_equal({ "bool" => true }, paint["guard"]["all"][0])
    paint["guard"] = paint["guard"]["all"][1]
    assert_equal fixture(:build_time_values), ast_ir
  end

  # 構築時の値には、Ruby の定数と、要素がリテラルの Set も使える。
  BUILT_LIMIT = 3

  def built_sets
    Fmspec.define(:built_sets) do
      color = enum(:color, :red, :green, :blue)
      state :set, set_of(color), initial: Set[]
      state :n, int(0..5), initial: 0
      warm = Set[:red, :green]
      action :fill do |s|
        guard { s.n < BUILT_LIMIT }
        update(:set) { warm }
        update(:n) { s.n + 1 }
      end
      invariant(:warm) { |s| s.set == Set[] || s.set == warm }
    end
  end

  def test_constants_and_sets_are_build_time_values
    built = built_sets
    assert(built.ast_checks.values.all?("verified"), built.ast_checks.inspect)
    fill = built.to_ir["actions"].first
    assert_equal({ "lt" => [{ "var" => 1 }, { "int" => 3 }] }, fill["guard"])
    assert_equal(%w[red green], fill["updates"].find { |u| u["target"].zero? }["expr"]["set"]["items"].map { |i| i["enum"]["variant"] })
  end

  def test_a_wrong_set_or_constant_value_is_detected
    original = Fmspec::InvariantAST.method(:value_records)
    tampers = {
      "Set の要素" => ->(v) { v.key?("set") ? { "set" => v["set"].reverse } : v },
      "Set の要素の数" => ->(v) { v.key?("set") ? { "set" => v["set"].take(1) } : v },
      "定数の値" => ->(v) { v.key?("integer") ? { "integer" => 4 } : v }
    }
    tampers.each do |what, tamper|
      Fmspec::InvariantAST.define_singleton_method(:value_records) do |values|
        original.(values).map { |record| record.merge("value" => tamper.(record["value"])) }
      end
      assert_raises(Fmspec::InternalError, what) { built_sets }
    end
  ensure
    Fmspec::InvariantAST.define_singleton_method(:value_records, original) if original
  end

  # 式の定義（define）。本体からは前の定義を呼べ、本体の中に量化を書ける。
  def definitions
    Fmspec.define(:definitions) do
      node = enum(:node, :a, :b)
      state :inp, record(val: int(0..2), rdy: int(0..1), ack: int(0..1)), initial: { val: 0, rdy: 0, ack: 0 }
      state :owner, map_of(node, node), initial: { a: :a, b: :b }
      define(:ready) { |c| c[:rdy] == c[:ack] }
      define(:sent) { |c, m| { val: m, rdy: 1 - c[:rdy], ack: c[:ack] } }
      define(:owned) { |m, i| ready(m) && exists(:node) { |k| k == i } }
      action :send, msg: int(0..2) do |s, msg|
        guard { ready(s.inp) }
        update(:inp) { sent(s.inp, msg) }
      end
      action :take, i: node do |s, i|
        guard { owned(s.inp, s.owner[i]) }
        update(:owner) { s.owner.put(i, ready(s.inp) ? :a : :b) }
      end
      invariant(:sane) { |s| forall(:node) { |j| owned(s.inp, j) || !ready(s.inp) } }
    end
  end

  # 量化の束縛変数の名前は作り方で違うので、出現順の名前に付け替えて比べる。
  def test_definitions_are_verified_and_match_the_expected_ir
    built = definitions
    assert_equal 5, built.ast_checks.size
    assert(built.ast_checks.values.all?("verified"), built.ast_checks.inspect)
    canonical = lambda do |model|
      names = {}
      rename = lambda do |node|
        case node
        when Hash
          node.to_h do |key, value|
            value = names[value] ||= "q#{names.size}" if %w[name local].include?(key) && value.is_a?(String) && value.start_with?("_")
            [key, rename.(value)]
          end
        when Array then node.map { |item| rename.(item) }
        else node
        end
      end
      model.to_ir.slice("actions", "invariants").transform_values { |items| items.map { |item| rename.(item.except("source")) } }
    end
    assert_equal fixture(:definitions), canonical.(built)
  end

  # 中核は、定義の記録で展開した木をIRと照らす。定義の本体を書き換えれば対応せず、展開できない定義
  # （本体が閉じていない）なら、construct without a defined correspondenceとして扱う。
  def test_a_wrong_definition_is_detected
    original = Fmspec::InvariantAST::Definition.instance_method(:projection)
    tampers = {
      "本体のフィールド" => [->(d) { d["name"] == "ready" ? d.merge("body" => JSON.parse(JSON.generate(d["body"]).sub('"rdy"', '"val"'))) : d }, :mismatch],
      "引数の順" => [->(d) { d["name"] == "sent" ? d.merge("parameters" => d["parameters"].reverse) : d }, :mismatch],
      "引数の名前" => [->(d) { d["name"] == "ready" ? d.merge("parameters" => ["x"]) : d }, :unsupported]
    }
    tampers.each do |what, (tamper, outcome)|
      Fmspec::InvariantAST::Definition.define_method(:projection) { tamper.(original.bind(self).call) }
      if outcome == :mismatch
        assert_raises(Fmspec::InternalError, what) { definitions }.then { |e| assert_match(/does not correspond to the syntax tree/, e.message) }
      else
        assert_raises(Fmspec::InternalError, what) { definitions }.then { |e| assert_match(/construct without a defined correspondence/, e.message) }
      end
    end
  ensure
    Fmspec::InvariantAST::Definition.define_method(:projection, original)
  end

  STEP = 2

  # 展開する定義の本体は、構築時の値（ローカル変数と Ruby の定数）を読める。値は定義の位置で読む。
  # 呼び出しの位置に同じ名前のローカル変数があっても、定義の本体には届かず、引数は呼び出し側の値のままになる。
  def expanded_with_values
    Fmspec.define(:expanded) do
      state :n, int(0..9), initial: 0
      limit = 3
      define(:below) { |x| x < limit }
      define(:stepped) { |x| x + STEP }
      # 量化の範囲の端の構築時の値も、定義の記録の値になる。
      define(:upto) { |x| exists(int(0...limit)) { |i| x == i } }
      invariant(:small) { |s| upto(s.n) || s.n >= limit }
      [8].each do |limit| # rubocop:disable Lint/ShadowingOuterLocalVariable
        action :inc do |s|
          guard { below(limit) && below(s.n) }
          update(:n) { stepped(s.n) }
        end
      end
    end
  end

  def test_expanded_definitions_read_build_time_values_where_they_are_defined
    built = expanded_with_values
    assert_equal({ "small" => "verified", [:guard, "inc"] => "verified", [:update, "inc", "n"] => "verified" }, built.ast_checks)
    # int(0...limit) の limit は、定義の記録の値 3 になる。
    assert_equal({ "int" => { "min" => 0, "max" => 2 } }, built.to_ir["invariants"].first["expr"]["any"].first["exists"]["type"])
    action = built.to_ir["actions"].first
    assert_equal({ "all" => [{ "lt" => [{ "int" => 8 }, { "int" => 3 }] }, { "lt" => [{ "var" => 0 }, { "int" => 3 }] }] },
                 action["guard"])
    assert_equal({ "add" => [{ "var" => 0 }, { "int" => 2 }] }, action["updates"].first["expr"])
  end

  # 定義の記録の値を書き換えると、展開した木がIRと合わないので検出する。
  def test_a_wrong_definition_value_is_detected
    original = Fmspec::InvariantAST::Definition.instance_method(:projection)
    Fmspec::InvariantAST::Definition.define_method(:projection) do
      record = original.bind(self).call
      record.merge("values" => record["values"].map { |v| v.merge("value" => { "integer" => 4 }) })
    end
    assert_raises(Fmspec::InternalError) { expanded_with_values }
  ensure
    Fmspec::InvariantAST::Definition.define_method(:projection, original)
  end

  def test_a_wrong_build_time_value_is_detected
    built = lambda do
      Fmspec.define(:built) do
        state :n, int(0..5), initial: 0
        ceiling = 3
        action :inc do |s|
          guard { s.n < ceiling }
          update(:n) { s.n + 1 }
        end
        invariant(:bounded) { |s| s.n <= ceiling }
      end
    end
    assert_equal({ [:guard, "inc"] => "verified", [:update, "inc", "n"] => "verified", "bounded" => "verified" },
                 built.().ast_checks)
    # 記録の値だけを変えると、IRのリテラルと合わないので検出する。
    original = Fmspec::InvariantAST.method(:value_records)
    Fmspec::InvariantAST.define_singleton_method(:value_records) do |values|
      original.(values).map { |record| record.merge("value" => { "integer" => 4 }) }
    end
    assert_raises(Fmspec::InternalError) { built.() }
  ensure
    Fmspec::InvariantAST.define_singleton_method(:value_records, original) if original
  end

  # 構築時の値の nil（値のない Option）と、キーがシンボルで値がリテラルか nil の Hash（Record の値）。
  def records_and_nil
    Fmspec.define(:built) do
      kind = enum(:kind, :idle, :busy)
      state :item, record(op: kind, n: int(0..2), adr: option(int(0..2))), initial: { op: :idle, n: 0, adr: nil }
      state :last, option(int(0..2)), initial: 0
      idle = { op: :idle, adr: nil, n: 0 }
      nothing = nil
      action :reset do |s|
        guard { s.item != idle }
        update(:item) { idle }
        update(:last) { nothing }
      end
    end
  end

  def test_build_time_records_and_nil_are_verified_and_match_the_expected_ir
    built = records_and_nil
    assert(built.ast_checks.values.all?("verified"), built.ast_checks.inspect)
    assert_equal fixture(:records_and_nil), actions_of(built)

    # 記録の値だけを変えると、IRのリテラルと合わないので検出する。値は JSON の文字列にして書き換える
    # （Hash#inspect の書式は Ruby の版で違う）。
    original = Fmspec::InvariantAST.method(:value_records)
    tampers = {
      "フィールドのラベル" => ->(v) { v.sub('"idle"', '"busy"') },
      "フィールドの nil" => ->(v) { v.sub('{"nil":{}}]', '{"integer":1}]') },
      "フィールドの名前" => ->(v) { v.sub('{"symbol":"n"}', '{"symbol":"m"}') },
      "nil" => ->(v) { v == '{"nil":{}}' ? '{"integer":0}' : v }
    }
    tampers.each do |what, tamper|
      changed = false
      Fmspec::InvariantAST.define_singleton_method(:value_records) do |values|
        original.(values).map do |record|
          json = JSON.generate(record["value"])
          tampered = tamper.(json)
          changed ||= tampered != json
          record.merge("value" => JSON.parse(tampered))
        end
      end
      assert_raises(Fmspec::InternalError, what) { records_and_nil }
      assert changed, "#{what}: 書き換える箇所がありません"
    end
  ensure
    Fmspec::InvariantAST.define_singleton_method(:value_records, original) if original
  end

  def test_build_time_values_are_literals_assigned_once
    # 代入は、変数を宣言したスコープ全体で数える。Fmspec.define のブロックの外の代入も数える。
    outside = 1
    outside = 3
    # 代入は、宣言したスコープの文として書く。条件の中の代入は、実行されたとは限らない（実行されなければ nil になる）。
    skipped = :alice if false
    cases = {
      /local variable twice is assigned more than once, so its value cannot be embedded\. Assign it once/ => lambda do
        Fmspec.define(:built) do
          state :n, int(0..5), initial: 0
          twice = 1
          twice = 2
          invariant(:bounded) { |s| s.n <= twice }
        end
      end,
      /local variable outside is assigned more than once, so its value cannot be embedded\. Assign it once/ => lambda do
        Fmspec.define(:built) do
          state :n, int(0..5), initial: 0
          invariant(:bounded) { |s| s.n <= outside }
        end
      end,
      /The assignment to local variable skipped is inside a condition or a loop, or written with \|\|=, so it may not have run, so its value cannot be embedded\. Assign it as a statement of the scope that declares the variable \(block, method or file\), in the form name = value/ => lambda do
        Fmspec.define(:built) do
          state :holder, option(enum(:who, :alice, :bob)), initial: nil
          invariant(:held) { |s| s.holder == skipped }
        end
      end,
      /The assignment to local variable cached is inside a condition or a loop, or written with \|\|=, so it may not have run, so its value cannot be embedded\. Assign it as a statement of the scope that declares the variable \(block, method or file\), in the form name = value/ => lambda do
        Fmspec.define(:built) do
          state :n, int(0..5), initial: 0
          cached ||= 2
          invariant(:bounded) { |s| s.n <= cached }
        end
      end,
      /local variable declared has no assignment that decides its value, so it cannot be embedded\. Assign it exactly once, as a statement of the scope that declares the variable \(block, method or file\)/ => lambda do
        Fmspec.define(:built) do |; declared|
          state :n, int(0..5), initial: 0
          invariant(:bounded) { |s| s.n == declared }
        end
      end,
      /the value of local variable word \(String\) cannot be embedded\. Only integers, symbols, true, false, nil, Sets of those \(other than nil\), and Hashes with symbol keys and such values can be embedded/ => lambda do
        Fmspec.define(:built) do
          state :n, int(0..5), initial: 0
          word = "3"
          invariant(:bounded) { |s| s.n <= word }
        end
      end,
      /the value of local variable nested \(Hash\) cannot be embedded\. Only integers, symbols, true, false, nil, Sets of those \(other than nil\), and Hashes with symbol keys and such values can be embedded/ => lambda do
        Fmspec.define(:built) do
          state :r, record(a: record(b: int(0..2))), initial: { a: { b: 0 } }
          nested = { a: { b: 1 } }
          invariant(:bounded) { |s| s.r != nested }
        end
      end,
      /the value of local variable keyed \(Hash\) cannot be embedded\. Only integers, symbols, true, false, nil, Sets of those \(other than nil\), and Hashes with symbol keys and such values can be embedded/ => lambda do
        Fmspec.define(:built) do
          state :r, record(a: int(0..2)), initial: { a: 0 }
          keyed = { "a" => 1 }
          invariant(:bounded) { |s| s.r != keyed }
        end
      end,
      /the state of action inc has no value \(called n\)\. Use it only inside an expression block such as guard \{ \.\.\. \}\. To name a value and reuse it, use `name = expr \{ \.\.\. \}` inside an action, or `define` for the whole spec/ => lambda do
        Fmspec.define(:built) do
          state :n, int(0..5), initial: 0
          action :inc do |s|
            poured = s.n + 1
            guard { poured <= 5 }
            update(:n) { s.n + 1 }
          end
        end
      end,
      /local variable rm holds the enum rm\. Write a quantifier range as the symbol of the type name, as in forall\(:rm\), and a label as a bare symbol such as :r1 \(the type is decided by the other side\)/ => lambda do
        Fmspec.define(:built) do
          rm = enum(:rm, :r1, :r2)
          state :m, map_of(rm, bool), initial: { r1: false, r2: false }
          invariant(:some) { |s| exists(rm) { |r| s.m[r] } }
        end
      end,
      /the value of local variable nested \(Set\) cannot be embedded\. Only integers, symbols, true, false, nil, Sets of those \(other than nil\), and Hashes with symbol keys and such values can be embedded/ => lambda do
        Fmspec.define(:built) do
          state :n, int(0..5), initial: 0
          nested = Set[Set[1]]
          invariant(:nested) { |s| s.n <= nested }
        end
      end,
      /local variable counter holds a type\. Write a value as a literal, not as type\.value\(value\) \(the type is decided by the other side\)/ => lambda do
        Fmspec.define(:built) do
          counter = int(0..5)
          state :n, counter, initial: 0
          invariant(:typed) { |s| s.n <= counter }
        end
      end,
      /constant BUILT_LIMIT_MISSING is not defined/ => lambda do
        Fmspec.define(:built) do
          state :n, int(0..5), initial: 0
          invariant(:missing) { |s| s.n <= BUILT_LIMIT_MISSING }
        end
      end,
      /local variable rm holds the enum rm\. Write a quantifier range as the symbol of the type name, as in forall\(:rm\), and a label as a bare symbol such as :r1 \(the type is decided by the other side\)/ => lambda do
        Fmspec.define(:built) do
          rm = enum(:rm, :r1, :r2)
          state :r, rm, initial: :r1
          invariant(:first) { |s| s.r == rm[:r1] }
        end
      end
    }
    cases.each do |message, build|
      error = assert_raises(Fmspec::BuildError) { build.() }
      assert_match message, error.message
    end
  end

  # 引数は、ほかに代入していなければ読める（メソッドの引数、繰り返しのブロックの引数）。constant の戻り値を代入した
  # 変数も読め、with で作り直すと、上書きした値が入る。
  def bounded_by(limit)
    Fmspec.define(:built) do
      state :n, int(0..5), initial: 0
      invariant(:bounded) { |s| s.n <= limit }
    end
  end

  def test_build_time_values_from_parameters_and_constants
    literal = ->(model) { model.to_ir["invariants"][0]["expr"]["le"][1] }
    assert_equal({ "int" => 2 }, literal.(bounded_by(2)))
    assert_equal([{ "int" => 1 }, { "int" => 4 }], [1, 4].map { |k| literal.(bounded_by(k)) })

    looped = [1, 4].map do |k|
      Fmspec.define(:built) do
        state :n, int(0..5), initial: 0
        invariant(:bounded) { |s| s.n <= k }
      end
    end
    assert_equal([{ "int" => 1 }, { "int" => 4 }], looped.map(&literal))

    model = Fmspec.define(:built) do
      cap = constant :cap, int(0..5), 2
      state :n, int(0..5), initial: 0
      invariant(:bounded) { |s| s.n <= cap }
    end
    assert_equal([{ "int" => 2 }, { "int" => 4 }], [model, model.with(cap: 4)].map(&literal))
  end

  # プロセスのステップの式ブロック。process のブロックの引数はインスタンスの番号に、ローカル変数はインスタンスの状態変数に
  # 対応する。Peterson の排他アルゴリズムの一部（examples/tlaplus/models/peterson.rb）。
  def peterson_ast
    Fmspec.define(:peterson) do
      me = int(1..2)
      state :c, map_of(me, bool), initial: { 1 => false, 2 => false }
      state :turn, me, initial: 1
      process :worker, count: 2 do |id|
        local :seen, int(0..3), initial: 0
        this = id + 1
        other = this == 1 ? 2 : 1
        step(:a1) { |s| update(:c) { s.c.put(this, true) } }
        step(:a2) { |_s| update(:turn) { other } }
        step(:a3) do |s|
          guard { !s.c[other] || s.turn == this }
          update(:seen) { s.seen < 3 ? s.seen + 1 : s.seen }
        end
        step(:a4) do |s|
          guard { s.seen >= 0 }
          update(:c) { s.c.put(id + 1, false) }
          ensures(:reset) { |t| t.seen == s.seen }
          goto :a1
        end
      end
    end
  end

  def test_steps_are_verified_and_match_the_expected_ir
    ast = peterson_ast
    assert_equal 14, ast.ast_checks.size
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    assert_equal "verified", ast.ast_checks.fetch([:contract, "worker[1].reset"])
    assert_equal fixture(:peterson), without_source(ast, "actions", "contracts")
  end

  def test_a_wrong_instance_is_detected_in_steps
    # 記録のインスタンスの番号を変えると、IRの操作の名前（worker[番号].ステップ）と合わないので検出する。
    original = Fmspec::Process::StepBuilder.instance_method(:ast_process)
    Fmspec::Process::StepBuilder.define_method(:ast_process) do
      record = original.bind(self).call
      record.merge("instance" => 1 - record.fetch("instance"))
    end
    assert_raises(Fmspec::InternalError) { peterson_ast }
    Fmspec::Process::StepBuilder.define_method(:ast_process, original)
    # ローカル変数を、別のインスタンスの状態変数に変換すると検出する。
    reference = Fmspec::Process::Scope.instance_method(:ast_reference)
    Fmspec::Process::Scope.define_method(:ast_reference) do |name, ref = "var"|
      return reference.bind(self).call(name, ref) unless name.to_sym == :seen

      other = prefix == "worker[0]" ? "worker[1]" : "worker[0]"
      instance_variable_get(:@model).ast_reference(:"#{other}.seen", ref)
    end
    assert_raises(Fmspec::InternalError) { peterson_ast }
  ensure
    Fmspec::Process::StepBuilder.define_method(:ast_process, original) if original
    Fmspec::Process::Scope.define_method(:ast_reference, reference) if reference
  end

  # インスタンスの番号を、プロセスのブロックの引数と整数の構築時の値で書く。
  def instance_numbers
    Fmspec.define(:instance_numbers) do
      state :total, int(0..4), initial: 0
      process :worker, count: 2 do |id|
        local :counted, bool, initial: false
        step(:work) do |s|
          update(:total) { s.worker[id].counted ? s.total : min(s.total + 1, 4) }
          update(:counted) { true }
        end
      end
      first = 0
      invariant(:first_counts) { |s| implies(s.worker[first].done, s.total >= 1) }
    end
  end

  def test_instance_numbers_are_verified_and_match_the_expected_ir
    ast = instance_numbers
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    assert_equal fixture(:instance_numbers), without_source(ast, "actions", "invariants")
  end

  def test_a_wrong_instance_number_is_detected
    # 構築時の値の記録を別の番号にすると、IRの状態変数（worker[番号].done）と合わないので検出する。
    original = Fmspec::InvariantAST.method(:value_records)
    Fmspec::InvariantAST.define_singleton_method(:value_records) do |values|
      original.(values).map do |record|
        record["name"] == "first" ? record.merge("value" => { "integer" => 1 }) : record
      end
    end
    assert_raises(Fmspec::InternalError) { instance_numbers }
  ensure
    Fmspec::InvariantAST.define_singleton_method(:value_records, original) if original
  end

  def test_instance_numbers_must_be_fixed_integers
    message = /write the instance index of process worker as an integer literal, a process block parameter, or an integer build\-time value/
    models = {
      "公開引数" => lambda do
        Fmspec.define(:numbers) do
          process(:worker, count: 2) { |_id| step(:a) { |_s| unchanged } }
          action(:look, i: 0..1) { |s, i| guard { s.worker[i].done } }
        end
      end,
      "expr の名前" => lambda do
        Fmspec.define(:numbers) do
          state :k, int(0..1), initial: 0
          process(:worker, count: 2) { |_id| step(:a) { |_s| unchanged } }
          action(:look) do |s|
            k = expr { s.k }
            guard { s.worker[k].done }
          end
        end
      end,
      "整数でない構築時の値" => lambda do
        Fmspec.define(:numbers) do
          process(:worker, count: 2) { |_id| step(:a) { |_s| unchanged } }
          which = :first
          invariant(:x) { |s| s.worker[which].done }
        end
      end,
      "量化の束縛変数" => lambda do
        Fmspec.define(:numbers) do
          state :m, map_of(int(0..1), bool), initial: { 0 => false, 1 => false }
          process(:worker, count: 2) { |_id| step(:a) { |_s| unchanged } }
          invariant(:x) { |s| forall(s.m) { |i| s.worker[i].done } }
        end
      end
    }
    models.each do |what, build|
      error = assert_raises(Fmspec::BuildError, what) { build.() }
      assert_match message, error.message, what
    end
  end

  # 条件のある goto。goto の条件と行き先は、IRのプログラムカウンタの更新の、書いた順の ite の連なりに対応する。
  def gotos
    Fmspec.define(:gotos) do
      state :n, int(0..3), initial: 0
      process :worker, count: 2 do |_id|
        local :seen, bool, initial: false
        step(:a) do |s|
          again = choose(bool)
          goto(:a) { again && s.n < 2 }
          goto(:c) { s.seen }
          update(:n) { s.n < 3 ? s.n + 1 : s.n }
        end
        step(:b) { |_s| update(:seen) { true } }
        step(:c) do |s|
          goto(:b) { !s.seen }
          goto :done
        end
      end
    end
  end

  def test_gotos_are_verified_and_match_the_expected_ir
    ast = gotos
    checks = ast.ast_checks.select { |key, _| key.is_a?(Array) && key.first == :goto }
    assert_equal %w[worker[0].a worker[0].c worker[1].a worker[1].c], checks.keys.map(&:last).sort
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    assert_equal fixture(:gotos), actions_of(ast)
  end

  def test_a_wrong_goto_is_detected
    original = Fmspec::Process::StepBuilder.instance_method(:next_step)
    tampers = {
      "行き先" => ->(gs) { gs.map { |_target, condition| [gs.last.first, condition] } },
      "順" => ->(gs) { gs.length == 2 ? gs.reverse : gs },
      "条件" => ->(gs) { gs.map { |target, condition| [target, condition && condition.not_] } },
      "数" => ->(gs) { gs.length == 2 ? gs.take(1) : gs }
    }
    tampers.each do |what, tamper|
      Fmspec::Process::StepBuilder.define_method(:next_step) do
        saved = @gotos
        @gotos = tamper.(saved)
        original.bind(self).call
      ensure
        @gotos = saved
      end
      assert_raises(Fmspec::InternalError, what) { gotos }
    end
  ensure
    Fmspec::Process::StepBuilder.define_method(:next_step, original) if original
    Fmspec::Process::StepBuilder.send(:private, :next_step) if original
  end

  def test_goto_ast_errors_are_reported
    build = lambda do |&body|
      Fmspec.define(:gotos) do
        process :worker, count: 1 do |_id|
          local :seen, bool, initial: false
          step(:a, &body)
          step(:b) { |_s| unchanged }
        end
      end
    end
    cases = {
      /no goto may follow an unconditional goto/ => lambda do
        build.() do |s|
          goto :b
          goto(:a) { s.seen }
        end
      end,
      /action worker\[0\]\.a: the destination of goto :x must be a step name or :done/ => -> { build.() { |s| goto(:x) { s.seen } } },
      /goto takes the name of the destination step/ => -> { build.() { |s| goto("b") { s.seen } } },
      /body of condition of goto of action worker\[0\]\.a: an expression of bool is required, but this is an expression of int/ => lambda do
        Fmspec.define(:gotos) do
          process :worker, count: 1 do |_id|
            step(:a) { |_s| goto(:a) { 1 } }
          end
        end
      end
    }
    cases.each do |pattern, run|
      error = assert_raises(Fmspec::BuildError, pattern.source) { run.call }
      assert_match pattern, error.message
    end
  end

  # 本体の途中の代入 `名前 = 式`。後の文から名前で参照でき、参照は右辺の式を表す。式ブロック、遷移契約、
  # 関数の本体（減少量のブロックの中と、減少量を省いた本体）に書ける。
  def body_locals
    Fmspec.define(:body_locals) do
      state :n, int(0..9), initial: 0
      state :l, list_of(int(0..3), max: 3), initial: []
      function(:twice, x: int(0..9), returns: int(0..18)) do |x|
        y = x + x
        y
      end
      function(:sum_from, l: list_of(int(0..3), max: 3), i: int(0..3), returns: int(0..9)) do |l, i|
        decreases(l.size - i) do
          rest = i + 1
          i >= l.size ? 0 : l[i] + sum_from(l, rest)
        end
      end
      action :inc do |s|
        guard do
          after = s.n + 1
          after <= 9
        end
        update(:n) do
          a = s.n + 1
          b = a * 1
          b
        end
        ensures(:grows) do |t|
          now = t.n
          now > s.n
        end
      end
      invariant(:bounded) do |s|
        total = sum_from(s.l, 0)
        total <= 9 && forall(s.l) { |x| x <= total }
      end
    end
  end

  def test_body_locals_are_verified_and_match_the_expected_ir
    built = body_locals
    assert(built.ast_checks.values.all?("verified"), built.ast_checks.inspect)
    assert_equal 6, built.ast_checks.size
    ir = built.to_ir
    action = ir["actions"].first
    assert_equal({ "le" => [{ "add" => [{ "var" => 0 }, { "int" => 1 }] }, { "int" => 9 }] }, action["guard"])
    assert_equal({ "mul" => [{ "add" => [{ "var" => 0 }, { "int" => 1 }] }, { "int" => 1 }] }, action["updates"].first["expr"])
    twice = ir["functions"].find { |f| f["name"] == "twice" }
    assert_equal({ "add" => [{ "local" => "x" }, { "local" => "x" }] }, twice["body"])
  end

  # 中核は、射影の代入を名前の参照に代入してからIRと照らす。外側の変数への代入（depth が 0 でない）や、
  # 右辺の違う代入は、IRと対応しないか、construct without a defined correspondenceとして扱う。
  def test_a_wrong_body_local_is_detected
    original = Fmspec::InvariantAST::Projection.method(:node)
    tampers = {
      "外側の変数への代入" => ->(tree) { tree.key?("write") ? { "write" => tree["write"].merge("depth" => 1) } : tree },
      "右辺" => lambda do |tree|
        tree.key?("write") && tree["write"]["name"] == "a" ? { "write" => tree["write"].merge("value" => { "integer" => 2 }) } : tree
      end,
      "名前" => ->(tree) { tree.key?("write") && tree["write"]["name"] == "b" ? { "write" => tree["write"].merge("name" => "a") } : tree }
    }
    tampers.each do |what, tamper|
      Fmspec::InvariantAST::Projection.define_singleton_method(:node) { |node| tamper.(original.(node)) }
      assert_raises(Fmspec::InternalError, what) { body_locals }
    end
  ensure
    Fmspec::InvariantAST::Projection.define_singleton_method(:node, original)
  end

  # 名前付きの式（expr）。後の expr と式ブロックから名前で参照でき、遷移契約とプロセスのステップでも使える。
  def lets
    Fmspec.define(:lets) do
      state :n, int(0..5), initial: 0
      action :add, k: 1..2 do |s, k|
        extra = choose(int(0..1))
        total = expr { s.n + k }
        more = expr { total + extra }
        guard { more <= 5 }
        update(:n) { more }
        ensures(:grows) { |t| t.n == more }
      end
      process :worker, count: 1 do |_id|
        step(:a) do |s|
          half = expr { s.n / 2 }
          update(:n) { half > 0 ? half : s.n }
        end
      end
    end
  end

  def test_lets_are_verified_and_match_the_expected_ir
    ast = lets
    assert_equal [[:contract, "grows"], [:guard, "add"], [:update, "add", "n"], [:update, "worker[0].a", "n"]],
                 ast.ast_checks.keys.sort_by(&:inspect)
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    assert_equal fixture(:lets), without_source(ast, "actions", "contracts")
  end

  # 中核は、expr の記録の式を代入した記録をIRと照らす。式を書き換えれば対応せず、名前が外側の名前や
  # ほかの expr と重なれば、construct without a defined correspondenceとして扱う。
  def test_a_wrong_let_is_detected
    original = Fmspec::ActionBuilder.instance_method(:ast_records)
    rename = ->(names) { ->(ls) { ls.each_with_index.map { |l, i| l.merge("name" => names.fetch(i, l["name"])) } } }
    tampers = {
      "式" => [->(ls) { ls.map { |l| l.merge("block" => JSON.parse(JSON.generate(l["block"]).sub('"name":"+"', '"name":"-"'))) } }, :mismatch],
      "順" => [->(ls) { ls.reverse }, :unsupported],
      "外側の名前" => [rename.(%w[total k]), :unsupported],
      "重なる名前" => [rename.(%w[total total]), :unsupported]
    }
    tampers.each do |what, (tamper, outcome)|
      Fmspec::ActionBuilder.define_method(:ast_records) do
        original.bind(self).call.map { |r| r.key?("lets") ? r.merge("lets" => tamper.(r["lets"])) : r }
      end
      if outcome == :mismatch
        assert_raises(Fmspec::InternalError, what) { lets }.then { |e| assert_match(/does not correspond to the syntax tree/, e.message) }
      else
        assert_raises(Fmspec::InternalError, what) { lets }.then { |e| assert_match(/construct without a defined correspondence/, e.message) }
      end
    end
  ensure
    Fmspec::ActionBuilder.define_method(:ast_records, original)
  end

  # rubocop:disable Lint/UselessAssignment, Lint/ShadowingOuterLocalVariable
  def test_let_ast_errors_are_reported
    cases = {
      /write a named expression as name = expr \{ \.\.\. \} \(let was renamed to expr\)/ => lambda do
        Fmspec.define(:lets) do
          state :n, int(0..5), initial: 0
          action(:add) { |s| total = let { s.n } }
        end
      end,
      /write expr in the action block as a statement `name = expr \{ \.\.\. \}`/ => lambda do
        Fmspec.define(:lets) do
          state :n, int(0..5), initial: 0
          action :add do |s|
            expr { s.n }
            update(:n) { s.n }
          end
        end
      end,
      /the expression of expr cannot contain a block \(quantifier or iteration\)/ => lambda do
        Fmspec.define(:lets) do
          enum :node, :a, :b
          state :n, int(0..5), initial: 0
          action(:add) { |s| all = expr { forall(:node) { |j| j == :a } && s.n > 0 } }
        end
      end,
      /the expression of expr cannot reference the name being defined, total/ => lambda do
        Fmspec.define(:lets) do
          state :n, int(0..5), initial: 0
          action(:add) { |_s| total = expr { total } }
        end
      end,
      /assigns more than once to total defined by expr/ => lambda do
        Fmspec.define(:lets) do
          state :n, int(0..5), initial: 0
          action :add do |s|
            total = expr { s.n }
            total = expr { s.n + 1 }
            update(:n) { total }
          end
        end
      end,
      # 式ブロックの本体の途中の値の名前は、expr の名前と重ねられない。
      /assigns more than once to total defined by expr/ => lambda do
        Fmspec.define(:lets) do
          state :n, int(0..5), initial: 0
          action :add do |s|
            total = expr { s.n }
            guard do
              total = 1
              total > 0
            end
          end
        end
      end,
      /expr takes no arguments/ => lambda do
        Fmspec.define(:lets) do
          state :n, int(0..5), initial: 0
          action(:add) { |s| total = expr(:x) { s.n } }
        end
      end,
      /action add: write expr outside on_accept and on_reject/ => lambda do
        Fmspec.define(:lets) do
          state :n, int(0..5), initial: 0
          action :add do |s|
            accept_if { s.n > 0 }
            on_accept { total = expr { s.n } }
          end
        end
      end,
      /the bound variable total clashes with an outer name\. Use another name/ => lambda do
        Fmspec.define(:lets) do
          enum :node, :a, :b
          state :n, int(0..5), initial: 0
          action :add do |s|
            total = expr { s.n }
            guard { forall(:node) { |total| total == :a } }
            update(:n) { total }
          end
        end
      end,
      # 量化のブロックの引数は、expr の式が参照する名前とも重ねられない。
      /the block parameter k inside the action clashes with a name referenced by the expression of expr total\. Use another name/ => lambda do
        k = 2
        Fmspec.define(:lets) do
          state :n, int(0..5), initial: 0
          action :add do |s|
            total = expr { s.n + k }
            guard { forall(int(0..2)) { |k| total >= k } }
            update(:n) { 1 }
          end
        end
      end,
      # expr より前のブロックの引数も、中核は操作の記録全体で確かめるので、expr を定義するときに拒否する。
      /the block parameter k inside the action clashes with a name referenced by the expression of expr total\. Use another name/ => lambda do
        k = 2
        Fmspec.define(:lets) do
          state :n, int(0..5), initial: 0
          action :add do |s|
            guard { forall(int(0..2)) { |k| s.n >= k - 5 } }
            total = expr { s.n + k }
            update(:n) { total }
          end
        end
      end
    }
    cases.each do |pattern, run|
      error = assert_raises(Fmspec::BuildError, pattern.source) { run.call }
      assert_match pattern, error.message
    end
  end
  # rubocop:enable Lint/UselessAssignment, Lint/ShadowingOuterLocalVariable

  # 引数が3個以上の all と any。
  def junctions
    Fmspec.define(:junctions) do
      state :n, int(0..5), initial: 0
      state :on, bool, initial: false
      action :step do |s|
        guard { all(s.n > 0, s.n < 5, s.n != 2) }
        update(:on) { any(s.on, s.n == 1, s.n == 4, all(s.on, s.n > 1, !s.on)) }
      end
    end
  end

  def test_junctions_are_verified_and_match_the_expected_ir
    ast = junctions
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    assert_equal fixture(:junctions), actions_of(ast)
  end

  # 中核は、all と any の名前と、引数の並びをIRと照らし、引数が2個以下の呼び出しはconstruct without a defined correspondenceとして扱う。
  def test_a_wrong_junction_is_detected
    original = Fmspec::ActionBuilder.instance_method(:ast_records)
    tampers = {
      "名前" => [->(c) { c.merge("name" => "any") }, :mismatch],
      "引数の順" => [->(c) { c.merge("arguments" => c["arguments"].reverse) }, :mismatch],
      "2個の引数" => [->(c) { c.merge("arguments" => c["arguments"].take(2)) }, :unsupported]
    }
    tampers.each do |what, (tamper, outcome)|
      Fmspec::ActionBuilder.define_method(:ast_records) do
        original.bind(self).call.map do |r|
          next r unless r["kind"] == "guard"

          block = r["blocks"][0]["block"]
          call = tamper.(block["body"][0]["call"])
          r.merge("blocks" => [{ "block" => block.merge("body" => [{ "call" => call }]) }])
        end
      end
      if outcome == :mismatch
        assert_raises(Fmspec::InternalError, what) { junctions }.then { |e| assert_match(/does not correspond to the syntax tree/, e.message) }
      else
        assert_raises(Fmspec::InternalError, what) { junctions }.then { |e| assert_match(/construct without a defined correspondence/, e.message) }
      end
    end
  ensure
    Fmspec::ActionBuilder.define_method(:ast_records, original)
  end

  def test_junction_errors_are_reported
    cases = {
      /all takes three or more arguments \(got 2\)\. For two, use &&; for one, write the expression itself/ => lambda do
        Fmspec.define(:junctions) do
          state :n, int(0..5), initial: 0
          action(:step) { |s| guard { all(s.n > 0, s.n < 5) } }
        end
      end,
      /any takes three or more arguments \(got 1\)\. For two, use \|\|; for one, write the expression itself/ => lambda do
        Fmspec.define(:junctions) do
          state :n, int(0..5), initial: 0
          action(:step) { |s| guard { any(s.n > 0) } }
        end
      end,
      /any takes no block/ => lambda do
        Fmspec.define(:junctions) do
          state :n, int(0..5), initial: 0
          action :step do |s|
            guard { any(s.n > 0, s.n < 5, s.n != 2) { true } }
          end
        end
      end,
      /splats and keyword arguments cannot be used/ => lambda do
        Fmspec.define(:junctions) do
          state :n, int(0..5), initial: 0
          action :step do |s|
            guard { all(*[s.n > 0, s.n < 5, s.n != 2]) }
          end
        end
      end
    }
    cases.each do |pattern, run|
      error = assert_raises(Fmspec::BuildError, pattern.source) { run.call }
      assert_match pattern, error.message
    end
  end

  def test_step_blocks_refer_to_the_instance_but_not_the_program_counter
    cases = {
      /the program counter pc cannot be referenced from an expression block of a step/ => lambda do
        Fmspec.define(:steps) do
          state :n, int(0..3), initial: 0
          process :worker, count: 2 do |_id|
            step(:a) { |s| guard { s.pc == :a } }
          end
        end
      end,
      /assigns to the process block parameter slot/ => lambda do
        Fmspec.define(:steps) do
          state :n, int(0..3), initial: 0
          process :worker, count: 2 do |slot|
            slot += 0
            step(:a) { |s| guard { s.n < slot } }
          end
        end
      end
    }
    cases.each do |message, build|
      error = assert_raises(Fmspec::BuildError) { build.() }
      assert_match message, error.message
    end
  end

  def test_models_without_expression_blocks_have_no_checks
    assert_equal({}, model { action(:idle) { |_s| unchanged } }.ast_checks)
  end
end
