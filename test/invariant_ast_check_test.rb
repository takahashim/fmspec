# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"
require "json"
require "tmpdir"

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
      invariant_ast(:arithmetic) { |s| (s.n + 1) * 2 - s.limit / 2 % 3 >= -1 }
      invariant_ast(:logic) { |s| !(s.n < 3) && s.on || s.n != s.limit && (s.on == false) }
      invariant_ast(:label) { |s| s.c == :red && :green != s.c }
      invariant_ast(:conditional) { |s| implies(s.on, ite(s.n > 0, s.c, s.c) == :red) }
      invariant(:traced) { |s| s.n <= 3 }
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
      invariant_ast(:index) { |s| s.m[:red] + s.l[0] >= s.r[:x] && s.t[1] == s.r[:tag] }
      invariant_ast(:predicates) { |s| implies(s.o.some?, s.o == some(s.t[1])) || s.o.none? && !s.set.empty? }
      invariant_ast(:membership) { |s| s.set.include?(:green) || s.l.include?(1) || s.t != [2, :green] }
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
      invariant_ast(:record) { |s| s.r != { y: 1, x: 2 } }
      invariant_ast(:set) { |s| s.set != Set[:red, :green] || s.set == Set[] }
      invariant_ast(:none) { |s| s.o == nil || s.o.some? } # rubocop:disable Style/NilComparison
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
      "ite の枝" => ->(node) { node.key?("ite") ? { "ite" => node["ite"].values_at(0, 2, 1) } : node },
      "implies の向き" => ->(node) { node.key?("implies") ? { "implies" => node["implies"].reverse } : node }
    }
    tampers.each do |what, tamper|
      error = assert_raises(Fmspec::InternalError, what) do
        with_converter(tamper) do
          model { invariant_ast(:i) { |s| s.n + 1 <= s.limit && !s.on && implies(s.on, ite(s.on, s.n, 2) == 1 && s.c == :red) } }
        end
      end
      assert_match(/不変条件 i: 構文木から作ったIRが、構文木と対応しません/, error.message)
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
      invariant_ast(:type) { |s| forall(:color) { |x| x == s.c || exists(s.set) { |y| y != x } } }
      invariant_ast(:collections) { |s| forall(s.m) { |k| s.m[k] >= 0 } && exists(s.l) { |v| v <= 2 } }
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
        step(:take) { |_s| update holding: true }
        step(:drop) { |_s| update holding: false }
      end
      process :aborter, count: 1, crash: :abort do |_id|
        step(:run) { |_s| update x: 1 }
        step(:finish) { |_s| update x: 2 }
      end
      invariant_ast(:reference) { |s| s.worker[1].done || s.worker[0].pc == :take || !s.aborter[0].crashed }
      invariant_ast(:all) { |s| s.worker.all? { |w, i| implies(w.pc == :take, s.x != i) } }
      invariant_ast(:any) { |s| s.worker.any? { |w| w.holding && !w.done } }
      invariant_ast(:count) { |s| s.worker.count { |w| w.holding } <= 1 }
      invariant_ast(:nested) { |s| s.worker.all? { |w| s.worker.count { |v| v.holding == w.holding } >= 1 } }
    end
  end

  def test_process_state_is_verified_for_any_instance_count
    [2, 3].each do |count|
      checks = processes(count).ast_checks
      assert_equal %w[all any count nested reference].to_h { |name| [name, "verified"] }, checks.sort.to_h, count
    end
    # インスタンスが1つのときは worker[1] を参照できない。
    error = assert_raises(Fmspec::BuildError) { processes(1) }
    assert_match(/プロセス worker のインスタンスの番号は 0..0 です: 1/, error.message)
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
        invariant_ast(:i) { |s| s.l[0] <= 2 }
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

  # 終端条件。定数は名前で参照する（トレーシング版では値が埋め込まれる）。
  def test_terminal_ast_is_verified
    ast = model { terminal_ast { |s| s.n == s.limit || s.c == :green } }
    assert_equal({ terminal: "verified" }, ast.ast_checks)
    green = { "enum" => { "type" => "color", "variant" => "green" } }
    assert_equal({ "any" => [{ "eq" => [{ "var" => 0 }, { "const" => "limit" }] }, { "eq" => [{ "var" => 2 }, green] }] },
                 ast.to_ir["terminal"])
  end

  def test_a_wrong_terminal_is_detected
    error = assert_raises(Fmspec::InternalError) do
      with_converter(->(node) { node.key?("any") ? { "all" => node["any"] } : node }) do
        model { terminal_ast { |s| s.n == 3 || s.on } }
      end
    end
    assert_match(/終端条件: 構文木から作ったIRが、構文木と対応しません/, error.message)
  end

  # 初期条件。有界応答性は、初期条件をモニタの初期条件との all で包む。
  def initials(ast: true, monitors: 0)
    Fmspec.define(:initials) do
      state :n, int(0..3), initial_in: 0..3
      state :on, bool, initial_in: [false, true]
      if ast
        initially_ast { |s| s.n < 2 && (s.on || s.n == 0) }
      else
        initially { |s| (s.n < 2) & (s.on | s.n.eq(0)) }
      end
      action(:step) { |s| update n: ite(s.n < 3, s.n + 1, 0) }
      monitors.times do |i|
        responds(:"done#{i}", within: 3) do
          trigger { |s| s.on }
          response { |s| s.n.eq(3) }
        end
      end
    end
  end

  def test_initially_ast_is_verified_and_matches_the_tracing_form
    [0, 1, 2].each do |monitors|
      ast = initials(monitors: monitors)
      assert_equal({ initial: "verified" }, ast.ast_checks, monitors)
      assert_equal initials(ast: false, monitors: monitors).to_ir["initial_constraint"], ast.to_ir["initial_constraint"]
    end
  end

  # 中核は、記録の wrapped の数だけ、初期条件の all の1つ目をたどった式と照らす。
  def test_a_wrong_initially_is_detected
    error = assert_raises(Fmspec::InternalError) do
      with_converter(->(node) { node.key?("lt") ? { "le" => node["lt"] } : node }) { initials }
    end
    assert_match(/初期条件: 構文木から作ったIRが、構文木と対応しません/, error.message)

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
    assert_raises(Fmspec::BuildError) { model { initially_ast(:x) { |s| s.on } } }
    error = assert_raises(Fmspec::BuildError) do
      model do
        initially { |s| s.on }
        initially_ast { |s| s.on }
      end
    end
    assert_match(/initially は1つだけ書けます/, error.message)
  end

  # 公開引数の動的ドメイン。ブロックの2つ目以降の引数は、前の公開引数を指す。
  def domains(ast: true)
    Fmspec.define(:domains) do
      item = enum(:item, :a, :b, :c)
      state :items, set_of(item), initial: Set[:a, :b]
      state :seen, set_of(item), initial: Set[]
      extra = :c
      if ast
        action :swap, out: domain_ast { |s| s.items }, inn: domain_ast { |s, out| s.seen.add(out).add(extra) } do |s, out, inn|
          update items: s.items.delete(out), seen: s.seen.add(inn)
        end
      else
        action :swap, out: ->(s) { s.items }, inn: ->(s, out) { s.seen.add(out).add(extra) } do |s, out, inn|
          update items: s.items.delete(out), seen: s.seen.add(inn)
        end
      end
    end
  end

  def test_domain_ast_is_verified_and_matches_the_tracing_form
    ast = domains
    assert_equal({ [:domain, "swap", 0] => "verified", [:domain, "swap", 1] => "verified" }, ast.ast_checks)
    without_source = ->(built) { built.to_ir["actions"].map { |x| x.except("source") } }
    assert_equal without_source.(domains(ast: false)), without_source.(ast)
  end

  # 中核は、記録の番号の公開引数のドメインと照らし、ブロックの2つ目以降の引数を前の公開引数の参照と照らす。
  def test_a_wrong_domain_is_detected
    original = Fmspec::Native.method(:check_invariant_ast)
    # IRの側のドメインで、前の公開引数の参照を状態変数の参照にする。
    Fmspec::Native.define_singleton_method(:check_invariant_ast) do |document, ir|
      original.(document, ir.sub('{"param":0}', '{"var":0}'))
    end
    error = assert_raises(Fmspec::InternalError) { domains }
    assert_match(/操作 swap の 1 番目の引数のドメイン: 構文木から作ったIRが、構文木と対応しません/, error.message)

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
        assert_raises(Fmspec::InternalError, what) { domains }.then { |e| assert_match(/構文木と対応しません/, e.message) }
      else
        assert_raises(Fmspec::InternalError, what) { domains }.then { |e| assert_match(/対応を定めていない構文/, e.message) }
      end
    end
  ensure
    Fmspec::Native.define_singleton_method(:check_invariant_ast, original) if original
  end

  def test_domain_ast_errors_are_reported
    cases = {
      /ドメインのブロックは、状態と前の公開引数を受け取ります/ => lambda do
        Fmspec.define(:domains) do
          state :items, set_of(int(0..2)), initial: Set[0]
          action(:drop, x: domain_ast { |s, y| s.items }) { |s, x| update items: s.items.delete(x) }
        end
      end,
      /ドメインは set_of か list_of の式です/ => lambda do
        Fmspec.define(:domains) do
          state :n, int(0..2), initial: 0
          action(:drop, x: domain_ast { |s| s.n }) { |s, x| update n: x }
        end
      end,
      /domain_ast は引数を取りません/ => lambda do
        Fmspec.define(:domains) do
          state :items, set_of(int(0..2)), initial: Set[0]
          action(:drop, x: domain_ast(:x) { |s| s.items }) { |s, x| update items: s.items.delete(x) }
        end
      end,
      /ブロックは宣言のメソッドに直接付けます/ => lambda do
        Fmspec.define(:domains) do
          state :items, set_of(int(0..2)), initial: Set[0]
          body = proc { |s| s.items }
          action(:drop, x: domain_ast(&body)) { |s, x| update items: s.items.delete(x) }
        end
      end
    }
    cases.each do |pattern, run|
      error = assert_raises(Fmspec::BuildError, pattern.source) { run.call }
      assert_match pattern, error.message
    end
  end

  # クラッシュの遷移。guard は、クラッシュの位置（と回数の上限）の条件と、on_crash の guard の連言になる。
  def crashes(mode, ast: true)
    Fmspec.define(:crashes) do
      state :queue, int(0..3), initial: 2
      state :faults, int(0..2), initial: 0
      options = mode == :retries ? { crash: :restart, retries: 1 } : { crash: mode }
      process :worker, count: 2, **options do |id|
        local :holding, bool, initial: false
        step(:fetch) do |s|
          guard s.queue > 0
          update queue: s.queue - 1, holding: true
        end
        step(:ack) do |_s|
          update holding: false
          goto :fetch
        end
        if ast
          on_crash do |s|
            guard_ast { s.faults < 2 }
            guard_ast { s.queue < 3 || id == 0 }
            update_ast(:queue) { ite(s.holding, s.queue + 1, s.queue) }
            update_ast(:faults) { s.faults + 1 }
          end
        else
          on_crash do |s|
            guard s.faults < 2
            guard (s.queue < 3) | Fmspec::Expr.lift(id).eq(0)
            update queue: ite(s.holding, s.queue + 1, s.queue), faults: s.faults + 1
          end
        end
      end
    end
  end

  def test_on_crash_blocks_are_verified_and_match_the_tracing_form
    without_source = ->(built) { built.to_ir["actions"].map { |x| x.except("source") } }
    %i[abort restart retries].each do |mode|
      ast = crashes(mode)
      assert_equal 6, ast.ast_checks.length, mode
      assert(ast.ast_checks.values.all?("verified"), "#{mode}: #{ast.ast_checks}")
      assert_equal without_source.(crashes(mode, ast: false)), without_source.(ast), mode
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
  def monitors(ast: true, initially: false)
    Fmspec.define(:monitors) do
      state :n, int(0..3), initial_in: 0..3
      state :on, bool, initial_in: [false, true]
      initially { |s| s.n < 3 } if initially
      action(:step) { |s| update n: ite(s.n < 3, s.n + 1, 0), on: s.on.not_ }
      if ast
        responds(:first, within: 3) do
          trigger_ast { |s| s.on && s.n > 0 }
          response_ast { |s| s.n == 3 }
        end
        responds(:second, within: 3) do
          trigger_ast(:step) { |s| s.n > 1 }
          response(:step)
        end
      else
        responds(:first, within: 3) do
          trigger { |s| s.on & (s.n > 0) }
          response { |s| s.n.eq(3) }
        end
        responds(:second, within: 3) do
          trigger(:step) { |s| s.n > 1 }
          response(:step)
        end
      end
    end
  end

  def test_trigger_and_response_ast_are_verified_and_match_the_tracing_form
    without_source = ->(built) { built.to_ir.slice("actions", "initial_constraint", "invariants").transform_values { |v| v.is_a?(Array) ? v.map { |x| x.except("source") } : v } }
    [false, true].each do |initially|
      ast = monitors(initially: initially)
      assert_equal({ %i[trigger first] => "verified", %i[response first] => "verified", %i[trigger second] => "verified" },
                   ast.ast_checks.transform_keys { |kind, name| [kind, name.to_sym] })
      assert_equal without_source.(monitors(ast: false, initially: initially)), without_source.(ast)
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
        action(:step) { |s| update on: s.on.not_ }
        responds(:first, within: 3) do
          trigger_ast(:step)
          response(:step)
        end
      end
    end
    assert_match(/trigger_ast にはブロックが必要です/, error.message)
  end

  # 移行。advance の guard は段階の条件との連言で、holds は段階の条件を前提にした含意になる。
  def migrations(ast: true)
    Fmspec.define(:migrations) do
      state :old_name, int(0..2), initial: 1
      state :new_name, int(0..2), initial: 0
      state :unmigrated, int(0..1), initial: 1
      action :backfill do |s|
        guard s.unmigrated > 0
        update new_name: s.old_name, unmigrated: 0
      end
      if ast
        migration :rename, phases: %i[initial dual_write backfilled contracted] do
          advance(:backfilled) do |s|
            guard_ast { s.unmigrated == 0 }
            update_ast(:new_name) { s.old_name }
          end
          holds_ast(:copied, during: %i[backfilled contracted]) { |s| s.new_name == s.old_name }
        end
      else
        migration :rename, phases: %i[initial dual_write backfilled contracted] do
          advance(:backfilled) do |s|
            guard s.unmigrated.eq(0)
            update new_name: s.old_name
          end
          holds(:copied, during: %i[backfilled contracted]) { |s| s.new_name.eq(s.old_name) }
        end
      end
    end
  end

  def test_migration_blocks_are_verified_and_match_the_tracing_form
    ast = migrations
    assert_equal({ [:guard, "rename.backfilled"] => "verified", [:update, "rename.backfilled", "new_name"] => "verified",
                   "rename.copied" => "verified" }, ast.ast_checks)
    without_source = ->(built) { built.to_ir.slice("actions", "invariants").transform_values { |xs| xs.map { |x| x.except("source") } } }
    assert_equal without_source.(migrations(ast: false)), without_source.(ast)
  end

  def test_a_wrong_migration_block_is_detected
    error = assert_raises(Fmspec::InternalError) do
      with_converter(->(node) { node.key?("eq") && node["eq"][0] == { "var" => 1 } ? { "ne" => node["eq"] } : node }) { migrations }
    end
    assert_match(/不変条件 rename.copied: 構文木から作ったIRが、構文木と対応しません/, error.message)

    original = Fmspec::Native.method(:check_invariant_ast)
    Fmspec::Native.define_singleton_method(:check_invariant_ast) do |document, ir|
      records = JSON.parse(document)
      records["declarations"].each { |d| d.delete("prefix") }
      original.(JSON.generate(records), ir)
    end
    error = assert_raises(Fmspec::InternalError) { migrations }
    assert_match(/操作 rename.backfilled の guard/, error.message)
  ensure
    Fmspec::Native.define_singleton_method(:check_invariant_ast, original) if original
  end

  # 移行の段階の参照。phase は段階の状態変数、during は書いた段階との比較の any、reached は段階の列のその段階から
  # 後の段階との比較の any になる。
  def phases(ast: true)
    Fmspec.define(:phases) do
      state :x, int(0..1), initial: 0
      migration :flag, phases: %i[off half on] do
        if ast
          holds_ast(:only_when_on, during: %i[on]) { |s| implies(s.x == 1, s.flag.phase == :on) }
        else
          holds(:only_when_on, during: %i[on]) { |s| implies(s.x.eq(1), s.flag.phase.eq(:on)) }
        end
      end
      if ast
        action(:set) do |s|
          guard_ast { s.flag.reached(:half) && s.x == 0 }
          update_ast(:x) { ite(s.flag.during(:on, :half), 1, 0) }
        end
        invariant_ast(:settled) { |s| implies(s.x == 1, s.flag.reached(:half)) }
      else
        action(:set) do |s|
          guard s.flag.reached(:half) & s.x.eq(0)
          update x: ite(s.flag.during(:on, :half), 1, 0)
        end
        invariant(:settled) { |s| implies(s.x.eq(1), s.flag.reached(:half)) }
      end
    end
  end

  def test_phases_are_verified_and_match_the_tracing_form
    ast = phases
    assert_equal 4, ast.ast_checks.size
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    without_source = ->(built) { built.to_ir.slice("actions", "invariants").transform_values { |xs| xs.map { |x| x.except("source") } } }
    assert_equal without_source.(phases(ast: false)), without_source.(ast)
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
    usage = /移行 flag の段階は、flag.phase、flag.during\(:段階, ...\)、flag.reached\(:段階\) で参照します/
    cases = {
      "移行そのもの" => [usage, "s.flag == :on"],
      "知らない語彙" => [usage, "s.flag.phases == :on"],
      "reached の引数が2つ" => [usage, "s.flag.reached(:half, :on)"],
      "during の引数がない" => [usage, "s.flag.during"],
      "シンボルでない引数" => [usage, "s.flag.during(s.x)"],
      "ない段階" => [/移行 flag に段階 nope はありません/, "s.flag.reached(:nope)"]
    }
    cases.each do |what, (message, body)|
      source = <<~RUBY
        Fmspec.define(:phase_errors) do
          state :x, int(0..1), initial: 0
          migration :flag, phases: %i[off half on]
          invariant_ast(:i) { |s| #{body} }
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
  def shop(ast: true)
    stock = Fmspec.define(:stock) do
      state :reserved, int(0..3), initial: 0
      action(:reserve) do |s|
        guard_ast { s.reserved < 3 }
        update_ast(:reserved) { s.reserved + 1 }
      end
      initially_ast { |s| s.reserved == 0 }
    end
    payment = Fmspec.define(:payment) do
      state :charged, int(0..3), initial: 0
      action(:charge) do |s|
        guard_ast { s.charged < 3 }
        update_ast(:charged) { s.charged + 1 }
      end
    end
    Fmspec.compose(:shop, stock: stock, payment: payment) do
      sync :buy, stock: :reserve, payment: :charge
      if ast
        invariant_ast(:charged_for_reserved) { |s| s.payment.charged == s.stock.reserved }
        terminal_ast { |s| s.stock.reserved == 3 }
        initially_ast { |s| s.payment.charged <= s.stock.reserved }
      else
        invariant(:charged_for_reserved) { |s| s.payment.charged.eq(s.stock.reserved) }
        terminal { |s| s.stock.reserved.eq(3) }
        initially { |s| s.payment.charged <= s.stock.reserved }
      end
    end
  end

  def test_compose_blocks_are_verified_and_match_the_tracing_form
    ast = shop
    assert_equal({ "charged_for_reserved" => "verified", terminal: "verified", initial: "verified" }, ast.ast_checks)
    without_source = lambda do |built|
      ir = built.to_ir
      { "invariants" => ir["invariants"].map { |x| x.except("source") } }.merge(ir.slice("terminal", "initial_constraint"))
    end
    assert_equal without_source.(shop(ast: false)), without_source.(ast)
    assert ast.check.verified?
  end

  def test_a_wrong_compose_block_is_detected
    # 部品の状態変数を取り違えると、検出する。
    tamper = ->(node) { node == { "var" => 0 } ? { "var" => 1 } : node }
    error = assert_raises(Fmspec::InternalError) { with_converter(tamper) { shop } }
    assert_match(/構文木から作ったIRが、構文木と対応しません/, error.message)
    # 記録の wrapped を変えると、合成の初期条件の形と合わないので検出する。
    original = Fmspec::Native.method(:check_invariant_ast)
    Fmspec::Native.define_singleton_method(:check_invariant_ast) do |document, ir|
      records = JSON.parse(document)
      records["declarations"].each { |d| d["wrapped"] = 0 if d.key?("wrapped") }
      original.(JSON.generate(records), ir)
    end
    error = assert_raises(Fmspec::InternalError) { shop }
    assert_match(/初期条件/, error.message)
  ensure
    Fmspec::Native.define_singleton_method(:check_invariant_ast, original) if original
  end

  def test_compose_errors_are_reported
    cases = {
      "接頭辞だけ" => [/合成したモデルの状態は、stock.名前 の形で参照します/, "s.stock == 0"],
      "ない状態変数" => [/未定義の状態変数です: stock.nope/, "s.stock.nope == 0"],
      "引数付き" => [/合成したモデルの状態 stock.reserved には、引数もブロックも付けられません/, "s.stock.reserved(1) == 0"],
      "ないモデル" => [/合成したモデルの状態は、接頭辞.名前 の形で参照します: nope/, "s.nope == 0"]
    }
    cases.each do |what, (message, body)|
      source = <<~RUBY
        part = Fmspec.define(:part) { state :reserved, int(0..3), initial: 0 }
        Fmspec.compose(:errors, stock: part) { invariant_ast(:i) { |s| #{body} } }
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
    Fmspec.define(:typed_quantifiers) do
      enum(:color, :red, :green)
      state :x, int(-1..1), initial: 0
      action(:flip) { |s| update_ast(:x) { -s.x } }
      invariant_ast(:ints) { |s| exists(int(-1..top)) { |i| i == s.x && -i >= -1 } }
      invariant_ast(:bools) { |s| forall(bool) { |b| b || !b } }
      invariant_ast(:options) { |_s| forall(option(:color)) { |o| o.none? || o.some? } && exists(option(int(0..1))) { |o| o.none? } }
    end
  end

  def test_typed_quantifiers_are_verified
    model = typed_quantifiers
    assert(model.ast_checks.values.all?("verified"), model.ast_checks.inspect)
    ir = model.to_ir
    assert_equal({ "int" => { "min" => -1, "max" => 1 } }, ir["invariants"][0]["expr"]["exists"]["type"])
    assert_equal({ "sub" => [{ "int" => 0 }, { "var" => 0 }] }, ir["actions"][0]["updates"][0]["expr"])
    assert_equal :verified, model.check.status
  end

  def test_a_wrong_typed_quantifier_is_detected
    tampers = {
      "int の上限" => ->(node) { node == { "int" => { "min" => -1, "max" => 1 } } ? { "int" => { "min" => -1, "max" => 0 } } : node },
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
      "端を含まない範囲" => [/int の範囲は、両端を含む 下限..上限 で書きます/, "forall(int(0...2)) { |i| i >= 0 }"],
      "式の端" => [/int の範囲の両端は、整数リテラル、プロセスのブロックの引数、整数の構築時の値で書きます/,
                   "forall(int(0..s.x)) { |i| i >= 0 }"],
      "逆の範囲" => [/int の範囲は、下限を上限以下にします（2..0）/, "forall(int(2..0)) { |i| i >= 0 }"],
      "option の入れ子" => [/option の中に option は書けません/, "forall(option(option(bool))) { |o| o.none? }"],
      "bool の引数" => [/bool の引数は0個です/, "forall(bool(1)) { |b| b }"]
    }
    cases.each do |what, (message, body)|
      source = <<~SOURCE
        Fmspec.define(:typed_errors) do
          state :x, int(0..1), initial: 0
          invariant_ast(:i) { |s| #{body} }
        end
      SOURCE
      Dir.mktmpdir do |directory|
        path = File.join(directory, "typed_errors.rb")
        File.write(path, source)
        error = assert_raises(Fmspec::BuildError, what) { load path }
        assert_match message, error.message, what
      end
    end
    source = "Fmspec.define(:typed_errors) { define_ast(:int) { |x| x } }\n"
    Dir.mktmpdir do |directory|
      path = File.join(directory, "typed_errors.rb")
      File.write(path, source)
      assert_match(/int は型の名前なので、定義の名前にできません/, assert_raises(Fmspec::BuildError) { load path }.message)
    end
  end

  # 内部選択の動的ドメイン。ブロックは、操作のブロックの引数と、それより前の内部選択を参照する。
  def choices(ast: true)
    Fmspec.define(:choices) do
      item = enum(:item, :a, :b, :c)
      state :items, set_of(item), initial: Set[:a, :b]
      state :seen, set_of(item), initial: Set[]
      if ast
        action :swap do |s|
          x = choose(:x, domain_ast { s.items })
          y = choose(:y, domain_ast { s.seen.add(x) })
          update_ast(:items) { s.items.delete(x) }
          update_ast(:seen) { s.seen.add(y) }
        end
        process :worker, count: 2 do |id|
          step(:pick) do |s|
            z = choose(:z, domain_ast { ite(id == 0, s.items, s.seen) })
            update_ast(:seen) { s.seen.add(z) }
          end
        end
      else
        action :swap do |s|
          x = choose(:x, s.items)
          y = choose(:y, s.seen.add(x))
          update items: s.items.delete(x), seen: s.seen.add(y)
        end
        process :worker, count: 2 do |id|
          step(:pick) do |s|
            z = choose(:z, ite(Fmspec::Expr.lift(id).eq(0), s.items, s.seen))
            update seen: s.seen.add(z)
          end
        end
      end
    end
  end

  def test_choice_domains_are_verified_and_match_the_tracing_form
    ast = choices
    assert_equal 8, ast.ast_checks.length
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    without_source = ->(built) { built.to_ir["actions"].map { |x| x.except("source") } }
    assert_equal without_source.(choices(ast: false)), without_source.(ast)
  end

  def test_a_wrong_choice_domain_is_detected
    original = Fmspec::Native.method(:check_invariant_ast)
    Fmspec::Native.define_singleton_method(:check_invariant_ast) do |document, ir|
      records = JSON.parse(document)
      records["declarations"].each { |d| d["index"] = 1 - d["index"] if d["kind"] == "choice" && d["name"] == "swap" }
      original.(JSON.generate(records), ir)
    end
    error = assert_raises(Fmspec::InternalError) { choices }
    assert_match(/内部選択のドメイン: 構文木から作ったIRが、構文木と対応しません/, error.message)
  ensure
    Fmspec::Native.define_singleton_method(:check_invariant_ast, original) if original
  end

  def test_choice_domain_ast_errors_are_reported
    cases = {
      /domain_ast は引数を取りません/ => lambda do
        Fmspec.define(:choices) do
          state :items, set_of(int(0..2)), initial: Set[0]
          action :drop do |s|
            x = choose(:x, domain_ast(:x) { s.items })
            update_ast(:items) { s.items.delete(x) }
          end
        end
      end,
      /ドメインは set_of か list_of の式です/ => lambda do
        Fmspec.define(:choices) do
          state :n, int(0..2), initial: 0
          action :drop do |s|
            x = choose(:x, domain_ast { s.n })
            update_ast(:n) { x }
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
    assert_raises(Fmspec::BuildError) { model { terminal_ast(:x) { |s| s.on } } }
    error = assert_raises(Fmspec::BuildError) do
      model do
        terminal { |s| s.on }
        terminal_ast { |s| s.on }
      end
    end
    assert_match(/terminal は1つだけ/, error.message)
    body = proc { |s| s.on }
    assert_raises(Fmspec::BuildError) { model { terminal_ast(&body) } }
  end

  # 操作の guard。操作のブロックの引数と、内部選択を同じ名前で代入した局所変数を参照する。
  def shop_ast
    Fmspec.define(:shop) do
      state :sold, int(0..4), initial: 0
      state :open, bool, initial: true
      action :purchase, quantity: 1..2, gift: bool do |s, quantity, gift|
        allowed = choose(:allowed, bool)
        guard_ast { s.sold + quantity <= 4 && (gift || allowed) }
        guard_ast { s.open }
        update sold: s.sold + quantity
      end
    end
  end

  def test_guard_ast_is_verified_and_matches_the_tracing_form
    tracing = Fmspec.define(:shop) do
      state :sold, int(0..4), initial: 0
      state :open, bool, initial: true
      action :purchase, quantity: 1..2, gift: bool do |s, quantity, gift|
        allowed = choose(:allowed, bool)
        guard (s.sold + quantity <= 4) & (gift | allowed)
        guard s.open
        update sold: s.sold + quantity
      end
    end
    ast = shop_ast
    assert_equal({ [:guard, "purchase"] => "verified" }, ast.ast_checks)
    without_source = ->(built) { built.to_ir["actions"].map { |act| act.except("source") } }
    assert_equal without_source.(tracing), without_source.(ast)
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
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.define(:mixed) do
        state :open, bool, initial: true
        action :close do |s|
          guard s.open
          guard_ast { s.open }
          update open: false
        end
      end
    end
    assert_match(/guard と guard_ast/, error.message)
    assert_raises(Fmspec::BuildError) do
      Fmspec.define(:nested) do
        state :open, bool, initial: true
        action :close do |s|
          [1].each { guard_ast { s.open } }
          update open: false
        end
      end
    end
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.define(:reassigned) do
        state :sold, int(0..4), initial: 0
        action :purchase, quantity: 1..2 do |s, quantity|
          quantity += 0
          guard_ast { s.sold + quantity <= 4 }
          update sold: s.sold + quantity
        end
      end
    end
    assert_match(/quantity/, error.message)
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.define(:local) do
        state :sold, int(0..4), initial: 0
        action :purchase do |s|
          limit = s.sold + 1
          guard_ast { limit <= 4 }
          update sold: s.sold + 1
        end
      end
    end
    assert_match(/limit/, error.message)
  end

  # guard_ast のブロックは構文木から変換するので、Ruby の演算子をそのまま書ける。
  # 同じ操作のブロックのほかの部分は、これまでどおり記号的条件の誤用を検査する。
  def test_lint_skips_only_guard_ast_blocks
    built = Fmspec.define(:m) do
      state :n, int(0..3), initial: 0
      state :on, bool, initial: false
      action :x do |s|
        guard_ast { s.n < 3 && !s.on }
        update n: s.n + 1
      end
    end
    assert_equal({ [:guard, "x"] => "verified" }, built.ast_checks)
    error = assert_raises(Fmspec::BuildError) do
      Fmspec.define(:m) do
        state :on, bool, initial: false
        action :x do |s|
          guard_ast { !s.on }
          update on: s.on && s.on
        end
      end
    end
    assert_match(/&& と and は使えません/, error.message)
  end

  # 更新式、出力、受理条件。受理と拒否の枝の update_ast と returns_ast は、accept_if_ast の条件式と合わせて ite に対応する。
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
        allowed = choose(:allowed, bool)
        accept_if_ast { s.sold + quantity <= 4 && allowed }
        on_accept do
          update_ast(:sold) { s.sold + quantity }
          returns_ast { true }
        end
        on_reject do
          update_ast(:rejected) { ite(s.rejected < 9, s.rejected + 1, s.rejected) }
          returns_ast { false }
        end
      end
      action :close do |s|
        update_ast(:phase) { :closed }
        returns_ast(int(0..4)) { s.sold }
      end
    end
  end

  def test_updates_and_outputs_are_verified_and_match_the_tracing_form
    tracing = store do
      action :purchase, quantity: 1..2 do |s, quantity|
        allowed = choose(:allowed, bool)
        accept_if (s.sold + quantity <= 4) & allowed
        on_accept do
          update sold: s.sold + quantity
          returns true
        end
        on_reject do
          update rejected: ite(s.rejected < 9, s.rejected + 1, s.rejected)
          returns false
        end
      end
      action :close do |s|
        update phase: :closed
        returns s.sold, int(0..4)
      end
    end
    ast = store_ast
    expected = {
      [:update, "purchase", "sold"] => "verified", [:update, "purchase", "rejected"] => "verified",
      [:output, "purchase"] => "verified", [:update, "close", "phase"] => "verified", [:output, "close"] => "verified"
    }
    assert_equal expected, ast.ast_checks
    without_source = ->(built) { built.to_ir["actions"].map { |act| act.except("source") } }
    assert_equal without_source.(tracing), without_source.(ast)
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

  def test_branches_are_written_entirely_with_ast_or_with_tracing
    cases = {
      /on_accept と on_reject の中の update_ast には、受理条件を accept_if_ast で書きます/ => lambda do
        store do
          action :x do |s|
            accept_if s.sold < 4
            on_accept { update_ast(:sold) { s.sold + 1 } }
          end
        end
      end,
      /update ではなく update_ast を使います/ => lambda do
        store do
          action :x do |s|
            accept_if_ast { s.sold < 4 }
            on_accept { update sold: s.sold + 1 }
          end
        end
      end,
      /シンボルリテラル/ => lambda do
        store do
          action :x do |s|
            target = :sold
            update_ast(target) { s.sold + 1 }
          end
        end
      end,
      /update_ast は、action のブロックか、その中の on_accept と on_reject のブロックに直接書きます/ => lambda do
        store do
          action :x do |s|
            [1].each { update_ast(:sold) { s.sold + 1 } }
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
  def counter(&body)
    Fmspec.define(:counter) do
      state :sold, int(0..4), initial: 0
      action :purchase, quantity: 1..2 do |s, quantity|
        allowed = choose(:allowed, bool)
        guard s.sold + quantity <= 4
        update sold: ite(allowed, s.sold + quantity, s.sold)
        returns allowed
        instance_exec(s, quantity, allowed, &body)
      end
    end
  end

  def counter_ast
    Fmspec.define(:counter) do
      state :sold, int(0..4), initial: 0
      action :purchase, quantity: 1..2 do |s, quantity|
        allowed = choose(:allowed, bool)
        guard s.sold + quantity <= 4
        update sold: ite(allowed, s.sold + quantity, s.sold)
        returns allowed
        ensures_ast(:grows) { |t, ok| t.sold >= s.sold && implies(ok, t.sold == s.sold + quantity) }
        ensures_ast(:bounded) { |t| t.sold <= 4 || !allowed }
      end
    end
  end

  def test_contracts_are_verified_and_match_the_tracing_form
    tracing = counter do |s, quantity, allowed|
      ensures(:grows) { |t, ok| (t.sold >= s.sold) & ok.implies(t.sold.eq(s.sold + quantity)) }
      ensures(:bounded) { |t| (t.sold <= 4) | allowed.not_ }
    end
    ast = counter_ast
    assert_equal({ [:contract, "grows"] => "verified", [:contract, "bounded"] => "verified" }, ast.ast_checks)
    without_source = ->(built) { built.to_ir["contracts"].map { |contract| contract.except("source") } }
    assert_equal without_source.(tracing), without_source.(ast)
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
      /束縛変数 s は、外側の名前と重なっています/ => lambda do
        Fmspec.define(:shadow) do
          state :sold, int(0..4), initial: 0
          action(:purchase) { |s| ensures_ast(:x) { |s| s.sold >= 0 } } # rubocop:disable Lint/ShadowingOuterLocalVariable
        end
      end,
      /遷移後の状態を受け取ります/ => lambda do
        Fmspec.define(:no_output) do
          state :sold, int(0..4), initial: 0
          action(:purchase) { |_s| ensures_ast(:x) { |t, _out| t.sold >= 0 } }
        end
      end,
      /t は遷移後の状態です/ => lambda do
        Fmspec.define(:bare) do
          state :sold, int(0..4), initial: 0
          action(:purchase) { |_s| ensures_ast(:x) { |t| t == t } }
        end
      end,
      /遷移契約の名前のシンボル/ => lambda do
        Fmspec.define(:named) do
          state :sold, int(0..4), initial: 0
          action(:purchase) { |_s| ensures_ast("x") { |t| t.sold >= 0 } }
        end
      end
    }
    cases.each do |pattern, build|
      error = assert_raises(Fmspec::BuildError, pattern.source) { build.call }
      assert_match pattern, error.message
    end
  end

  # 変換器が作った式（guard_ast の Expr）の IR の各節点に `tamper` を当てる。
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
  def test_build_time_values_are_verified_and_match_the_tracing_form
    ast = Fmspec.define(:built) do
      color = enum(:color, :red, :green)
      state :n, int(0..5), initial: 0
      state :c, color, initial: :red
      ceiling = 3
      paint_to = :green
      enabled = true
      [[:inc, 1], [:add2, 2]].each do |label, step_by|
        action label do |s|
          guard_ast { s.n + step_by <= ceiling }
          update_ast(:n) { s.n + step_by }
        end
      end
      action :paint do |s|
        guard_ast { enabled && s.c != paint_to }
        update_ast(:c) { paint_to }
      end
      invariant_ast(:bounded) { |s| s.n <= ceiling }
    end
    tracing = Fmspec.define(:built) do
      color = enum(:color, :red, :green)
      state :n, int(0..5), initial: 0
      state :c, color, initial: :red
      [[:inc, 1], [:add2, 2]].each do |label, step_by|
        action label do |s|
          guard s.n + step_by <= 3
          update n: s.n + step_by
        end
      end
      action :paint do |s|
        guard s.c.ne(:green)
        update c: :green
      end
      invariant(:bounded) { |s| s.n <= 3 }
    end
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    assert_equal 7, ast.ast_checks.size
    without_source = ->(built) { built.to_ir.slice("actions", "invariants").transform_values { |xs| xs.map { |x| x.except("source") } } }
    # トレーシング版には enabled && がないので、guard の all の分だけ違う。それ以外は一致する。
    ast_ir = without_source.(ast)
    paint = ast_ir["actions"].find { |act| act["name"] == "paint" }
    assert_equal({ "bool" => true }, paint["guard"]["all"][0])
    paint["guard"] = paint["guard"]["all"][1]
    assert_equal without_source.(tracing), ast_ir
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
        guard_ast { s.n < BUILT_LIMIT }
        update_ast(:set) { warm }
        update_ast(:n) { s.n + 1 }
      end
      invariant_ast(:warm) { |s| s.set == Set[] || s.set == warm }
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

  # 式の定義（define_ast）。本体からは前の定義を呼べ、本体の中に量化を書ける。
  def definitions
    Fmspec.define(:definitions) do
      node = enum(:node, :a, :b)
      state :inp, record(val: int(0..2), rdy: int(0..1), ack: int(0..1)), initial: { val: 0, rdy: 0, ack: 0 }
      state :owner, map_of(node, node), initial: { a: :a, b: :b }
      define_ast(:ready) { |c| c[:rdy] == c[:ack] }
      define_ast(:sent) { |c, m| { val: m, rdy: 1 - c[:rdy], ack: c[:ack] } }
      define_ast(:owned) { |m, i| ready(m) && exists(:node) { |k| k == i } }
      action :send, msg: int(0..2) do |s, msg|
        guard_ast { ready(s.inp) }
        update_ast(:inp) { sent(s.inp, msg) }
      end
      action :take, i: node do |s, i|
        guard_ast { owned(s.inp, s.owner[i]) }
        update_ast(:owner) { s.owner.put(i, ite(ready(s.inp), :a, :b)) }
      end
      invariant_ast(:sane) { |s| forall(:node) { |j| owned(s.inp, j) || !ready(s.inp) } }
    end
  end

  def test_definitions_are_verified_and_match_the_tracing_form
    built = definitions
    assert_equal 5, built.ast_checks.size
    assert(built.ast_checks.values.all?("verified"), built.ast_checks.inspect)
    tracing = Fmspec.define(:definitions) do
      node = enum(:node, :a, :b)
      state :inp, record(val: int(0..2), rdy: int(0..1), ack: int(0..1)), initial: { val: 0, rdy: 0, ack: 0 }
      state :owner, map_of(node, node), initial: { a: :a, b: :b }
      ready = ->(c) { c[:rdy].eq(c[:ack]) }
      owned = ->(m, i) { ready.(m) & exists(node) { |k| k.eq(i) } }
      action :send, msg: int(0..2) do |s, msg|
        guard ready.(s.inp)
        update inp: { val: msg, rdy: 1 - s.inp[:rdy], ack: s.inp[:ack] }
      end
      action :take, i: node do |s, i|
        guard owned.(s.inp, s.owner[i])
        update owner: s.owner.put(i, ite(ready.(s.inp), node[:a], node[:b]))
      end
      invariant(:sane) { |s| forall(node) { |j| owned.(s.inp, j) | ready.(s.inp).not_ } }
    end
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
    assert_equal canonical.(tracing), canonical.(built)
  end

  # 中核は、定義の記録で展開した木をIRと照らす。定義の本体を書き換えれば対応せず、展開できない定義
  # （本体が閉じていない）なら、対応を定めていない構文として扱う。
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
        assert_raises(Fmspec::InternalError, what) { definitions }.then { |e| assert_match(/構文木と対応しません/, e.message) }
      else
        assert_raises(Fmspec::InternalError, what) { definitions }.then { |e| assert_match(/対応を定めていない構文/, e.message) }
      end
    end
  ensure
    Fmspec::InvariantAST::Definition.define_method(:projection, original)
  end

  def test_a_wrong_build_time_value_is_detected
    built = lambda do
      Fmspec.define(:built) do
        state :n, int(0..5), initial: 0
        ceiling = 3
        action :inc do |s|
          guard_ast { s.n < ceiling }
          update_ast(:n) { s.n + 1 }
        end
        invariant_ast(:bounded) { |s| s.n <= ceiling }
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
  def records_and_nil(ast: true)
    Fmspec.define(:built) do
      kind = enum(:kind, :idle, :busy)
      state :item, record(op: kind, n: int(0..2), adr: option(int(0..2))), initial: { op: :idle, n: 0, adr: nil }
      state :last, option(int(0..2)), initial: 0
      idle = { op: :idle, adr: nil, n: 0 }
      nothing = nil
      if ast
        action :reset do |s|
          guard_ast { s.item != idle }
          update_ast(:item) { idle }
          update_ast(:last) { nothing }
        end
      else
        action :reset do |s|
          guard s.item.ne(idle)
          update item: idle, last: nothing
        end
      end
    end
  end

  def test_build_time_records_and_nil_are_verified_and_match_the_tracing_form
    built = records_and_nil
    assert(built.ast_checks.values.all?("verified"), built.ast_checks.inspect)
    without_source = ->(model) { model.to_ir["actions"].map { |x| x.except("source") } }
    assert_equal without_source.(records_and_nil(ast: false)), without_source.(built)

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
    cases = {
      /ローカル変数 twice は2回以上代入されているので、値を埋め込めません/ => lambda do
        Fmspec.define(:built) do
          state :n, int(0..5), initial: 0
          twice = 1
          twice = 2
          invariant_ast(:bounded) { |s| s.n <= twice }
        end
      end,
      /ローカル変数 word の値（String）は埋め込めません。埋め込めるのは、整数、シンボル、true、false、nil と/ => lambda do
        Fmspec.define(:built) do
          state :n, int(0..5), initial: 0
          word = "3"
          invariant_ast(:bounded) { |s| s.n <= word }
        end
      end,
      /ローカル変数 nested の値（Hash）は埋め込めません/ => lambda do
        Fmspec.define(:built) do
          state :r, record(a: record(b: int(0..2))), initial: { a: { b: 0 } }
          nested = { a: { b: 1 } }
          invariant_ast(:bounded) { |s| s.r != nested }
        end
      end,
      /ローカル変数 keyed の値（Hash）は埋め込めません/ => lambda do
        Fmspec.define(:built) do
          state :r, record(a: int(0..2)), initial: { a: 0 }
          keyed = { "a" => 1 }
          invariant_ast(:bounded) { |s| s.r != keyed }
        end
      end,
      /ローカル変数 poured の値（Fmspec::Expr）は埋め込めません/ => lambda do
        Fmspec.define(:built) do
          state :n, int(0..5), initial: 0
          action :inc do |s|
            poured = s.n + 1
            guard_ast { poured <= 5 }
            update_ast(:n) { s.n + 1 }
          end
        end
      end,
      /ローカル変数 rm には列挙型 rm が入っています。量化の範囲は forall\(:rm\) のように型の名前のシンボルで、ラベルは :r1 のようにシンボルだけで書きます/ => lambda do
        Fmspec.define(:built) do
          rm = enum(:rm, :r1, :r2)
          state :m, map_of(rm, bool), initial: { r1: false, r2: false }
          invariant_ast(:some) { |s| exists(rm) { |r| s.m[r] } }
        end
      end,
      /ローカル変数 nested の値（Set）は埋め込めません/ => lambda do
        Fmspec.define(:built) do
          state :n, int(0..5), initial: 0
          nested = Set[Set[1]]
          invariant_ast(:nested) { |s| s.n <= nested }
        end
      end,
      /ローカル変数 counter には型が入っています。値は、型.value\(値\) ではなく、値のリテラルで書きます/ => lambda do
        Fmspec.define(:built) do
          counter = int(0..5)
          state :n, counter, initial: 0
          invariant_ast(:typed) { |s| s.n <= counter }
        end
      end,
      /定数 BUILT_LIMIT_MISSING は定義されていません/ => lambda do
        Fmspec.define(:built) do
          state :n, int(0..5), initial: 0
          invariant_ast(:missing) { |s| s.n <= BUILT_LIMIT_MISSING }
        end
      end,
      /ローカル変数 rm には列挙型 rm が入っています/ => lambda do
        Fmspec.define(:built) do
          rm = enum(:rm, :r1, :r2)
          state :r, rm, initial: :r1
          invariant_ast(:first) { |s| s.r == rm[:r1] }
        end
      end
    }
    cases.each do |message, build|
      error = assert_raises(Fmspec::BuildError) { build.() }
      assert_match message, error.message
    end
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
        step(:a1) { |s| update_ast(:c) { s.c.put(this, true) } }
        step(:a2) { |_s| update_ast(:turn) { other } }
        step(:a3) do |s|
          guard_ast { !s.c[other] || s.turn == this }
          update_ast(:seen) { ite(s.seen < 3, s.seen + 1, s.seen) }
        end
        step(:a4) do |s|
          guard_ast { s.seen >= 0 }
          update_ast(:c) { s.c.put(id + 1, false) }
          ensures_ast(:reset) { |t| t.seen == s.seen }
          goto :a1
        end
      end
    end
  end

  def test_steps_are_verified_and_match_the_tracing_form
    tracing = Fmspec.define(:peterson) do
      me = int(1..2)
      state :c, map_of(me, bool), initial: { 1 => false, 2 => false }
      state :turn, me, initial: 1
      process :worker, count: 2 do |id|
        local :seen, int(0..3), initial: 0
        mine = id + 1
        theirs = mine == 1 ? 2 : 1
        step(:a1) { |s| update c: s.c.put(mine, true) }
        step(:a2) { |_s| update turn: theirs }
        step(:a3) do |s|
          guard s.c[theirs].not_ | s.turn.eq(mine)
          update seen: ite(s.seen < 3, s.seen + 1, s.seen)
        end
        step(:a4) do |s|
          guard s.seen >= 0
          update c: s.c.put(Fmspec::Expr.lift(id) + 1, false)
          ensures(:reset) { |t| t.seen.eq(s.seen) }
          goto :a1
        end
      end
    end
    ast = peterson_ast
    assert_equal 14, ast.ast_checks.size
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    assert_equal "verified", ast.ast_checks.fetch([:contract, "worker[1].reset"])
    without_source = ->(built) { built.to_ir.slice("actions", "contracts").transform_values { |xs| xs.map { |x| x.except("source") } } }
    assert_equal without_source.(tracing), without_source.(ast)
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
  def instance_numbers(ast: true)
    Fmspec.define(:instance_numbers) do
      state :total, int(0..4), initial: 0
      process :worker, count: 2 do |id|
        local :counted, bool, initial: false
        if ast
          step(:work) do |s|
            update_ast(:total) { ite(s.worker[id].counted, s.total, min(s.total + 1, 4)) }
            update_ast(:counted) { true }
          end
        else
          step(:work) { |s| update total: ite(s.worker[id].counted, s.total, min(s.total + 1, 4)), counted: true }
        end
      end
      first = 0
      if ast
        invariant_ast(:first_counts) { |s| implies(s.worker[first].done, s.total >= 1) }
      else
        invariant(:first_counts) { |s| s.worker[first].done.implies(s.total >= 1) }
      end
    end
  end

  def test_instance_numbers_are_verified_and_match_the_tracing_form
    ast = instance_numbers
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    without_source = lambda do |built|
      built.to_ir.slice("actions", "invariants").transform_values { |xs| xs.map { |x| x.except("source") } }
    end
    assert_equal without_source.(instance_numbers(ast: false)), without_source.(ast)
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
    message = /インスタンスの番号は、整数リテラル、プロセスのブロックの引数、整数の構築時の値で書きます/
    models = {
      "公開引数" => lambda do
        Fmspec.define(:numbers) do
          process(:worker, count: 2) { |_id| step(:a) { |_s| unchanged } }
          action(:look, i: 0..1) { |s, i| guard_ast { s.worker[i].done } }
        end
      end,
      "let_ast の名前" => lambda do
        Fmspec.define(:numbers) do
          state :k, int(0..1), initial: 0
          process(:worker, count: 2) { |_id| step(:a) { |_s| unchanged } }
          action(:look) do |s|
            k = let_ast { s.k }
            guard_ast { s.worker[k].done }
          end
        end
      end,
      "整数でない構築時の値" => lambda do
        Fmspec.define(:numbers) do
          process(:worker, count: 2) { |_id| step(:a) { |_s| unchanged } }
          which = :first
          invariant_ast(:x) { |s| s.worker[which].done }
        end
      end,
      "量化の束縛変数" => lambda do
        Fmspec.define(:numbers) do
          state :m, map_of(int(0..1), bool), initial: { 0 => false, 1 => false }
          process(:worker, count: 2) { |_id| step(:a) { |_s| unchanged } }
          invariant_ast(:x) { |s| forall(s.m) { |i| s.worker[i].done } }
        end
      end
    }
    models.each do |what, build|
      error = assert_raises(Fmspec::BuildError, what) { build.() }
      assert_match message, error.message, what
    end
  end

  # 条件のある goto。goto_ast の条件と行き先は、IRのプログラムカウンタの更新の、書いた順の ite の連なりに対応する。
  def gotos(ast: true)
    Fmspec.define(:gotos) do
      state :n, int(0..3), initial: 0
      process :worker, count: 2 do |_id|
        local :seen, bool, initial: false
        if ast
          step(:a) do |s|
            again = choose(:again, bool)
            goto_ast(:a) { again && s.n < 2 }
            goto_ast(:c) { s.seen }
            update_ast(:n) { ite(s.n < 3, s.n + 1, s.n) }
          end
        else
          step(:a) do |s|
            again = choose(:again, bool)
            goto :a, again & (s.n < 2)
            goto :c, s.seen
            update n: ite(s.n < 3, s.n + 1, s.n)
          end
        end
        step(:b) { |_s| update seen: true }
        step(:c) do |s|
          goto_ast(:b) { !s.seen }
          goto :done
        end
      end
    end
  end

  def test_gotos_are_verified_and_match_the_tracing_form
    ast = gotos
    checks = ast.ast_checks.select { |key, _| key.is_a?(Array) && key.first == :goto }
    assert_equal %w[worker[0].a worker[0].c worker[1].a worker[1].c], checks.keys.map(&:last).sort
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    tracing = gotos(ast: false)
    without_source = ->(built) { built.to_ir["actions"].map { |x| x.except("source") }.reject { |x| x["name"].end_with?(".c") } }
    assert_equal without_source.(tracing), without_source.(ast)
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
      /条件のある goto と goto_ast は一緒に書けません/ => lambda do
        build.() do |s|
          goto :b, s.seen
          goto_ast(:a) { s.seen }
        end
      end,
      /条件のない goto のあとに goto は書けません/ => lambda do
        build.() do |s|
          goto :b
          goto_ast(:a) { s.seen }
        end
      end,
      /goto の行き先 :x は、ステップの名前か :done です/ => -> { build.() { |s| goto_ast(:x) { s.seen } } },
      /goto_ast の引数は、行き先のステップの名前1つです/ => -> { build.() { |s| goto_ast("b") { s.seen } } },
      /goto の条件 の本体: bool の式が必要ですが、int の式です/ => lambda do
        Fmspec.define(:gotos) do
          process :worker, count: 1 do |_id|
            step(:a) { |_s| goto_ast(:a) { 1 } }
          end
        end
      end
    }
    cases.each do |pattern, run|
      error = assert_raises(Fmspec::BuildError, pattern.source) { run.call }
      assert_match pattern, error.message
    end
  end

  # 名前付きの式（let_ast）。後の let と式ブロックから名前で参照でき、遷移契約とプロセスのステップでも使える。
  def lets(ast: true)
    Fmspec.define(:lets) do
      state :n, int(0..5), initial: 0
      if ast
        action :add, k: 1..2 do |s, k|
          extra = choose(:extra, int(0..1))
          total = let_ast { s.n + k }
          more = let_ast { total + extra }
          guard_ast { more <= 5 }
          update_ast(:n) { more }
          ensures_ast(:grows) { |t| t.n == more }
        end
        process :worker, count: 1 do |_id|
          step(:a) do |s|
            half = let_ast { s.n / 2 }
            update_ast(:n) { ite(half > 0, half, s.n) }
          end
        end
      else
        action :add, k: 1..2 do |s, k|
          extra = choose(:extra, int(0..1))
          total = s.n + k
          more = total + extra
          guard more <= 5
          update n: more
          ensures(:grows) { |t| t.n.eq(more) }
        end
        process :worker, count: 1 do |_id|
          step(:a) do |s|
            half = s.n / 2
            update n: ite(half > 0, half, s.n)
          end
        end
      end
    end
  end

  def test_lets_are_verified_and_match_the_tracing_form
    ast = lets
    assert_equal [[:contract, "grows"], [:guard, "add"], [:update, "add", "n"], [:update, "worker[0].a", "n"]],
                 ast.ast_checks.keys.sort_by(&:inspect)
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    without_source = ->(built) { built.to_ir.slice("actions", "contracts").transform_values { |xs| xs.map { |x| x.except("source") } } }
    assert_equal without_source.(lets(ast: false)), without_source.(ast)
  end

  # 中核は、let の記録の式を代入した記録をIRと照らす。式を書き換えれば対応せず、名前が外側の名前や
  # ほかの let と重なれば、対応を定めていない構文として扱う。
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
        assert_raises(Fmspec::InternalError, what) { lets }.then { |e| assert_match(/構文木と対応しません/, e.message) }
      else
        assert_raises(Fmspec::InternalError, what) { lets }.then { |e| assert_match(/対応を定めていない構文/, e.message) }
      end
    end
  ensure
    Fmspec::ActionBuilder.define_method(:ast_records, original)
  end

  # rubocop:disable Lint/UselessAssignment, Lint/ShadowingOuterLocalVariable
  def test_let_ast_errors_are_reported
    cases = {
      /let_ast は、操作のブロックに `名前 = let_ast \{ 式 \}` の文として書きます/ => lambda do
        Fmspec.define(:lets) do
          state :n, int(0..5), initial: 0
          action :add do |s|
            let_ast { s.n }
            update_ast(:n) { s.n }
          end
        end
      end,
      /let_ast の式には、ブロック（量化や繰り返し）を書けません/ => lambda do
        Fmspec.define(:lets) do
          enum :node, :a, :b
          state :n, int(0..5), initial: 0
          action(:add) { |s| all = let_ast { forall(:node) { |j| j == :a } && s.n > 0 } }
        end
      end,
      /let_ast の式は、定義する名前 total を参照できません/ => lambda do
        Fmspec.define(:lets) do
          state :n, int(0..5), initial: 0
          action(:add) { |_s| total = let_ast { total } }
        end
      end,
      /let_ast で定義した total に、2回以上代入しています/ => lambda do
        Fmspec.define(:lets) do
          state :n, int(0..5), initial: 0
          action :add do |s|
            total = let_ast { s.n }
            total = let_ast { s.n + 1 }
            update_ast(:n) { total }
          end
        end
      end,
      /let_ast は引数を取りません/ => lambda do
        Fmspec.define(:lets) do
          state :n, int(0..5), initial: 0
          action(:add) { |s| total = let_ast(:x) { s.n } }
        end
      end,
      /let_ast は on_accept と on_reject の外に書きます/ => lambda do
        Fmspec.define(:lets) do
          state :n, int(0..5), initial: 0
          action :add do |s|
            accept_if_ast { s.n > 0 }
            on_accept { total = let_ast { s.n } }
          end
        end
      end,
      /束縛変数 total は、外側の名前と重なっています/ => lambda do
        Fmspec.define(:lets) do
          enum :node, :a, :b
          state :n, int(0..5), initial: 0
          action :add do |s|
            total = let_ast { s.n }
            guard_ast { forall(:node) { |total| total == :a } }
            update_ast(:n) { total }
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
  def junctions(ast: true)
    Fmspec.define(:junctions) do
      state :n, int(0..5), initial: 0
      state :on, bool, initial: false
      if ast
        action :step do |s|
          guard_ast { all(s.n > 0, s.n < 5, s.n != 2) }
          update_ast(:on) { any(s.on, s.n == 1, s.n == 4, all(s.on, s.n > 1, !s.on)) }
        end
      else
        action :step do |s|
          guard Fmspec.all(s.n > 0, s.n < 5, s.n.ne(2))
          update on: Fmspec.any(s.on, s.n.eq(1), s.n.eq(4), Fmspec.all(s.on, s.n > 1, s.on.not_))
        end
      end
    end
  end

  def test_junctions_are_verified_and_match_the_tracing_form
    ast = junctions
    assert(ast.ast_checks.values.all?("verified"), ast.ast_checks.inspect)
    without_source = ->(built) { built.to_ir["actions"].map { |x| x.except("source") } }
    assert_equal without_source.(junctions(ast: false)), without_source.(ast)
  end

  # 中核は、all と any の名前と、引数の並びをIRと照らし、引数が2個以下の呼び出しは対応を定めていない構文として扱う。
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
        assert_raises(Fmspec::InternalError, what) { junctions }.then { |e| assert_match(/構文木と対応しません/, e.message) }
      else
        assert_raises(Fmspec::InternalError, what) { junctions }.then { |e| assert_match(/対応を定めていない構文/, e.message) }
      end
    end
  ensure
    Fmspec::ActionBuilder.define_method(:ast_records, original)
  end

  def test_junction_errors_are_reported
    cases = {
      /all の引数は3個以上です（2個あります）。2個なら && で、1個なら式そのものを書きます/ => lambda do
        Fmspec.define(:junctions) do
          state :n, int(0..5), initial: 0
          action(:step) { |s| guard_ast { all(s.n > 0, s.n < 5) } }
        end
      end,
      /any の引数は3個以上です（1個あります）。2個なら \|\| で、1個なら式そのものを書きます/ => lambda do
        Fmspec.define(:junctions) do
          state :n, int(0..5), initial: 0
          action(:step) { |s| guard_ast { any(s.n > 0) } }
        end
      end,
      /any にはブロックを付けられません/ => lambda do
        Fmspec.define(:junctions) do
          state :n, int(0..5), initial: 0
          action :step do |s|
            guard_ast { any(s.n > 0, s.n < 5, s.n != 2) { true } }
          end
        end
      end,
      /引数展開とキーワード引数は使えません/ => lambda do
        Fmspec.define(:junctions) do
          state :n, int(0..5), initial: 0
          action :step do |s|
            guard_ast { all(*[s.n > 0, s.n < 5, s.n != 2]) }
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
      /ステップの式ブロックからプログラムカウンタ pc は参照できません/ => lambda do
        Fmspec.define(:steps) do
          state :n, int(0..3), initial: 0
          process :worker, count: 2 do |_id|
            step(:a) { |s| guard_ast { s.pc == :a } }
          end
        end
      end,
      /プロセスのブロックの引数 slot に代入しています/ => lambda do
        Fmspec.define(:steps) do
          state :n, int(0..3), initial: 0
          process :worker, count: 2 do |slot|
            slot += 0
            step(:a) { |s| guard_ast { s.n < slot } }
          end
        end
      end
    }
    cases.each do |message, build|
      error = assert_raises(Fmspec::BuildError) { build.() }
      assert_match message, error.message
    end
  end

  def test_models_without_invariant_ast_have_no_checks
    assert_equal({}, model { invariant(:i) { |s| s.n <= 3 } }.ast_checks)
  end
end
