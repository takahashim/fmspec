# frozen_string_literal: true

$LOAD_PATH.unshift(File.expand_path("../lib", __dir__))
require "minitest/autorun"
require "json"
require "fmspec/dsl"
require_relative "../reference/fmspec_reference"
require_relative "support/concrete_dsl"
require_relative "support/dsl_generator"
require "tmpdir"

# DSL が生成した IR が、仕様の式ブロックを具体的な値で評価したときの意味と一致することを確かめる。
#
# 同じブロックを、Fmspec.define（AST版の式ブロックの構文木から IR を組み立てる）と ConcreteDsl（式ブロックの構文木を
# 具体的な値で評価し直す。test/support/concrete_dsl.rb）の両方に渡す。IR は参照実装（reference/fmspec_reference.rb）で評価する。
# どちらも Fmspec の Expr と Builder を使わない。仕様は AST版で書き、式ブロックは Prism がソースを読むので、ファイルに書く。
#
# 初期状態と、ランダムな状態と引数のそれぞれで、次を比べる。
#
# - 状態変数の名前と型、列挙型のラベル、操作の名前と引数、不変条件と遷移契約の名前
# - 初期状態の集合
# - 不変条件と終端条件の結果（真、偽、評価エラーの種類）
# - 操作の結果（無効、有効なら遷移先と出力と遷移契約の結果、評価エラー）
#
# 評価エラーは、IR が報告した最初の失敗（箇所、状態変数、種類）が、具体的な実行で失敗した箇所の1つであることを確かめる。
# どの更新から先に評価するかは IR の組み立て方の選択で、利用者の書いた仕様の意味ではないからである。
# 同じ理由で、状態変数と操作は並びではなく名前で比べる。
#
# process、migration、responds、Fmspec.compose の展開も比べる。ConcreteDsl は、これらを IR に展開せずに評価する。
#
#   FMSPEC_DSL_SAMPLES  モデルごとに調べる状態の数（既定は60）
#   FMSPEC_DSL_FUZZ     ランダムに生成する仕様の数（既定は300）
#   FMSPEC_SEED         乱数の種（既定は1）
class DslConcreteTest < Minitest::Test
  SAMPLES = Integer(ENV.fetch("FMSPEC_DSL_SAMPLES", "60"))
  SEED = Integer(ENV.fetch("FMSPEC_SEED", "1"))
  FUZZ = Integer(ENV.fetch("FMSPEC_DSL_FUZZ", "300"))
  ARGS_PER_STATE = 6
  # 生成した仕様のブロック。生成したソースのファイルが、ここに登録する。
  GENERATED = {}
  T = ConcreteDsl::T

  # ---- 比較 ----

  def random_value(type, rng)
    case type
    when T::Int
      pick = [type.min, type.max, type.min + 1, type.max - 1].select { |v| v.between?(type.min, type.max) }
      rng.rand < 0.3 ? pick.sample(random: rng) : rng.rand(type.min..type.max)
    when T::Bool then rng.rand < 0.5
    when T::Enum then type.labels.sample(random: rng)
    when T::Tuple then type.items.map { |t| random_value(t, rng) }
    when T::Record then type.fields.transform_values { |t| random_value(t, rng) }
    when T::Option then rng.rand < 0.3 ? nil : ConcreteDsl::Some.new(random_value(type.inner, rng))
    when T::SetOf then type.elem.values.select { rng.rand < 0.4 }.to_set
    when T::MapOf then type.key.values.select { rng.rand < 0.4 }.to_h { |k| [k, random_value(type.value, rng)] }
    when T::ListOf then Array.new(rng.rand(0..type.max)) { random_value(type.elem, rng) }
    end
  end

  def invariant_result(ref, state, name)
    found = ref.failing_invariant(state, { invariants: [name] })
    return "true" unless found

    found[1] == false ? "false" : found[1].detail["kind"]
  end

  def contract_result(ref, action, state, transition, name)
    found = ref.failing_contract(action, state, transition, { contracts: [name] })
    return "true" unless found

    found[1] == false ? "false" : found[1].detail["kind"]
  end

  # `fm` は Fmspec の仕様、`cm` は同じブロックを ConcreteDsl で定義した仕様。
  def compare(label, fm, cm, seed: SEED)
    ir = fm.to_ir
    ref = FmspecReference::Model.new(ir)
    rng = Random.new(seed)
    enums = cm.enums
    names = ir["states"].map { |s| s["name"] }
    types = ir["states"].map { |s| T.from_ir(s["type"], enums) }
    context = ->(extra = "") { "#{label}\n#{JSON.generate(ir)}\n#{extra}" }

    # 宣言。状態変数と操作の並びは IR の組み立て方の選択なので、名前で比べる。
    assert_equal names.sort, cm.state_names.sort, context.()
    ir["states"].each { |s| assert_equal s["type"], cm.var_type(s["name"]).to_ir, context.(s["name"]) }
    (ir["enums"] || []).each do |e|
      assert_equal e["variants"], enums.fetch(e["name"]).labels.map(&:to_s), context.("列挙型 #{e['name']}")
    end
    actions = cm.actions.to_h { |a| [a.name, a] }
    assert_equal ir["actions"].map { |a| a["name"] }.sort, actions.keys.sort, context.()
    ir["actions"].each do |a|
      specs = actions.fetch(a["name"]).params
      assert_equal (a["params"] || []).map { |p| p["name"] }, specs.keys, context.(a["name"])
      (a["params"] || []).each do |p|
        spec = specs.fetch(p["name"])
        assert_equal p["type"], T.coerce(spec).to_ir, context.() unless spec.is_a?(ConcreteDsl::DomainAst)
      end
    end
    assert_equal((ir["invariants"] || []).map { |i| i["name"] }.sort, cm.invariant_names.sort, context.())
    assert_equal ir.key?("terminal"), cm.terminal?, context.()

    # 初期状態
    as_hash = ->(row) { names.zip(row).to_h }
    json_row = ->(row) { types.zip(row).map { |t, v| t.to_json(v) } }
    ref_initial = ref.initials.map { |st| ir["states"].each_with_index.map { |s, i| ref.json_value(s["type"], st[i]) } }
    cm_initial = cm.initial_states.map { |st| json_row.(names.map { |n| st.fetch(n) }) }
    assert_equal ref_initial.sort_by(&:to_s), cm_initial.sort_by(&:to_s), context.("初期状態")

    rows = cm.initial_states.map { |st| names.map { |n| st.fetch(n) } } +
           Array.new(SAMPLES) { types.map { |t| random_value(t, rng) } }
    checked = Hash.new(0)
    rows.each do |row|
      json = json_row.(row)
      state = ref.state_from_json(json)
      at = ->(extra) { context.("状態 #{JSON.generate(json)}\n#{extra}") }

      cm.invariant_names.each do |name|
        assert_equal invariant_result(ref, state, name), cm.invariant_result(name, as_hash.(row)), at.("不変条件 #{name}")
      end
      if cm.terminal?
        expected = begin
          ref.terminal?(state) ? "true" : "false"
        rescue FmspecReference::EvalError => e
          e.detail["kind"]
        end
        assert_equal expected, cm.terminal_result(as_hash.(row)), at.("終端条件")
      end

      ir["actions"].each do |action|
        ca = actions.fetch(action["name"])
        bindings = (action["params"] || []) + (action["choices"] || [])
        btypes = bindings.map { |b| T.from_ir(b["type"], enums) }
        n_params = (action["params"] || []).length
        ARGS_PER_STATE.times do
          values = btypes.map { |t| random_value(t, rng) }
          bjson = btypes.zip(values).map { |t, v| t.to_json(v) }
          refs = bindings.zip(bjson).map { |b, j| ref.from_json(b["type"], j) }
          params = refs.take(n_params)
          choices = refs.drop(n_params)
          where = at.("操作 #{action['name']} 引数 #{JSON.generate(bjson)}")

          expected = begin
            step = ref.step(action, params, choices, state)
            step.nil? ? [:invalid] : [:ok, step]
          rescue FmspecReference::StepError => e
            [:error, [e.property["site"], e.property["target"] || "", e.property["error"]["kind"]]]
          end
          by_name = bindings.map { |b| b["name"] }.zip(values)
          actual = ca.run(as_hash.(row), by_name.take(n_params).to_h, by_name.drop(n_params).to_h)
          assert_equal expected[0], actual[0], -> { "#{where}\nIR: #{expected.inspect}\n具体的な実行: #{actual.inspect}" }
          checked[expected[0]] += 1
          case expected[0]
          when :error
            assert_includes actual[1], expected[1], where
          when :ok
            nxt, out = expected[1]
            next_json = ir["states"].each_with_index.map { |s, i| ref.json_value(s["type"], nxt[i]) }
            assert_equal next_json, json_row.(names.map { |n| actual[1].fetch(n) }), where
            if action["output"]
              out_type = T.from_ir(action["output"]["type"], enums)
              assert_equal ref.json_value(action["output"]["type"], out), out_type.to_json(actual[2]), where
            end
            transition = { "params" => params, "choices" => choices, "state" => nxt, "output" => out }
            contracts = (ir["contracts"] || []).select { |c| c["action"] == action["name"] }
            assert_equal contracts.map { |c| c["name"] }.sort, actual[3].keys.sort, where
            contracts.each do |c|
              assert_equal contract_result(ref, action, state, transition, c["name"]), actual[3].fetch(c["name"]),
                           "#{where}\n遷移契約 #{c['name']}"
            end
          end
        end
      end
    end
    checked
  end

  # Fmspec と ConcreteDsl で、同じブロックから仕様を定義して比べる。
  def compare_block(label, block, seed: SEED) = compare(label, Fmspec.define(label, &block), ConcreteDsl.define(&block), seed: seed)

  # ---- 仕様 ----

  SPECS = {
    tickets: proc do
      state :sold, int(0..4), initial: 0
      constant :capacity, 3

      action :purchase, quantity: 1..2 do |s, quantity|
        guard { s.sold + quantity <= const(:capacity) }
        update(:sold) { s.sold + quantity }
      end

      action :cancel do |s|
        guard { s.sold > 0 }
        update(:sold) { s.sold - 1 }
      end

      invariant(:capacity_respected) { |s| s.sold <= const(:capacity) }
    end,

    responder: proc do
      result = enum(:result, :success, :forbidden)
      state :x, int(0..0), initial: 0

      action :request, id: 7..7 do |_s, _id|
        allowed = choose(bool)
        returns(result) { allowed ? :success : :forbidden }
        ensures(:succeeds) { |_after, out| out == :success }
      end
    end,

    cancel: proc do
      order = enum(:order, :open, :cancelled)
      outcome = enum(:outcome, :success, :forbidden)
      state :owner, int(0..1), initial_in: 0..1
      state :order, order, initial: :open

      action :cancel, user: 0..1 do |s, user|
        accept_if { s.owner == user && s.order == :open }
        on_accept do
          update(:order) { :cancelled }
          returns(outcome) { :success }
        end
        on_reject do
          unchanged
          returns(outcome) { :forbidden }
        end
        ensures(:only_owner) { |after, out| implies(out == :success, after.order == :cancelled) }
      end
    end,

    basket: proc do
      item = enum(:item, :apple, :bread, :milk)
      state :items, set_of(item), initial: Set[]
      state :other, set_of(item), initial_in: [Set[], Set[:milk]]

      action :add, x: item do |s, x|
        guard { !s.items.include?(x) }
        update(:items) { s.items.add(x) }
      end

      action :drop, x: domain { |s| s.items } do |s, x|
        update(:items) { s.items.delete(x) }
      end

      action :merge do |s|
        guard { s.items.size < 3 }
        guard { s.items.intersection(s.other).empty? }
        update(:items) { s.items.union(s.other) }
        update(:other) { s.items.difference(s.other) }
      end

      action :refill do |s|
        update(:other) { s.other.empty? ? Set[:bread, :milk] : s.other.delete(:milk) }
      end

      invariant(:small) { |s| s.items.size <= 2 }
      invariant(:no_milk_alone) { |s| implies(s.items.include?(:milk), exists(s.items) { |y| y != :milk }) }
      invariant(:other_within) { |s| s.other.subset?(s.items) }
      invariant(:items_within) { |s| s.items.subset?(s.other) }
      invariant(:sum) { |s| s.items.difference(s.other).size + s.other.size == s.items.union(s.other).size }
      invariant(:literal) { |s| Set[:milk] != s.other }
    end,

    seats: proc do
      user = enum(:user, :ann, :bob, :cat)
      state :waiting, set_of(user), initial: Set[:ann, :bob, :cat]
      state :seated, list_of(user, max: 2), initial: []

      action :seat, u: domain { |s| s.waiting } do |s, u|
        update(:waiting) { s.waiting.delete(u) }
        update(:seated) { s.seated.push(u) }
      end

      action :swap, out: domain { |s| s.seated }, inn: domain { |s, out| s.waiting.delete(out) } do |s, out, inn|
        guard { s.seated.size == 2 }
        update(:seated) { s.seated[0] == out ? s.seated.pop.pop.push(inn).push(s.seated[1]) : s.seated.pop.push(inn) }
        update(:waiting) { s.waiting.delete(inn).add(out) }
      end

      action :leave do |s|
        update(:seated) { s.seated.shift }
        update(:waiting) { s.waiting.add(s.seated.first) }
      end

      action :pop do |s|
        guard { !s.seated.empty? }
        update(:seated) { s.seated.pop }
        update(:waiting) { s.waiting.add(s.seated.last) }
      end

      action :pick do |s|
        u = choose(domain { s.waiting })
        update(:waiting) { s.waiting.delete(u) }
        update(:seated) { s.seated.push(u) }
      end

      invariant(:disjoint) { |s| forall(s.seated) { |u| !s.waiting.include?(u) } }
      invariant(:second) { |s| s.seated[1] != :cat }
    end,

    shapes: proc do
      user = enum(:user, :ann, :bob)
      state :pos, record(x: int(0..2), y: int(0..2)), initial: { x: 0, y: 0 }
      state :holder, option(user), initial: nil
      state :pair, tuple(int(0..1), bool), initial: [0, false]
      state :credit, map_of(user, int(0..3)), initial: { ann: 1 }

      action :right do |s|
        update(:pos) { { x: s.pos[:x] + 1, y: s.pos[:y] } }
      end

      action :take, u: user do |s, u|
        guard { s.holder == nil }
        update(:holder) { some(u) }
        update(:credit) { s.credit.put(u, s.credit[u] + 1) }
      end

      action :give do |s|
        guard { s.holder.some? }
        update(:holder) { nil }
        update(:credit) { s.credit.delete(s.holder.unwrap) }
      end

      action :flip do |s|
        update(:pair) { [1 - s.pair[0], !s.pair[1]] }
        returns(int(0..1)) { s.pair[0] * 2 }
      end

      action :grab, u: user do |s, u|
        update(:holder) { some(u) }
        returns { s.credit.key?(u) }
        ensures(:held) { |after, had| after.holder == some(u) && had == s.credit.keys.include?(u) }
      end

      invariant(:diag) { |s| s.pos[:x] >= s.pos[:y] }
      invariant(:holder_has_credit) { |s| s.holder.none? || s.credit.key?(s.holder.unwrap) }
      invariant(:credit_small) { |s| forall(s.credit) { |u| s.credit[u] < 3 } }
      invariant(:origin) { |s| s.pos != { y: 0, x: 0 } || s.pair == [0, false] }
    end,

    arithmetic: proc do
      color = enum(:color, :red, :green)
      state :a, color, initial_in: color
      state :b, color, initial_in: color
      state :n, int(-3..3), initial_in: 0..1
      ghost :count, int(0..2), initial: 0
      constant :menu, set_of(color), Set[:red]
      limit = 2
      initially { |s| s.a != s.b }
      define(:inverse) { |x| 10 / x }
      define(:positive) { |x| inverse(x) > 0 }
      define(:either) { |x, y| x > 0 ? x : y }

      action :step, d: -2..2 do |s, d|
        guard { s.n != 0 && inverse(s.n) > d }
        update(:n) { (s.n * d) % 4 - 1 }
        update(:count) { min(s.count + 1, limit) }
      end

      action :neg do |s|
        update(:n) { 0 - s.n }
        preserves :a, :b
      end

      action :div, d: -2..2 do |s, d|
        q = expr { s.n / d }
        update(:n) { max(q, -3) }
      end

      action :lazy, d: -1..1 do |s, d|
        ratio = expr { 1 / d }
        twice = expr { d == 0 ? 0 : ratio + d }
        guard { s.n == 0 || twice >= 0 }
        update(:count) { d == 0 ? s.count : 0 }
      end

      action :paint, c: color do |s, c|
        guard { exists(:color) { |k| k == c && const(:menu).include?(k) } }
        update(:a) { c }
      end

      invariant(:bounded) { |s| s.n >= -3 && s.n <= 3 }
      invariant(:definition_lazy) { |s| implies(s.n != 0, positive(s.n) || s.n < 0) }
      invariant(:forall_colors) { |s| forall(:color) { |k| implies(k == s.a, s.n + 1 != 4) } }
      invariant(:any_all) { |s| any(s.a == :red, 1 / s.n > 0, false) && all(s.count >= 0, implies(s.n > 0, s.n < 4), true) }
      invariant(:pending) { |s| exists(const(:menu)) { |k| 1 / s.n > 0 } || forall(:color) { |k| 10 / s.n < 5 } }
      invariant(:arguments_lazy) { |s| either(s.n + 1, 1 / s.n) != 9 }
      invariant(:deferred) { |s| forall(:color) { |k| k == s.a ? 1 / s.n > 0 : s.n < 0 } }
      terminal { |s| s.count == limit && s.n % 2 == 1 }
    end,

    failures: proc do
      bit = int(0..1)
      state :l, list_of(bit, max: 1), initial: [1]
      state :m, map_of(bit, bit), initial: { 0 => 1 }
      state :o, option(bit), initial: nil
      state :t, tuple(bit, bit), initial: [0, 0]

      action :at, i: -1..2 do |s, i|
        update(:t) { [s.l[i], s.m[i]] }
      end

      action :push, x: -1..2 do |s, x|
        update(:l) { s.l.push(x) }
        update(:m) { s.m.put(x, x + 1) }
      end

      action :unwrap do |s|
        update(:t) { [s.o.unwrap, 0] }
        update(:o) { some(2) }
      end

      action :empty do |s|
        update(:l) { s.l.pop.pop }
        returns { s.l.first }
      end

      action :set_out, x: -1..2 do |s, x|
        update(:m) { s.m.put(0, x) }
        update(:t) { [x, s.t[1] + 2] }
      end

      action :overflow, x: -1..1 do |s, x|
        update(:o) { x == 0 ? nil : some(x * 4_611_686_018_427_387_904 * 2) }
      end

      invariant(:first) { |s| s.l.first == 1 }
      invariant(:missing) { |s| s.m[1] == 0 }
      invariant(:literal_left) { |s| Set[s.l.size + 1] != s.m.keys }
    end,

    # modifies と such_that。such_that は、更新式（受理と拒否の枝を含む）を代入した遷移後の状態で評価する。
    contracts: proc do
      state :count, int(0..3), initial: 0
      state :other, int(-1..3), initial: 0
      state :flag, bool, initial: false

      action :reserve, k: 0..1 do |s, k|
        guard { s.other != -1 }
        modifies :count, :flag
        accept_if { k == 1 }
        on_accept { update(:other) { s.other + 2 } }
        such_that { |t| t.count > s.count && (t.flag || 6 / s.other >= t.other) }
      end

      action :settle do |s|
        modifies :other
        such_that { |t| t.other == s.count - 1 || (t.other > 2 && s.flag) }
      end

      action :clear, d: 0..1 do |s, d|
        guard { s.count / d >= 0 }
        modifies :count
        update(:flag) { false }
        such_that { |t| t.count < s.count && !t.flag }
        ensures(:dropped) { |t| t.count < s.count }
        preserves :other
      end
    end,

    # 以下は、process、migration、responds の展開。
    processes: proc do
      state :count, int(0..3), initial: 0
      state :flag, bool, initial: false

      process :incr, count: 2 do |id|
        local :seen, int(0..3), initial_in: 0..1
        step(:load) do |s|
          update(:seen) { s.count }
          ensures(:loaded) { |after| after.seen == s.count }
        end
        step(:store) do |s|
          guard { 3 / (s.seen - 1) != 7 }
          update(:count) { s.seen + 1 }
          goto(:load) { s.count / (s.seen - 2) > 0 }
          goto(:done) { s.flag }
          preserves :flag
        end
        step(:check) do |s|
          accept_if { s.count == id + 1 }
          on_accept { update(:flag) { true } }
          on_reject { update(:seen) { 0 } }
          goto :load
        end
      end

      invariant(:no_lost_update) { |s| implies(s.incr.all? { |w| w.done }, s.count == 2) }
      invariant(:some_loaded) { |s| s.incr.any? { |w, i| w.seen == i } || s.incr[1].pc == :check }
      invariant(:counted) { |s| s.incr.count { |w| w.pc != :load } <= 1 + (1 / s.count) }
    end,

    crash_restart: proc do
      state :charges, int(0..2), initial: 0
      state :paid, bool, initial: false

      process :job, count: 2, crash: :restart, max_crashes: 2 do |id|
        local :attempt, int(0..2), initial_in: 0..1
        local :key, int(0..3), initial: id, durable: true
        step(:charge) do |s|
          update(:charges) { min(s.charges + 1, 2) }
          update(:attempt) { s.attempt + 1 }
        end
        step(:save) { |_s| update(:paid) { true } }
        step(:finish) { |s| guard { s.paid } }
        on_crash do |s|
          lost = choose(bool)
          guard { s.charges < 2 || lost }
          update(:paid) { lost ? false : s.paid }
          ensures(:cleared) { |after| implies(lost, !after.paid) }
        end
      end

      invariant(:once) { |s| s.charges <= 1 + s.job[0].crashes }
      invariant(:keys) { |s| s.job.all? { |j, i| j.key == i } }
    end,

    crash_retries: proc do
      state :sent, int(0..3), initial: 0

      process :mail, crash: :restart, retries: 1, crash_at: %i[send ack] do
        local :tries, int(0..2), initial: 0
        step(:send) { |s| update(:sent) { min(s.sent + 1, 3) } }
        step(:ack) { |s| update(:tries) { s.tries + 1 } }
      end

      invariant(:ended) { |s| implies(s.mail[0].crashed, s.mail[0].crashes == 1) }
    end,

    crash_abort: proc do
      state :holder, int(-1..1), initial: -1
      state :count, int(0..2), initial: 0

      process :worker, count: 2, crash: :abort do |id|
        step(:lock) do |s|
          guard { s.holder == -1 }
          update(:holder) { id }
        end
        step(:work) { |s| update(:count) { s.count + 1 } }
        step(:unlock) { |_s| update(:holder) { -1 } }
        on_crash do |s|
          update(:holder) { s.holder == id ? -1 : s.holder }
          preserves :count
        end
      end

      invariant(:exclusive) { |s| s.worker.count { |w| w.pc == :work } <= 1 }
      invariant(:released) { |s| implies(s.worker.all? { |w| w.done || w.crashed }, s.holder == -1) }
    end,

    migration: proc do
      state :old_name, int(0..2), initial: 1
      state :new_name, int(-1..2), initial: -1
      state :instances, int(0..2), initial: 0
      state :backfilled, bool, initial: false

      migration :rename, phases: %i[initial expand dual_write backfilled contracted] do
        advance(:expand) { |_s| update(:new_name) { -1 } }
        advance(:dual_write) do |s|
          guard { s.instances == 2 }
          ensures(:wrote) { |after| after.new_name == s.new_name }
        end
        advance(:backfilled) do |s|
          guard { 2 / s.instances > 0 }
          update(:new_name) { s.old_name }
          update(:backfilled) { true }
          preserves :old_name
        end
        holds(:copied, during: %i[backfilled contracted]) { |s| s.new_name == s.old_name }
        holds(:ratio, during: %i[expand]) { |s| 2 / s.instances >= 1 }
      end

      action :deploy do |s|
        guard { s.rename.reached(:expand) && s.instances < 2 }
        update(:instances) { s.instances + 1 }
      end

      action :write, v: 0..2 do |s, v|
        update(:old_name) { v }
        update(:new_name) { s.rename.during(:dual_write, :backfilled, :contracted) ? v : s.new_name }
      end

      invariant(:phase_known) { |s| s.rename.phase != :contracted || s.backfilled }
    end,

    responds: proc do
      state :queued, bool, initial: false
      state :done, bool, initial: false
      state :failures, int(0..2), initial: 0

      action :enqueue do |s|
        guard { !s.queued }
        update(:queued) { true }
        update(:done) { false }
      end

      action :work do |s|
        guard { s.queued && !s.done }
        update(:done) { true }
      end

      action :fail do |s|
        guard { s.failures < 2 }
        update(:failures) { s.failures + 1 }
      end

      action(:idle) { |_s| unchanged }

      responds(:processed, within: 2, counting: %i[work fail]) do
        trigger :enqueue
        response { |s| s.done }
      end

      responds(:noticed, within: 0, on_terminal: :allowed) do
        trigger { |s| s.failures == 1 }
        response(:idle) { |s| 2 / (s.failures - 2) < 0 }
      end

      terminal { |s| s.done && 2 / s.failures > 0 }
    end,

    responds_process: proc do
      state :req, bool, initial: false

      process :server do
        step(:accept) { |_s| update(:req) { true } }
        step(:reply) { |_s| update(:req) { false } }
      end

      responds(:answered, within: 1) do
        trigger { |s| s.req }
        response :"server[0].reply"
      end
    end
  }.freeze

  # Fmspec.compose で合成する仕様。
  PARTS = {
    stock: proc do
      item = enum(:item, :apple, :bread)
      state :reserved, int(0..2), initial: 0
      state :items, set_of(item), initial: Set[]

      action :reserve, n: 1..2, x: item do |s, n, x|
        guard { s.reserved + n <= 2 }
        update(:reserved) { s.reserved + n }
        update(:items) { s.items.add(x) }
        ensures(:grew) { |after| after.reserved > s.reserved }
      end

      action :release do |s|
        update(:reserved) { s.reserved - 1 }
      end

      invariant(:bounded) { |s| s.reserved <= 2 }
      terminal { |s| s.reserved == 2 }

      responds(:restocked, within: 1, counting: [:release]) do
        trigger :reserve
        response { |s| s.reserved == 0 }
      end
    end,

    payment: proc do
      item = enum(:item, :apple, :bread)
      state :charged, int(0..2), initial_in: 0..1
      state :last, option(item), initial: nil

      action :charge, n: 1..2 do |s, n|
        ok = choose(bool)
        guard { 2 / (2 - s.charged) > 0 }
        accept_if { ok }
        on_accept do
          update(:charged) { s.charged + n }
          returns(bool) { true }
        end
        on_reject { returns(bool) { false } }
      end

      action :refund do |s|
        guard { s.charged > 0 }
        update(:charged) { s.charged - 1 }
      end

      initially { |s| s.last == nil }
      terminal { |s| s.charged >= 1 }
    end
  }.freeze

  COMPOSITIONS = {
    shop: [%i[stock payment], proc do
      sync :checkout, stock: :reserve, payment: :charge
      invariant(:charged_for_reserved) { |s| s.payment.charged == s.stock.reserved }
      initially { |s| s.stock.reserved <= s.payment.charged }
    end],
    # 同期しない合成。終端条件は、どちらの仕様も終端であること。
    loose: [%i[stock payment], nil],
    # 終端条件のない仕様（tickets）との合成は、終端条件を持たない。プロセスと有界応答性のある仕様も合成する。
    mixed: [%i[tickets responds_process], proc do
      terminal { |s| s.tickets.sold == 0 }
    end]
  }.freeze

  COMPOSITIONS.each do |name, (parts, block)|
    define_method("test_compose_#{name}") do
      sources = parts.to_h { |p| [p, PARTS[p] || SPECS.fetch(p)] }
      fm = Fmspec.compose(name, **sources.to_h { |p, b| [p, Fmspec.define(p, &b)] }, &block)
      cm = ConcreteDsl.compose(**sources.to_h { |p, b| [p, ConcreteDsl.define(&b)] }, &block)
      checked = compare(name, fm, cm)
      assert_operator checked.values.sum, :>, 0
    end
  end

  # DSL のソースをランダムに生成した仕様。AST版の式ブロックは Prism がソースを読むので、ファイルに書いてから読み込む。
  # 生成器は AST版の受け付ける書き方だけを生成するので、DSL が拒否する仕様はないはずである。
  # 拒否されたら、変換器が正しい仕様を拒否したか、生成器の誤りである。
  def test_random_specs
    rejected = Hash.new(0)
    checked = Hash.new(0)
    Dir.mktmpdir("fmspec-dsl") do |dir|
      FUZZ.times do |n|
        seed = (SEED * 5_000_011) + n
        lines = DslGenerator.new(seed).model
        path = File.join(dir, "spec_#{seed}.rb")
        File.write(path, "DslConcreteTest::GENERATED[#{seed}] = proc do\n#{lines.map { |l| "  #{l}" }.join("\n")}\nend\n")
        load path
        begin
          Fmspec.define(:"g#{seed}", &GENERATED.fetch(seed))
        rescue Fmspec::BuildError => e
          rejected["#{e.message}\n#{File.read(path)}"] += 1
          next
        end
        result = compare_block(:"g#{seed}", GENERATED.fetch(seed), seed: seed) rescue raise($!.class, "#{$!.message}\n#{File.read(path)}")
        result.each { |k, v| checked[k] += v }
      end
    end
    warn "結果の分布: #{checked}" if ENV["FMSPEC_DSL_VERBOSE"]
    assert_empty rejected.keys, "DSL が拒否した仕様: #{rejected.keys.first}"
    %i[ok invalid error].each { |k| assert_operator checked[k], :>, FUZZ, "結果の分布: #{checked}" }
  end

  SPECS.each do |name, block|
    define_method("test_#{name}") do
      checked = compare_block(name, block)
      assert_operator checked.values.sum, :>, 0
    end
  end
end
