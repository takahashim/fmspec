# frozen_string_literal: true

module Fmspec
  # 仕様。`Fmspec.define` が作る。型付きIRを持ち、検査はエンジン（native extension）が行う。
  class Model
    attr_reader :name
    # Ghost State として宣言した状態変数の名前。
    attr_reader :ghosts

    # 並行するプロセス。プロセス名から、インスタンスの数（:count）とステップの名前の配列（:steps）への Hash。
    attr_reader :processes

    # `with` で上書きした定数の値。定数の名前（Symbol）から値への Hash。
    attr_reader :overrides

    def initialize(name, ir, ghosts: [], processes: {}, definition: nil, overrides: {}, ast_checks: {}, reach_ir: nil, leads: [],
                   such_that_checks: {})
      @name = name
      @such_that_checks = Model.deep_freeze(such_that_checks)
      @leads = leads.dup.freeze
      @reach_ir = reach_ir && Model.deep_freeze(reach_ir)
      @reachability = nil
      @ast_checks = ast_checks.dup.freeze
      @definition = definition
      @overrides = overrides.dup.freeze
      @ir = Model.deep_freeze(ir)
      @ghosts = ghosts.dup.freeze
      @processes = Model.deep_freeze(processes.transform_values(&:dup))
      @native = nil
    end

    # invariant の宣言ごとの、構文木とIRの対応の検査の結果。不変条件の名前から "verified"（中核の検証済みの検査で
    # 対応を確かめた）への Hash。対応を確かめられない宣言があれば、モデルを組み立てずに InternalError にする。
    attr_reader :ast_checks

    # 生成したIR（Hash）。エンジンに渡すものと同じ内容である。
    def to_ir = @ir

    def to_json(*) = JSON.generate(@ir)

    # モデルのdigest。トレースと証明書に記録される。
    def digest = describe.fetch("model_digest")

    # モデルの初期状態の一覧。状態変数の名前（文字列）から値のJSONへの Hash の配列。
    def initial_states = JSON.parse(native.initial_states)

    # モデル検査（仕様書 §8）。到達できるすべての状態と有効な遷移を、幅優先探索で検査する。
    #
    #   max_states      保持する異なる状態の数の上限。超える場合は :inconclusive
    #   max_depth       深さ（初期状態からの遷移数）の上限。上限より深い状態が残る場合は :inconclusive
    #   max_time_ms     探索と証拠の検査の時間の上限（ミリ秒）。超える場合は :inconclusive
    #   max_check_cost  判定ゲートが証拠の検査にかける評価回数の上限。見積もりが超える場合は :inconclusive
    #   deadlock        非終端のデッドロックを検査する
    #   actions、invariants、contracts   対象の名前の配列。省略時はすべて
    #   certificate     真なら、受理された証明書を結果に含める
    #   symmetry        偽なら、宣言した対称性による削減を使わない（既定は、宣言があれば使う）
    #   max_eval_depth  再帰的な定義の呼び出しの入れ子の深さの上限（1〜4096、既定 256）。超える場合は :inconclusive
    #   max_eval_calls  1つの式の評価で、再帰的な定義の本体を評価する回数の上限（既定 1000万）。超える場合は :inconclusive
    def check(max_states: nil, max_depth: nil, max_time_ms: nil, max_check_cost: nil, certificate: false, symmetry: nil,
              max_eval_depth: nil, max_eval_calls: nil, **conditions)
      options = condition_options(conditions)
      eval_options(options, max_eval_depth, max_eval_calls)
      options["symmetry"] = symmetry unless symmetry.nil?
      options["max_states"] = max_states if max_states
      options["max_depth"] = max_depth if max_depth
      options["max_time_ms"] = max_time_ms if max_time_ms
      options["max_check_cost"] = max_check_cost if max_check_cost
      options["certificate"] = true if certificate
      result(native.check(JSON.generate(options)))
    end

    # 到達できることの検査（docs/plans/reachability.md）。`reachable` の宣言ごとに、述語が真になる状態に到達できるかを、
    # 述語の否定を不変条件とするモデルの検査で判定する。結果は、宣言の名前から Reachability への Hash である。
    #
    #   :reached      到達できる。`trace` は、最短のトレース（判定ゲートが再生して確かめた違反のトレース）
    #   :unreachable  探索が完走し、到達できる状態のどれでも述語が偽である（証明書を判定ゲートが検査した）
    #   :unknown      状態数、深さ、時間の上限などで、どちらとも言えない
    #   :error        到達する途中で、操作か述語の評価が失敗した
    #
    # `names` は対象の名前の配列（省略時はすべて）。ほかのオプションは `check` と同じ（`deadlock`、`actions`、
    # `invariants`、`contracts` を除く）。安全性の判定（`check`）は、`reachable` に左右されない。
    def reachability(names = nil, **options)
      return {} if @reach_ir.nil?

      known = @reach_ir["invariants"].map { |i| i["name"] }.grep(/\Areachable\./).map { |n| n.delete_prefix("reachable.") }
      wanted = names ? Array(names).map(&:to_s) : known
      unknown = wanted - known
      raise ArgumentError, Fmspec::Messages.t(:"model.reachable_that_was_not_declared", unknown: unknown.join(', ')) unless unknown.empty?

      bad = options.keys & %i[deadlock actions invariants contracts certificate]
      raise ArgumentError, Fmspec::Messages.t(:"model.reachability_does_not_accept", bad: bad.join(', ')) unless bad.empty?

      probe = probe_model
      wanted.to_h do |name|
        result = probe.check(invariants: ["reachable.#{name}"], contracts: [], **{ symmetry: false }.merge(options))
        [name.to_sym, Reachability.new(name.to_sym, result)]
      end
    end

    # 含意の不変条件の前提に到達できるか（docs/plans/verification_improvements.md の項目13）。
    # `implies(p, q)` の形の不変条件は、`p` が真になる状態に到達しなければ、`q` を一度も確かめずに成り立つ。
    # 不変条件の式のいちばん外側が含意か、含意を要素に持つ `all`（`&&` でつないだもの）なら、その前提ごとに、
    # `reachable` と同じく前提の否定を不変条件とするモデルを検査する。結果は、名前から Reachability への Hash である。
    # 名前は、いちばん外側が含意なら不変条件の名前、`all` の要素なら `不変条件の名前[位置]`（位置は1から）。
    # 量化や `let` の内側の含意は対象にしない。オプションは `reachability` と同じ。
    def vacuity(**options)
      bad = options.keys & %i[deadlock actions invariants contracts certificate]
      raise ArgumentError, Fmspec::Messages.t(:"model.reachability_does_not_accept", bad: bad.join(', ')) unless bad.empty?

      premises = Model.premises(@ir["invariants"])
      return {} if premises.empty?

      probes = premises.each_with_index.map { |(_, premise), i| { "name" => "vacuity.#{i}", "expr" => { "not" => [premise] } } }
      probe = Model.new(@name, @ir.merge("invariants" => @ir["invariants"] + probes), ghosts: @ghosts, processes: @processes)
      premises.each_with_index.to_h do |(name, _), i|
        result = probe.check(invariants: ["vacuity.#{i}"], contracts: [], **{ symmetry: false }.merge(options))
        [name, Reachability.new(name, result)]
      end
    end

    # 不変条件の含意の前提。[名前, 前提の式] の配列。
    def self.premises(invariants)
      invariants.flat_map do |invariant|
        name = invariant["name"]
        expr = invariant["expr"]
        if expr.key?("implies")
          [[name.to_sym, expr["implies"][0]]]
        elsif expr.key?("all")
          expr["all"].each_with_index.filter_map { |e, i| [:"#{name}[#{i + 1}]", e["implies"][0]] if e.is_a?(Hash) && e.key?("implies") }
        else
          []
        end
      end
    end

    # such_that で書いた操作の契約が満たせるか（docs/plans/action_contracts.md）。操作の名前から Feasibility への Hash。
    #
    # 契約が満たせないとは、到達できる状態と、guard のブロックを満たす引数と内部選択で、modifies の状態変数の
    # どの値も such_that を満たさないことである。guard と違い、仕様の誤りとして報告する。操作ごとに、その状況でだけ
    # 有効になる操作と、それが実行されたことを持つ状態変数を加えたモデルを作り、`reachable` と同じく到達できるかを
    # 検査する。到達できなければ、判定ゲートが検査した「満たせる」である。オプションは `reachability` と同じ。
    def feasibility(names = nil, **options)
      bad = options.keys & %i[deadlock actions invariants contracts certificate]
      raise ArgumentError, Fmspec::Messages.t(:"model.reachability_does_not_accept", bad: bad.join(', ')) unless bad.empty?

      wanted = names ? Array(names).map(&:to_s) : @such_that_checks.keys
      unknown = wanted - @such_that_checks.keys
      raise ArgumentError, Fmspec::Messages.t(:"model.feasibility_undeclared", unknown: unknown.join(', ')) unless unknown.empty?

      wanted.to_h do |name|
        probe = Model.new(@name, Model.feasibility_probe(@ir, name, @such_that_checks.fetch(name)), ghosts: @ghosts, processes: @processes)
        result = probe.check(invariants: [FEASIBLE], contracts: [], **{ symmetry: false }.merge(options))
        [name.to_sym, Feasibility.new(name.to_sym, result)]
      end
    end

    FEASIBLE = "feasible"

    # 操作 `name` の契約が満たせない状況に到達すると破れる不変条件 "feasible" を持つ IR。
    # 状態変数 `操作.infeasible`（初期値は偽）と、それを真にする操作 `操作.infeasible` を加える。加える操作は、元の操作の
    # 公開引数と内部選択（modifies の内部選択を除く）を持ち、guard のブロックが真で、modifies のどの値でも条件が偽のときに
    # 有効である。元の操作は変えないので、到達できる状態は、加えた状態変数のほかは変わらない。
    def self.feasibility_probe(ir, name, such_that_check)
      action = ir["actions"].find { |a| a["name"] == name }
      dropped = such_that_check["choices"]
      kept = action["choices"].each_index.reject { |i| dropped.include?(i) }
      renumber = kept.each_with_index.to_h
      locals = dropped.to_h { |i| [i, action["choices"][i]["name"]] }
      # 条件の中の modifies の内部選択を量化の変数にし、ほかの内部選択の番号を詰める。
      rewrite = lambda do |node|
        case node
        when Array then node.map(&rewrite)
        when Hash
          if node.length == 1 && node.key?("choice")
            i = node["choice"]
            next locals.key?(i) ? { "local" => locals[i] } : { "choice" => renumber.fetch(i) }
          end
          node.transform_values(&rewrite)
        else node
        end
      end
      none = dropped.reverse.reduce({ "not" => [rewrite.(such_that_check["condition"])] }) do |body, i|
        { "forall" => { "name" => locals[i], "type" => action["choices"][i]["type"], "body" => body } }
      end
      index = ir["states"].length
      flag = { "var" => index }
      guard = [{ "not" => [flag] }]
      guard << rewrite.(such_that_check["guard"]) if such_that_check["guard"]
      guard << none
      probe = {
        "name" => "#{name}.infeasible",
        "params" => action["params"],
        "choices" => kept.map { |i| action["choices"][i].merge(action["choices"][i].key?("in") ? { "in" => rewrite.(action["choices"][i]["in"]) } : {}) },
        "guard" => { "all" => guard },
        "updates" => [{ "target" => index, "expr" => { "bool" => true } }]
      }
      probe["source"] = action["source"] if action["source"]
      ir.merge(
        "states" => ir["states"] + [{ "id" => index, "name" => "#{name}.infeasible", "type" => { "bool" => {} }, "initial" => { "bool" => false } }],
        "actions" => ir["actions"] + [probe],
        "invariants" => (ir["invariants"] || []) + [{ "name" => FEASIBLE, "expr" => { "not" => [flag] } }]
      )
    end

    # 上限のない応答 `leads_to` の反例探索（docs/plans/liveness.md の段階1）。到達可能な状態と遷移のグラフの上で、
    # トリガーのあとに応答が真にならない公平な実行（閉路か、有効な遷移のない状態で終わる有限の実行）を探す。
    # 宣言の名前から `Liveness::Result` への Hash を返す。探索器の報告で、判定ゲートが検査した値ではない。
    #
    # `names` は対象の名前の配列（省略時はすべて）。`max_states`、`max_time_ms`、`max_eval_depth`、`max_eval_calls` は
    # `check` と同じ。
    def liveness(names = nil, max_states: nil, max_time_ms: nil, max_eval_depth: nil, max_eval_calls: nil)
      wanted = names ? Array(names).map(&:to_sym) : @leads.map { |l| l[:name] }
      unknown = wanted - @leads.map { |l| l[:name] }
      raise ArgumentError, Fmspec::Messages.t(:"model.leads_to_that_was_not_declared", unknown: unknown.join(', ')) unless unknown.empty?

      wanted.to_h do |name|
        spec = @leads.find { |l| l[:name] == name }
        options = { "trigger" => "leads_to.#{name}.trigger", "response" => "leads_to.#{name}.response",
                    "fair" => spec[:fair] }
        options["max_states"] = max_states if max_states
        options["max_time_ms"] = max_time_ms if max_time_ms
        eval_options(options, max_eval_depth, max_eval_calls)
        body = TestRun.graph_body(probe_model.send(:native).liveness(JSON.generate(options)))
        [name, Liveness::Result.new(name, body)]
      end
    end

    # 一度も実行できない操作（docs/plans/reachability.md）。到達できるどの状態でも、その操作の有効な遷移がない。
    # guard が強すぎて、その操作に関する不変条件が一度も試されないまま `:verified` になっていないかを確かめる。
    #
    # 到達可能な状態と遷移のグラフを探索して数えた、探索器の報告である。判定ゲートが検査した値ではない
    # （`check` の判定とは別の扱い）。探索が上限（`max_states`、`max_time_ms`）で終わらなかったときは、
    # 実行できると分かっていない操作が残っていても「実行できない」とは言えないので、nil を返す。
    # `actions` で対象の操作を選べる。
    def dead_actions(actions: nil, max_states: nil, max_time_ms: nil, max_eval_depth: nil, max_eval_calls: nil)
      options = { "seen" => { "states" => [], "transitions" => [] } }
      options["actions"] = Array(actions).map(&:to_s) if actions
      options["max_states"] = max_states if max_states
      options["max_time_ms"] = max_time_ms if max_time_ms
      eval_options(options, max_eval_depth, max_eval_calls)
      body = TestRun.graph_body(native.coverage(JSON.generate(options)))
      return nil unless body["complete"]

      body["actions"].select { |a| a["reachable"].zero? }.map { |a| a["name"].to_sym }
    end

    # 仕様が意図どおりに働いているかを、一度に調べる（docs/plans/audit.md）。`check`、`dead_actions`、`reachability`、
    # `vacuity`、`feasibility`、`liveness` を実行し、所見を重さ別にまとめた `Audit` を返す。`ok?` は、反例などの失敗がないこと
    # （`strict: true` なら、実行できない操作や打ち切られた探索もないこと）。仕様の正しさの保証ではない。
    #
    # `max_states`、`max_time_ms`、`max_eval_depth`、`max_eval_calls` は、すべての検査に渡す。`check` だけに渡す条件
    # （`deadlock: true`、`symmetry:` など）は、そのまま書ける。
    def audit(strict: false, max_states: nil, max_time_ms: nil, max_eval_depth: nil, max_eval_calls: nil, **conditions)
      shared = { max_states: max_states, max_time_ms: max_time_ms, max_eval_depth: max_eval_depth,
                 max_eval_calls: max_eval_calls }.compact
      Audit.new(self, strict: strict, shared: shared, conditions: conditions)
    end

    # ランダムシミュレーション（仕様書 §9）。成功は :sampled で、網羅性の主張はない。
    # seed を省略すると無作為に選び、結果に記録する。`max_time_ms`、`max_eval_depth`、`max_eval_calls` は check と同じ。
    def simulate(traces: 100, max_steps: 100, seed: nil, max_time_ms: nil, max_eval_depth: nil, max_eval_calls: nil,
                 **conditions)
      options = condition_options(conditions)
      eval_options(options, max_eval_depth, max_eval_calls)
      options.merge!("traces" => traces, "max_steps" => max_steps, "seed" => seed || Random.new_seed % (2**64))
      options["max_time_ms"] = max_time_ms if max_time_ms
      result(native.simulate(JSON.generate(options)))
    end

    # 証明書（Hash またはJSON文字列）を、指定の検査条件で検査する。`max_check_cost`、`max_time_ms`、`max_eval_depth`、
    # `max_eval_calls` は check と同じ。
    #
    #   allow_other_model  真なら、model_digest が違う（別のモデルに対する）証明書も、このモデルの名前と型で読んで検査する。
    #                      偽（既定）なら、別のモデルに対する証明書は :rejected（読めない証拠）になる
    def verify_certificate(certificate, max_check_cost: nil, max_time_ms: nil, allow_other_model: false,
                           max_eval_depth: nil, max_eval_calls: nil, **conditions)
      certificate = JSON.generate(certificate) unless certificate.is_a?(String)
      options = condition_options(conditions)
      eval_options(options, max_eval_depth, max_eval_calls)
      options["max_check_cost"] = max_check_cost if max_check_cost
      options["max_time_ms"] = max_time_ms if max_time_ms
      options["allow_other_model"] = true if allow_other_model
      result(native.verify_certificate(certificate, JSON.generate(options)))
    end

    # トレース（Trace、Hash、またはJSON文字列）を、記録された検査条件で再生する。
    # `max_check_cost`、`allow_other_model`、`max_eval_depth`、`max_eval_calls` は verify_certificate と同じ。
    # 判定ゲートはトレースを区切らずに検査するので、時間の上限は受け付けず、割り込みは検査を終えてから伝わる。
    def replay(trace, max_check_cost: nil, allow_other_model: false, max_eval_depth: nil, max_eval_calls: nil)
      options = {}
      eval_options(options, max_eval_depth, max_eval_calls)
      options["max_check_cost"] = max_check_cost if max_check_cost
      options["allow_other_model"] = true if allow_other_model
      result(native.replay(trace_json(trace), JSON.generate(options)))
    end

    # モデル違反のトレースを、同じ違反を保ったまま短くする（仕様書 §10）。結果は局所最小である。
    # `attempts` は試す候補の数の上限、`max_time_ms` は縮小の時間の上限で、達したら縮小を打ち切り、
    # それまでに判定ゲートが受理したトレースを返す（`Result#shrink` に打ち切ったことを記録する）。
    # `max_check_cost` は元のトレースの検査の上限で、`allow_other_model` は verify_certificate と同じ。
    def shrink(trace, attempts: nil, max_time_ms: nil, max_check_cost: nil, allow_other_model: false,
               max_eval_depth: nil, max_eval_calls: nil)
      options = {}
      eval_options(options, max_eval_depth, max_eval_calls)
      options["attempts"] = attempts if attempts
      options["max_time_ms"] = max_time_ms if max_time_ms
      options["max_check_cost"] = max_check_cost if max_check_cost
      options["allow_other_model"] = true if allow_other_model
      result(native.shrink(trace_json(trace), JSON.generate(options)))
    end

    # 定数を上書きして、仕様を作り直す。`Fmspec.define` のブロックをもう一度実行する。
    # これまでの上書きに `overrides` を重ねる。値の型は、宣言した定数の型に合わなければならない。
    # `invariant` は初回に読んだソースを使う。ソースの変更を反映するには、仕様を再定義する。
    #
    #   Tickets.with(capacity: 4).check.verified?
    #
    # 結果は、その値のモデルについての判定である。定数のほかの値については何も主張しない。
    def with(**overrides)
      raise BuildError, Fmspec::Messages.t(:"model.was_not_defined_with_fmspec_define", name: name) unless @definition

      @definition.call(@overrides.merge(overrides.transform_keys(&:to_sym)))
    end

    # 定数の値の候補の直積について、組み合わせごとに `with` で作り直して検査する。
    # 候補は範囲か配列で書く。組み合わせ（Hash）と結果の対の配列を返す。順は候補の直積の順（最初の定数が最も遅く変わる）である。
    # ブロックを渡すと、作り直したモデルを受け取り、その戻り値を結果にする。既定は `check`。
    #
    #   Tickets.sweep(capacity: 2..4).each { |values, result| puts "#{values} #{result.status}" }
    #   Tickets.sweep(capacity: 2..4) { |m| m.check(deadlock: true) }
    #
    # 各結果は、その組み合わせのモデルについての判定であり、定数一般についての主張ではない。
    def sweep(**domains)
      raise ArgumentError, Fmspec::Messages.t(:"model.sweep_takes_at_least_one_constant") if domains.empty?

      names = domains.keys.map(&:to_sym)
      candidates = domains.map { |key, domain| sweep_candidates(key, domain) }
      candidates.first.product(*candidates.drop(1)).map do |combination|
        values = names.zip(combination).to_h
        model = with(**values)
        [values, block_given? ? yield(model) : model.check]
      end
    end

    # 実装との結合を宣言する（仕様書 §11.1）。ブロックの中で使うメソッドは Fmspec::Binding にある。
    def bind(&block) = Binding.new(self, &block)

    # binding の雛形のソースを返す。仕様の状態変数、操作、プロセスのステップを、実装に結合する場所として並べる。
    # 本体は `raise NotImplementedError` で、書き忘れた箇所は実行すると失敗する。`rails: true` なら
    # `Fmspec::Rails.bind`（fmspec-rails）の形にする。`const` は、仕様を入れた定数の名前。
    #
    #   puts Counter.binding_scaffold(const: "Counter", rails: true)
    def binding_scaffold(const: nil, rails: false) = BindingScaffold.render(self, const: const, rails: rails)

    # 純粋な遷移関数の実装との結合（Fmspec::FunctionBinding）。`test_function` で検査する。
    def bind_function(&block) = FunctionBinding.new(self, &block)

    # Model-Based Testing（仕様書 §11）。仕様から操作列を生成して実装に適用し、戻り値と観測を照合する。
    #
    #   cases    テストケースの数
    #   steps    1ケースの最大ステップ数
    #   seed     省略すると無作為に選び、結果に記録する
    #   replay   操作列（`TestResult#inputs`）か、モデル検査のトレース（`Result#trace`）。
    #            指定すると、生成せずにその操作列を1回だけ再実行する。並行するプロセスでは、反例のスケジュールの再現になる
    #   paths    操作列の配列。指定すると、生成せずに各操作列を1ケースとして再実行する。
    #            true なら `test_paths` で作る（steps が1経路の最大ステップ数）。探索を打ち切って作った経路
    #            （`TestPaths#complete?` が偽）では、全経路が成功しても :inconclusive（理由は :incomplete_paths）になる
    #   shrink   失敗した操作列を縮小する
    #   actions  対象の操作の名前の配列。省略時はすべて
    #   max_candidates  候補状態の数の上限。超える場合は :inconclusive
    #   invariants、contracts  違反を失敗として扱う不変条件と遷移契約の名前の配列。省略時はすべて。
    #                   空の配列 `[]` にすると、違反しても照合を続ける（違反の先の、仕様と実装の食い違いも探せる）。
    #                   仕様の違反そのものは `check` で調べる
    #   initial  `replay` で再実行するときの初期状態（`TestResult#initial`）。モデル検査のトレースを渡すときは、トレースの
    #            初期状態を使うので、指定しない
    #
    # 初期状態が複数あるモデルでは、ケースごとに初期状態を選び、binding の `setup` のブロックの第2引数
    # （`setup { |c, initial| ... }`）に渡す。`initial` は、状態変数の名前（Symbol）から値への Hash である。
    # 実装の最初の観測は、その初期状態と一致する必要がある。
    #
    # 結果の `coverage` で、テストが確実に通ったモデルの状態と遷移の割合を確かめられる。
    def test(binding, cases: 100, steps: 20, seed: nil, replay: nil, paths: nil, shrink: true, shrink_runs: 200,
             actions: nil, max_candidates: nil, invariants: nil, contracts: nil, initial: nil)
      raise ArgumentError, Fmspec::Messages.t(:"model.replay_and_paths_cannot_be_given") if replay && paths

      run = test_run(binding, cases: cases, steps: steps, seed: seed, shrink: shrink, shrink_runs: shrink_runs,
                              actions: actions, max_candidates: max_candidates, invariants: invariants, contracts: contracts)
      return run.replay(replay, initial: initial) if replay
      return run.run_paths(paths == true ? run.paths(max_steps: steps, max_states: nil) : paths) if paths

      run.run
    end

    # 純粋な遷移関数の実装を、実装の到達可能な状態を幅優先でたどって照合する。各状態で、モデルが全候補で
    # 有効とする入力をすべて試す。操作列を無作為に選ぶ `test` と違い、実装の状態を網羅する。
    #
    #   max_states      たどる状態（実装の状態と候補集合の組）の数の上限。超える場合は :inconclusive（理由は :max_states）
    #   max_depth       初期状態からの操作の数の上限。超える場合は :inconclusive（理由は :max_depth）
    #   actions         対象の操作の名前の配列。省略時はすべて
    #   max_candidates  候補状態の数の上限。超える場合は :inconclusive
    #
    # 結果の `cases` はたどった状態の数、`matched_steps` は照合した遷移の数である。
    def test_function(binding, max_states: 10_000, max_depth: nil, actions: nil, max_candidates: nil)
      unless binding.is_a?(FunctionBinding) && binding.model.equal?(self)
        raise ArgumentError, Fmspec::Messages.t(:"model.this_is_not_a_bind_function")
      end
      raise ArgumentError, Fmspec::Messages.t(:"model.max_states_must_be_an_integer") unless max_states.is_a?(Integer) && max_states >= 1
      raise ArgumentError, Fmspec::Messages.t(:"model.max_depth_must_be_an_integer") unless max_depth.nil? || (max_depth.is_a?(Integer) && max_depth >= 1)

      options = {}
      options["actions"] = Array(actions).map(&:to_s) if actions
      options["max_candidates"] = max_candidates if max_candidates
      FunctionTest.new(self, native, binding, options).run(max_states: max_states, max_depth: max_depth)
    end

    # テスト経路を作る（仕様書 §11.3）。到達可能な状態と入力の組を覆う操作列の配列（`TestPaths`）を返す。
    # 各操作列は `Model#test(binding, paths: ...)` で再実行できる。
    #
    #   max_steps    1経路の最大ステップ数
    #   max_states   到達可能な状態の探索の、状態数の上限
    #   max_time_ms  到達可能な状態の探索の、時間の上限（ミリ秒）。
    #                上限で探索を打ち切ると、`TestPaths#complete?` が偽になる
    #   actions      対象の操作の名前の配列。省略時はすべて
    #
    # binding が注入する内部選択は入力に含める。注入しない内部選択がある操作では、モデルが最初に列挙した
    # 遷移をたどる前提で経路を作るので、実装が別の遷移を選ぶと、その経路は :inconclusive（invalid_input）になる。
    def test_paths(binding, max_steps: 20, max_states: nil, max_time_ms: nil, actions: nil)
      raise ArgumentError, Fmspec::Messages.t(:"model.max_steps_must_be_an_integer") unless max_steps.is_a?(Integer) && max_steps >= 1

      test_run(binding, actions: actions).paths(max_steps: max_steps, max_states: max_states, max_time_ms: max_time_ms)
    end

    def inspect = "#<Fmspec::Model #{name}>"

    def self.deep_freeze(value)
      case value
      when Hash then value.each_value { |v| deep_freeze(v) }
      when Array then value.each { |v| deep_freeze(v) }
      end
      value.freeze
    end

    private

    def sweep_candidates(name, domain)
      unless domain.is_a?(Range) || domain.is_a?(Array)
        raise ArgumentError, Fmspec::Messages.t(:"model.the_candidates_of_constant_must_be", name: name, domain: domain.inspect)
      end
      raise ArgumentError, Fmspec::Messages.t(:"model.the_candidate_range_of_constant_has", name: name) if domain.is_a?(Range) && domain.end.nil?

      values = domain.to_a
      raise ArgumentError, Fmspec::Messages.t(:"model.the_candidates_of_constant_are_empty", name: name) if values.empty?

      values
    end

    # エンジンが検証したモデル。最初に使うときに読み込む。
    def native
      @native ||= begin
        loaded = Native::Model.load(to_json)
        if loaded.is_a?(String)
          body = JSON.parse(loaded)
          # 読み込みを実行できなかった（式を評価するスレッドを作れないなど）のは、モデルの誤りではない。
          raise InternalError, body.fetch("message") if body["status"] == "internal_error"

          raise InvalidModelError, body.fetch("message")
        end

        loaded
      end
    end

    def probe_model
      @reachability ||= Model.new(@name, @reach_ir, ghosts: @ghosts, processes: @processes)
    end

    def describe = JSON.parse(native.describe)

    def trace_json(trace)
      trace = trace.to_h if trace.is_a?(Trace)
      trace.is_a?(String) ? trace : JSON.generate(trace)
    end

    def test_run(binding, cases: 0, steps: 0, seed: nil, shrink: true, shrink_runs: 200, actions: nil, max_candidates: nil,
                 invariants: nil, contracts: nil)
      raise ArgumentError, Fmspec::Messages.t(:"model.this_is_not_a_binding_of") unless binding.is_a?(Binding) && binding.model.equal?(self)
      raise ArgumentError, Fmspec::Messages.t(:"model.check_a_bind_function_binding_with") if binding.is_a?(FunctionBinding)
      raise ArgumentError, Fmspec::Messages.t(:"model.cases_and_steps_must_be_integers") unless [cases, steps].all? { |n| n.is_a?(Integer) && n >= 0 }

      options = {}
      options["actions"] = Array(actions).map(&:to_s) if actions
      options["max_candidates"] = max_candidates if max_candidates
      options["invariants"] = Array(invariants).map(&:to_s) unless invariants.nil?
      options["contracts"] = Array(contracts).map(&:to_s) unless contracts.nil?
      TestRun.new(self, native, binding, cases: cases, steps: steps, seed: seed || Random.new_seed % (2**64),
                                         shrink: shrink, shrink_runs: shrink_runs, options: options)
    end

    # 式の評価の予算（docs/ir.md の「式の評価の予算」）。省略したものは既定の値になる。
    def eval_options(options, max_eval_depth, max_eval_calls)
      options["max_eval_depth"] = max_eval_depth if max_eval_depth
      options["max_eval_calls"] = max_eval_calls if max_eval_calls
      options
    end

    def condition_options(conditions)
      unknown = conditions.keys - %i[deadlock actions invariants contracts]
      raise ArgumentError, Fmspec::Messages.t(:"model.unknown_options", unknown: unknown.join(', ')) unless unknown.empty?

      options = {}
      options["deadlock"] = conditions[:deadlock] ? true : false if conditions.key?(:deadlock)
      %i[actions invariants contracts].each do |key|
        options[key.to_s] = Array(conditions[key]).map(&:to_s) if conditions[key]
      end
      options
    end

    def result(json)
      body = JSON.parse(json)
      raise ArgumentError, body["message"] if body["status"] == "usage_error"

      Result.new(body)
    end
  end
end
