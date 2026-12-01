# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"
require_relative "../reference/fmspec_reference"
require_relative "../reference/test/model_generator"
require_relative "../reference/test/composite_generator"

# 非決定性と部分観測のもとでの適合性判定（仕様書 §12.2、§17.2.1）。
class SessionTest < Minitest::Test
  # start を1回実行すると、同じ戻り値と観測値を持つ候補 A・B に分岐する。
  # A では approve だけ、B では cancel だけが有効。phase は観測できない。
  def workflow(ping: false, reveal: false)
    Fmspec.define(:workflow) do
      enum(:phase, :init, :a, :b)
      state :phase, enum(:phase, :init, :a, :b), initial: :init
      state :started, bool, initial: false
      state :shown, bool, initial: false

      action :start do |s|
        guard_ast { s.phase == :init }
        to_a = choose(:to_a, bool)
        update_ast(:phase) { ite(to_a, :a, :b) }
        update_ast(:started) { true }
      end

      action :approve do |s|
        guard_ast { s.phase == :a }
        unchanged
      end

      action :cancel do |s|
        guard_ast { s.phase == :b }
        unchanged
      end

      # 両候補に共通の自己ループ。
      if ping
        action :ping do |s|
          guard_ast { s.phase != :init }
        end
      end

      # phase を観測できる値に写す。
      if reveal
        action :reveal do |s|
          guard_ast { s.phase != :init }
          update_ast(:shown) { s.phase == :a }
        end
      end
    end
  end

  # 実装。start で A に入る。calls に、呼ばれた command を記録する。
  class Workflow
    attr_reader :started, :shown

    def initialize(calls, start_sets_flag: true)
      @calls = calls
      @started = false
      @shown = false
      @start_sets_flag = start_sets_flag
    end

    def call(name)
      @calls << name
      @started = @start_sets_flag if name == :start
      @shown = true if name == :reveal
      nil
    end
  end

  def binding_for(model, calls, **options)
    names = model.to_ir["actions"].map { |a| a["name"].to_sym }
    model.bind do
      setup { Workflow.new(calls, **options) }
      names.each { |name| command(name) { |w| w.call(name) } }
      observe(:started, method: :started)
      observe(:shown, method: :shown)
    end
  end

  def test_no_common_input_ends_the_case_as_inconclusive
    calls = []
    model = workflow
    result = model.test(binding_for(model, calls), cases: 1, steps: 2, seed: 1)
    assert_equal [:inconclusive, :no_common_input], [result.status, result.reason]
    # 照合済み1ステップ。2回目の command は呼ばれない。
    assert_equal 1, result.matched_steps
    assert_equal [:start], calls
    # 未完了のケースを含む実行は、成功として扱わない。
    refute_predicate result, :passed?
    assert_raises(Fmspec::TestFailed) { result.assert_passed! }
    assert_match(/\AInconclusive: workflow（no_common_input）/, result.to_s)
  end

  def test_an_observation_matching_no_candidate_is_a_conformance_failure
    calls = []
    model = workflow
    result = model.test(binding_for(model, calls, start_sets_flag: false), cases: 1, steps: 2, seed: 1)
    assert_equal :conformance_failure, result.status
    assert_equal [[:start, {}]], result.inputs
    assert_equal ["started"], result.detail["mismatch"]
    assert_equal 1, result.detail["step"]
  end

  def test_a_common_input_keeps_both_candidates
    calls = []
    model = workflow(ping: true)
    result = model.test(binding_for(model, calls), cases: 1, steps: 2, seed: 1)
    assert_equal [:passed, 2], [result.status, result.matched_steps]
    assert_equal %i[start ping], calls
  end

  # ---- セッションを直接使う ----

  def session(model, **options)
    native = Fmspec::Native::Model.load(model.to_json)
    Fmspec::Native::Session.start(native, JSON.generate({ "observe" => %w[started shown] }.merge(options)))
  end

  def ask(json) = JSON.parse(json)

  def observe(session, action, started:, shown: false)
    ask(session.observe(JSON.generate("action" => action, "args" => {}, "observation" => { "started" => started, "shown" => shown })))
  end

  def phases(session) = ask(session.candidates).map { |s| s["phase"] }

  def test_candidates_are_kept_until_an_observation_tells_them_apart
    s = session(workflow(ping: true, reveal: true))
    # covered は、確実に通った状態と遷移（状態と引数の符号の列）。phase は列挙型のラベルの添字で表す。
    assert_equal({ "status" => "continue", "candidates" => 1, "matched" => 0,
                   "covered" => { "state" => [0, 0, 0], "transition" => nil } },
                 ask(s.initial('{"started": false, "shown": false}')))
    assert_equal({ "status" => "input", "action" => "start", "args" => {}, "choices" => {} }, ask(s.next_input))
    started = observe(s, "start", started: true)
    assert_equal 2, started["candidates"]
    # 候補が2つに分かれたので、遷移も遷移先も1つに定まらない。
    assert_equal({ "state" => nil, "transition" => nil }, started["covered"])
    assert_equal %w[a b], phases(s)
    # 候補を任意に1つへ絞らない。共通の操作のあとも、両方が残る。
    assert_equal 2, observe(s, "ping", started: true)["candidates"]
    assert_equal %w[a b], phases(s)
    # 片方の候補でしか有効でない入力は、全候補で有効な入力ではない。
    assert_equal "invalid", ask(s.check_input('{"action": "approve", "args": {}}'))["status"]
    assert_equal "valid", ask(s.check_input('{"action": "reveal", "args": {}}'))["status"]
    assert_equal "invalid_input", observe(s, "approve", started: true)["status"]
    # 観測が候補を区別すれば、一致する候補だけが残る。
    revealed = observe(s, "reveal", started: true, shown: true)
    assert_equal({ "status" => "continue", "candidates" => 1, "matched" => 3 }, revealed.except("covered"))
    # 観測と一致する遷移は、候補 A からの reveal だけである。
    assert_equal({ "state" => [1, 1, 1], "transition" => [[1, 1, 0], 4, []] }, revealed["covered"])
    assert_equal %w[a], phases(s)
    assert_equal "valid", ask(s.check_input('{"action": "approve", "args": {}}'))["status"]
  end

  # 障害注入。内部選択をテストが決めると、その値と一致する遷移だけが候補になる（仕様書 §12.2）。
  def test_an_injected_choice_constrains_the_candidates
    s = session(workflow, "inject" => { "start" => ["to_a"] })
    s.initial('{"started": false, "shown": false}')
    answer = ask(s.next_input)
    assert_equal ["input", "start", {}], answer.values_at("status", "action", "args")
    assert_includes [true, false], answer["choices"]["to_a"]
    # 注入する選択の値は、入力の一部として渡す。
    assert_equal "usage_error", ask(s.check_input('{"action": "start", "args": {}}'))["status"]
    assert_equal "valid", ask(s.check_input('{"action": "start", "args": {}, "choices": {"to_a": false}}'))["status"]
    report = { "action" => "start", "args" => {}, "choices" => { "to_a" => false },
               "observation" => { "started" => true, "shown" => false } }
    assert_equal 1, ask(s.observe(JSON.generate(report)))["candidates"]
    assert_equal %w[b], phases(s)
    # 候補が1つになったので、B でだけ有効な cancel が選べる。
    assert_equal "valid", ask(s.check_input('{"action": "cancel", "args": {}}'))["status"]
    native = Fmspec::Native::Model.load(workflow.to_json)
    bad = Fmspec::Native::Session.start(native, '{"inject": {"start": ["missing"]}}')
    assert_match(/内部選択 "missing" はありません/, ask(bad)["message"])
  end

  def test_an_empty_candidate_set_reports_what_the_model_allows
    s = session(workflow(reveal: true))
    s.initial('{"started": false, "shown": false}')
    observe(s, "start", started: true)
    # reveal のあと started が偽になることは、どの候補でも起きない。
    answer = observe(s, "reveal", started: false, shown: true)
    assert_equal ["conformance_failure", 2, 2, ["started"]], answer.values_at("status", "step", "candidates", "mismatch")
    assert_equal [{ "state" => { "started" => true, "shown" => true } }, { "state" => { "started" => true, "shown" => false } }].sort_by(&:to_s),
                 answer["expected"].sort_by(&:to_s)
  end

  def test_the_initial_observation_is_compared_too
    s = session(workflow)
    answer = ask(s.initial('{"started": true, "shown": false}'))
    assert_equal ["conformance_failure", 0, ["started"]], answer.values_at("status", "step", "mismatch")
  end

  def test_too_many_candidates_is_inconclusive
    s = session(workflow, "max_candidates" => 1)
    s.initial('{"started": false, "shown": false}')
    assert_equal %w[inconclusive max_candidates], observe(s, "start", started: true).values_at("status", "reason")
  end

  def test_session_arguments_are_checked
    native = Fmspec::Native::Model.load(workflow.to_json)
    assert_match(/未定義の状態変数/, ask(Fmspec::Native::Session.start(native, '{"observe": ["missing"]}'))["message"])
    assert_raises(TypeError) { Fmspec::Native::Session.start(Object.new, "{}") }
    assert_raises(NoMethodError, TypeError) { Fmspec::Native::Session.new }
    s = session(workflow)
    # セッションはモデルの代わりにならない。
    assert_raises(TypeError) { Fmspec::Native::Session.start(s, "{}") }
    assert_raises(TypeError) { s.observe(nil) }
    assert_raises(ArgumentError) { s.check_input("not json") }
    assert_raises(ArgumentError) { s.initial("\xff".b.force_encoding("UTF-8")) }
    assert_equal "usage_error", ask(s.next_input)["status"]
    assert_equal "usage_error", ask(s.initial('{"started": false}'))["status"]
    s.initial('{"started": false, "shown": false}')
    assert_equal "usage_error", ask(s.observe('{"action": "launch", "args": {}, "observation": {}}'))["status"]
  end

  # セッションはモデルを Rust 側で共有する。Ruby のモデルが回収されたあとも使える。
  def test_a_session_outlives_its_ruby_model
    s = Fmspec::Native::Session.start(Fmspec::Native::Model.load(workflow.to_json), '{"observe": ["started", "shown"]}')
    GC.start
    GC.compact if GC.respond_to?(:compact)
    assert_equal "continue", ask(s.initial('{"started": false, "shown": false}'))["status"]
    assert_equal "start", ask(s.next_input)["action"]
    assert_equal 2, observe(s, "start", started: true)["candidates"]
  end

  def test_a_model_error_is_not_a_conformance_failure
    model = Fmspec.define(:overflowing) do
      state :n, int(0..3), initial: 3
      action(:bump) { |s| update_ast(:n) { s.n + 1 } }
    end
    binding = model.bind do
      setup { Object.new }
      command(:bump) { |_c| flunk "モデルの評価エラーのある入力は、実装に適用しない" }
      observe(:n) { |_c| 3 }
    end
    result = model.test(binding, cases: 1, steps: 1, seed: 1)
    assert_equal :model_error, result.status
    assert_equal ["update", "n", 4], result.detail["property"].values_at("site", "target").push(result.detail.dig("property", "error", "value"))
  end

  def test_a_model_violation_is_not_a_conformance_failure
    model = Fmspec.define(:unsafe) do
      state :n, int(0..3), initial: 0
      action(:bump) { |s| update_ast(:n) { s.n + 1 } }
      invariant_ast(:small) { |s| s.n < 2 }
    end
    count = 0
    binding = model.bind do
      setup { count = 0 }
      command(:bump) { |_c| count += 1 }
      observe(:n) { |_c| count }
    end
    result = model.test(binding, cases: 1, steps: 5, seed: 1)
    # 実装は仕様どおりに動いているが、仕様のほうが自分の不変条件を破る。
    assert_equal :model_violation, result.status
    assert_equal({ "violation" => "invariant", "name" => "small" }, result.detail["property"])
    assert_equal 2, result.steps.length
    assert_match(/\AModel violation: unsafe \/ small\n/, result.to_s)
  end

  # ---- 参照実装との比較 ----

  # 内部選択で進むかどうかが決まるカウンタのモデル。観測しない変数があると、候補が複数残る。
  def nondeterministic_ir(rng)
    vars = Array.new(2 + rng.rand(2)) { |i| { "id" => i, "name" => "v#{i}", "type" => { "int" => { "min" => 0, "max" => 3 } }, "initial" => { "int" => 0 } } }
    actions = vars.each_index.map do |i|
      moved = { "add" => [{ "var" => i }, { "int" => 1 }] }
      action = { "name" => "nudge#{i}", "params" => [], "choices" => [{ "name" => "go", "type" => { "bool" => {} } }],
                 "guard" => { "lt" => [{ "var" => i }, { "int" => 3 }] },
                 "updates" => [{ "target" => i, "expr" => { "ite" => [{ "choice" => 0 }, moved, { "var" => i }] } }] }
      # ときどき、進んだかどうかを戻り値で知らせる。
      action["output"] = { "type" => { "bool" => {} }, "expr" => { "choice" => 0 } } if rng.rand < 0.3
      action
    end
    actions << { "name" => "reset", "params" => [{ "name" => "which", "type" => { "int" => { "min" => 0, "max" => vars.length - 1 } } }],
                 "choices" => [], "guard" => { "gt" => [{ "var" => 0 }, { "int" => 1 }] },
                 "updates" => [{ "target" => 0, "expr" => { "param" => 0 } }] }
    { "ir_version" => 1, "name" => "nudges", "states" => vars, "actions" => actions }
  end

  # ランダムなモデルで、隠れた真の状態を参照実装で進めながら、候補集合を突き合わせる。
  def test_candidate_sets_agree_with_the_reference_implementation
    compared = 0
    kept_several = 0
    injections = 0
    200.times do |n|
      seed = 9_000_000 + n
      rng = Random.new(seed)
      ir = case n % 3
           when 0 then ModelGenerator.new(seed).model
           when 1 then nondeterministic_ir(rng)
           else CompositeGenerator.new(seed).model
           end
      ir["contracts"] = []
      ir["invariants"] = []
      reference = FmspecReference::Model.new(ir)
      cond = reference.conditions
      names = ir["states"].map { |s| s["name"] }
      observed = (0...names.length).select { rng.rand < 0.5 }
      project = ->(state) { observed.to_h { |i| [names[i], reference.json_value(ir["states"][i]["type"], state[i])] } }
      # 内部選択の一部を、テストが決める（障害注入）。
      injected = ir["actions"].to_h { |a| [a["name"], (0...(a["choices"] || []).length).select { rng.rand < 0.4 }] }
                              .reject { |_, indices| indices.empty? }
      inject = injected.to_h { |name, indices| [name, indices.map { |i| reference.action_named(name)["choices"][i]["name"] }] }
      native = Fmspec::Native::Model.load(JSON.generate(ir))
      session = Fmspec::Native::Session.start(
        native, JSON.generate("seed" => seed, "observe" => observed.map { |i| names[i] }, "inject" => inject)
      )
      # 真の初期状態は、初期状態のどれか。候補は、観測と一致する初期状態すべて。
      truth = reference.initials.sample(random: rng)
      candidates = reference.initials.select { |s| observed.map { |i| s[i] } == observed.map { |i| truth[i] } }
      started = ask(session.initial(JSON.generate(project.(truth))))
      assert_equal ["continue", candidates.length], started.values_at("status", "candidates")

      6.times do
        context = -> { "seed #{seed}\n#{JSON.generate(ir)}\ninject: #{inject}\ncandidates: #{candidates.inspect}" }
        expected_inputs = begin
          reference.common_inputs(candidates, cond, injected)
        rescue FmspecReference::StepError
          assert_equal "model_error", ask(session.next_input)["status"], context
          break
        end
        answer = ask(session.next_input)
        if expected_inputs.empty?
          any = candidates.any? { |s| !reference.enabled_inputs(s, cond, injected).empty? }
          assert_equal (any ? "inconclusive" : "end"), answer["status"], context
          break
        end
        assert_equal "input", answer["status"], context
        action = reference.action_named(answer["action"])
        value = ->(binding, v) { reference.from_json(binding["type"], v) }
        params = (action["params"] || []).map { |p| value.(p, answer["args"].fetch(p["name"])) }
        chosen_values = (injected[action["name"]] || []).map do |i|
          choice = action["choices"][i]
          value.(choice, answer["choices"].fetch(choice["name"]))
        end
        input = [action["name"], params, chosen_values]
        assert_includes expected_inputs, input, context
        injections += 1 unless chosen_values.empty?

        # 真の状態から、入力と一致するモデルの遷移を1つ選んで、実装の応答とする。
        chosen = reference.transitions(action, truth).select { |t| reference.input_of(action, t, injected) == input }
                          .sample(random: rng)
        truth = chosen["state"]
        candidates = reference.next_candidates(candidates, input, chosen["output"], observed, observed.map { |i| truth[i] }, injected)
        report = { "action" => action["name"], "args" => answer["args"], "choices" => answer["choices"],
                   "output" => action["output"] && reference.json_value(action["output"]["type"], chosen["output"]), "observation" => project.(truth) }
        observed_answer = ask(session.observe(JSON.generate(report)))
        assert_equal ["continue", candidates.length], observed_answer.values_at("status", "candidates"), context
        assert_equal reference.sort_states(candidates).map { |s| reference.json_state(s) }, ask(session.candidates), context
        compared += 1
        kept_several += 1 if candidates.length > 1
      end
    end
    assert_operator compared, :>, 400
    assert_operator kept_several, :>, 60, "複数の候補が残る場合を、ほとんど試していない"
    assert_operator injections, :>, 60, "内部選択を注入する場合を、ほとんど試していない"
  end
end
