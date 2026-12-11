# frozen_string_literal: true

require "set"

module Fmspec
  # 純粋な遷移関数の実装との結合（`Model#bind_function`）。
  #
  # 実装の状態は、変更できない値（`Data`、freeze した Struct や配列など）で、`==` と `hash` で比べられるものにする。
  # command は状態と操作の引数を受け取り、遷移後の状態を返す。操作が出力を宣言していれば、[遷移後の状態, 出力] を返す。
  # command は渡された状態を書き換えない。
  #
  #   binding = Decoder.bind_function do
  #     initial { ChunkDecoder.new }
  #     command(:feed) { |decoder, byte:| decoder.feed(byte) }
  #     observe(:phase) { |decoder| decoder.phase }
  #   end
  #   Decoder.test_function(binding).assert_passed!
  class FunctionBinding < Binding
    # 実装の初期状態を返すブロック。
    def initial(&block)
      raise BuildError, Fmspec::Messages.t(:"function_test.initial_requires_a_block") unless block
      raise BuildError, Fmspec::Messages.t(:"function_test.only_one_initial_is_allowed") if @initial

      @initial = block
    end

    def initial_block = @initial

    def setup(*)
      raise BuildError, Fmspec::Messages.t(:"function_test.bind_function_returns_the_initial_state")
    end

    def teardown(*)
      raise BuildError, Fmspec::Messages.t(:"function_test.bind_function_takes_no_teardown_the")
    end

    def process(*)
      raise BuildError, Fmspec::Messages.t(:"function_test.bind_function_does_not_handle_concurrent")
    end

    private

    def setup_required? = false

    def validate!
      raise BuildError, Fmspec::Messages.t(:"function_test.bind_function_does_not_handle_concurrent_2") unless @model.processes.empty?
      raise BuildError, Fmspec::Messages.t(:"function_test.bind_function_requires_initial") unless @initial

      super
    end
  end

  # 純粋な遷移関数の実装を、実装の到達可能な状態を幅優先でたどって照合する（`Model#test_function`）。
  #
  # 各状態について、照合のセッションが全候補で有効とする入力をすべて試す。照合の判定は、操作列のテスト
  # （`Model#test`）と同じく、検証済みの中核のセッションが下す。セッションは複製できないので、状態ごとに、
  # その状態に至る応答の列を新しいセッションに渡し直して、候補集合を作り直す。
  #
  # 同じ実装の状態と同じ候補集合の組は、1度だけたどる。実装の状態がモデルにない情報（内部のバッファなど）を
  # 持っていても、到達可能な状態をすべてたどる。
  class FunctionTest < TestCase
    Node = Struct.new(:state, :session, :reports, :steps)

    def initialize(model, native, binding, options)
      super
      @session_options = options.merge("observe" => binding.observers.keys.map(&:to_s), "inject" => inject)
    end

    def run(max_states:, max_depth:)
      state = begin
        @binding.initial_block.call
      rescue StandardError => e
        return finish(Outcome.new(:setup_error, [], 0, nil, e), 0, 0)
      end
      error = unfrozen(state, [])
      return finish(error, 0, 0) if error

      observation = observe(state, [])
      return finish(observation, 0, 0) if observation.is_a?(Outcome)

      first = JSON.generate(wire(observation))
      session = new_session
      answer = ask(session.initial(first))
      return finish(outcome(answer["status"].to_sym, [], answer), 0, 0) unless answer["status"] == "continue"

      explore(Node.new(state, session, [first], []), max_states, max_depth)
    end

    private

    def explore(root, max_states, max_depth)
      queue = [root]
      seen = Set[key(root)]
      explored = 0
      matched = 0
      stopped = nil
      until queue.empty?
        node = queue.shift
        explored += 1
        if max_depth && node.steps.length >= max_depth
          stopped ||= Outcome.new(:inconclusive, node.steps, matched, { "reason" => "max_depth" }, nil)
          next
        end

        listed = ask(node.session.inputs)
        case listed["status"]
        when "inputs" then nil
        when "no_common_input"
          stopped ||= Outcome.new(:inconclusive, node.steps, matched, listed.merge("reason" => "no_common_input"), nil)
          next
        else return finish(outcome(listed["status"].to_sym, node.steps, listed), explored, matched)
        end

        inputs = listed["inputs"].map { |input| decode_input(input) }
        inputs.each_with_index do |(action, args), i|
          # 最後の入力には、この状態に置いたセッションをそのまま使う。それ以外は、応答の列から作り直す。
          session = i == inputs.length - 1 ? node.session : rebuild(node.reports)
          child = step(node, session, action, args)
          return finish(child, explored, matched) if child.is_a?(Outcome)

          matched += 1
          next if seen.include?(key(child))

          if seen.size >= max_states
            stopped ||= Outcome.new(:inconclusive, child.steps, matched, { "reason" => "max_states" }, nil)
            next
          end
          seen << key(child)
          queue << child
        end
      end
      finish(stopped || Outcome.new(:passed, [], matched, nil, nil), explored, matched)
    end

    # 状態 `node` から入力を1つ実装に与え、応答をセッションで照合する。照合が続けば子の Node を、
    # そうでなければ Outcome を返す。
    def step(node, session, action, args)
      handler = @binding.commands.fetch(action)
      returned = begin
        handler.callable.call(node.state, **args)
      rescue StandardError => e
        return Outcome.new(:execution_error, node.steps + [TestResult::Step.new(action, args, nil, nil)], node.steps.length, nil, e)
      end
      state, output = @output_types.fetch(action) ? returned : [returned, nil]
      steps = node.steps + [TestResult::Step.new(action, args, output, nil)]
      error = unfrozen(state, steps)
      return error if error

      observation = observe(state, steps)
      return observation if observation.is_a?(Outcome)

      steps.last.observation = observation
      report = JSON.generate(wire_input(action, args).merge("output" => wire_output(action, output),
                                                            "observation" => wire(observation)))
      answer = ask(session.observe(report))
      return outcome(answer["status"].to_sym, steps, answer) unless answer["status"] == "continue"

      Node.new(state, session, node.reports + [report], steps)
    end

    # 状態の観測。実装の例外は、失敗した操作の実行の誤りとして報告する。
    def observe(state, steps)
      @binding.observers.transform_values { |handler| handler.callable.call(state) }
    rescue StandardError => e
      Outcome.new(:execution_error, steps, [steps.length - 1, 0].max, nil, e)
    end

    # 状態を変更できない値にしているかを確かめる。書き換えられる状態は、たどった状態どうしで共有されうるので、
    # 網羅の結果を信頼できない。
    def unfrozen(state, steps)
      return nil if state.frozen?

      error = ArgumentError.new(Fmspec::Messages.t(:"function_test.the_implementation_state_is_not_frozen", state: state.class))
      Outcome.new(:execution_error, steps, [steps.length - 1, 0].max, nil, error)
    end

    def key(node) = [node.state, node.session.candidates]

    def new_session
      session = Native::Session.start(@native, JSON.generate(@session_options))
      raise ArgumentError, JSON.parse(session)["message"] if session.is_a?(String)

      session
    end

    # 初期観測と応答の列を新しいセッションに渡して、同じ候補集合のセッションを作る。
    def rebuild(reports)
      session = new_session
      first, *rest = reports
      answers = [ask(session.initial(first))] + rest.map { |report| ask(session.observe(report)) }
      unless answers.all? { |a| a["status"] == "continue" }
        raise InternalError, Fmspec::Messages.t(:"function_test.the_session_that_was_given_the", generate: JSON.generate(answers.last))
      end

      session
    end

    def finish(outcome, explored, matched)
      TestResult.new(model: @model, binding: @binding, status: outcome.status, seed: 0, cases: explored,
                     matched_steps: matched, steps: outcome.steps, detail: outcome.detail, exception: outcome.exception)
    end
  end
end
