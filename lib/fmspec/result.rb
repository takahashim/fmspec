# frozen_string_literal: true

module Fmspec
  # トレース。初期状態からの操作列と、各ステップの出力と状態、末尾で起きる事象の主張を持つ。
  class Trace
    Step = Struct.new(:action, :args, :choices, :output, :state)

    def initialize(raw)
      @raw = raw
    end

    # 初期状態。状態変数名から値への Hash。
    def initial = @raw["initial"]

    def steps
      @steps ||= @raw["steps"].map do |s|
        output = s["output"].key?("value") ? s["output"]["value"] : nil
        Step.new(s["action"].to_sym, s["args"], s["choices"], output, s["state"]).freeze
      end.freeze
    end

    def length = @raw["steps"].length

    # 各ステップ後の状態。初期状態は含まない。
    def states = steps.map(&:state)

    def seed = @raw["seed"]

    # この操作列を実装に再実行する回帰テストのソースを返す（docs/plans/regression_tests.md）。
    # 修正のあとも、同じ操作列が `:passed` になることを守る。`model` と `binding` は、テストの中で仕様と binding を指す式
    # （`"Checkout"`、`"build_binding"`）。`framework` は :rspec か :minitest。`expect` を :passed 以外にすると、その状態を確かめる。
    def to_regression_test(model:, binding: "build_binding", framework: :rspec, description: nil, expect: :passed)
      Regression.render(model: model, binding: binding, framework: framework, expect: expect,
                        description: description || Messages.t(:"regression.replays_the_recorded_trace", steps: length).to_s,
                        origin: Messages.t(:"regression.generated_from_a_trace").to_s,
                        prelude: Regression.trace_prelude(self), replay: "trace")
    end
    # エンジンのトレース形式（docs/ir.md）。`Model#replay` に渡せる。
    def to_h = @raw
    def to_json(*) = JSON.generate(@raw)
  end

  # `Model#reachability` の、`reachable` 1つの結果。
  #
  # 状態は :reached（到達できる）、:unreachable（到達できない）、:unknown（上限などでどちらとも言えない）、
  # :error（到達する途中で評価が失敗した）のどれか。:reached と :error では `trace` に最短のトレースがあり、
  # `result` は、述語の否定を不変条件とした検査の結果（判定ゲートの判定）である。
  class Reachability
    attr_reader :name, :result

    def initialize(name, result)
      @name = name
      @result = result
    end

    def status
      case @result.status
      when :violated then :reached
      when :verified then :unreachable
      when :error then :error
      else :unknown
      end
    end

    %i[reached unreachable unknown error].each do |state|
      define_method(:"#{state}?") { status == state }
    end

    def trace = @result.trace

    # :unknown の理由（:max_states、:max_depth など）。
    def reason = @result.reason
  end

  # `Model#realizability` の結果。契約が実現できない状況に到達すれば :unrealizable で、`trace` の最後のステップ
  # （`操作.unrealized`）の引数と内部選択が、どの modifies の値も such_that を満たさない入力である。
  # 到達できないことを判定ゲートが検査すれば :realizable。上限で判定できなければ :unknown。
  class Realizability < Reachability
    def status
      case super
      when :reached then :unrealizable
      when :unreachable then :realizable
      else super
      end
    end

    %i[realizable unrealizable].each do |state|
      define_method(:"#{state}?") { status == state }
    end
  end

  # 検査の結果（仕様書 §8.3）。
  #
  # :verified、:violated、:error は、エンジンの判定ゲートが証拠を検査してから返した判定である。
  # :sampled はサンプルの検査を完了しただけで、網羅性の主張はない。
  class Result
    STATUSES = %i[verified violated error inconclusive sampled rejected internal_error].freeze

    def initialize(raw)
      @raw = Model.deep_freeze(raw)
    end

    def status = @raw["status"].to_sym

    STATUSES.each do |name|
      define_method(:"#{name}?") { status == name }
    end

    # 違反した性質、または評価エラーの箇所。:violated と :error のとき。
    def property = @raw["property"]

    # 違反または評価エラーに至るトレース。:violated と :error のとき。
    def trace = @raw["trace"] && Trace.new(@raw["trace"])

    # 受理された証明書。`check(certificate: true)` で :verified のとき。
    def certificate = @raw["certificate"]

    # :inconclusive の理由。:max_states、:max_depth、:max_time_ms、:max_check_cost、:eval_budget（式の評価の予算を超えた）のいずれか。
    # Ruby からの割り込み（Timeout、Thread#raise など）は、探索を打ち切って例外として伝わる。
    # 例外を伴わない割り込み（子プロセスの終了、Thread#wakeup、例外を投げずに戻るシグナルのトラップなど）では、
    # 打ち切った探索を最初からやり直すので、エンジンの理由 :interrupted（docs/ir.md）は Ruby からは返らない。
    def reason = @raw["reason"]&.to_sym

    # 探索器の報告。検査済みの値ではない。
    def search = @raw["search"]
    def simulation = @raw["simulation"]
    # 縮小器の報告（`Model#shrink` の結果）。attempts（試した候補の数）、complete（打ち切らずに終わったか）、
    # limit（打ち切った理由。"attempts" か "max_time_ms"）を持つ。
    def shrink = @raw["shrink"]
    def visited_states = search&.fetch("visited_states")
    def seed = simulation&.fetch("seed")

    # 別のモデルに対する証拠を `allow_other_model: true` で扱ったときの、証拠の model_digest。それ以外は nil。
    def evidence_model_digest = @raw["evidence_model_digest"]

    # 判定ゲートが証拠を拒否した理由。:rejected のときと、探索器の証拠を拒否した :internal_error のとき。
    def rejected = @raw["rejected"]

    # 探索器の内部の不整合の内容。証拠を生成できなかった :internal_error のとき。
    # kind（"successors"）、action、state（状態型に従うときだけ）、encoded_state、message を持つ。
    def inconsistency = @raw["inconsistency"]

    def to_h = @raw

    # 人間向けの報告。
    def to_s = Native.format(JSON.generate(@raw))

    def inspect = "#<Fmspec::Result #{status}>"
  end
end
