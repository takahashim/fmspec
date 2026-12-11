# frozen_string_literal: true

module Fmspec
  # 上限のない応答 `leads_to`（docs/plans/liveness.md の段階1）。
  #
  # トリガーが真になった状態から、公平な実行で、応答がいつか必ず真になる、という性質。トリガーと応答は状態述語である。
  # 述語は、到達できることの検査（`reachable`）と同じく、安全性の検査には入れない別のモデルの不変条件
  # `leads_to.名前.trigger` と `leads_to.名前.response` にする。構文木とIRの対応は、不変条件と同じ検査で確かめる。
  module Liveness
    # `leads_to` のブロックの中で使えるメソッド。
    class Body
      # 定義した [IRの式, ブロックの射影, 構築時の値]。
      attr_reader :parts

      def initialize(model, name)
        @model = model
        @name = name
        @parts = {}
      end

      # トリガー。状態を受け取って Bool を返す式ブロック。
      def trigger(*rest, &block) = define(:trigger, rest, block, caller_locations(1, 1)&.first)

      # 応答。書き方は trigger と同じ。
      def response(*rest, &block) = define(:response, rest, block, caller_locations(1, 1)&.first)

      private

      def define(what, rest, block, location)
        raise BuildError, Fmspec::Messages.t(:"liveness.unbounded_response_only_one_is_allowed", name: @name, what: what) if @parts.key?(what)
        raise BuildError, Fmspec::Messages.t(:"liveness.unbounded_response_takes_a_block_that", name: @name, what: what) if block.nil? || !rest.empty?

        @parts[what] = InvariantAST.convert(builder: @model, name: nil, block: block, location: location,
                                            snapshot: @model.ast_snapshot, method: what,
                                            what: Fmspec::Messages.t(:"liveness.of_unbounded_response", name: @name, what: what)) + [location]
      end
    end

    # `Model#liveness` の1つの宣言の結果。
    #
    # 状態は :counterexample（公平な反例がある）、:no_counterexample（グラフを集めきり、公平な反例がない。
    # 検証済みの主張ではない）、:unknown（上限などでグラフを集めきれなかった）のどれか。
    # 探索器の報告であり、判定ゲートが検査した値ではない。
    class Result
      attr_reader :name

      def initialize(name, body)
        @name = name
        @body = body
      end

      def status = @body["status"].to_sym

      %i[counterexample no_counterexample unknown].each do |state|
        define_method(:"#{state}?") { status == state }
      end

      # 反例の初期状態。状態変数名から値への Hash。
      def initial = @body["initial"]

      # 反例の遷移。action、args、choices、state を持つ Hash の配列。
      def steps = @body["steps"]

      # 閉路が始まるステップの位置（steps の添字）。有限の実行の反例では nil。
      def loop_start = @body["loop_start"]
    end
  end
end
