# frozen_string_literal: true

module Fmspec
  # binding が観測していない状態変数と、それを読む不変条件（docs/plans/verification_improvements.md の項目3）。
  #
  # 適合性テストが実装について確かめるのは、観測した状態変数の値の列が仕様の実行と矛盾しないことだけである。
  # 観測していない状態変数を読む不変条件は、仕様では検証されていても、実装についての確認は観測した部分に限られる。
  # 観測しないことは誤りとは限らない（実装に対応する状態がない場合など）ので、これは報告であって失敗ではない。
  #
  # プロセスのプログラムカウンタとローカル変数、有界応答性のモニタは、観測の対象にしないので数えない
  # （`Model#binding_scaffold` が観測の候補に含めないものと同じ）。
  class Unobserved
    # 観測していない状態変数の名前（Symbol）の配列。仕様の宣言順。
    attr_reader :states

    # 観測していない状態変数を読む不変条件の名前（Symbol）から、読んでいる観測していない状態変数の名前の配列への Hash。
    attr_reader :invariants

    def self.of(model, binding)
      ir = model.to_ir
      names = ir["states"].map { |s| s["name"].to_sym }
      observable = BindingScaffold.observable_states(ir, model).map { |s| s["name"].to_sym }
      states = observable - binding.observers.keys
      invariants = ir["invariants"].each_with_object({}) do |invariant, read|
        vars = state_refs(invariant["expr"]).map { |i| names[i] }
        hidden = states & vars
        read[invariant["name"].to_sym] = hidden unless hidden.empty?
      end
      new(states, invariants)
    end

    # 式が参照する状態変数の番号（`{"var": i}`）。関数の本体は状態変数を参照できない（docs/ir.md）ので、呼び出しはたどらない。
    def self.state_refs(expr, found = [])
      case expr
      when Hash
        if expr.size == 1 && expr["var"].is_a?(Integer)
          found << expr["var"]
        else
          expr.each_value { |v| state_refs(v, found) }
        end
      when Array then expr.each { |v| state_refs(v, found) }
      end
      found
    end

    def initialize(states, invariants)
      @states = states.freeze
      @invariants = invariants.freeze
      freeze
    end

    def empty? = @states.empty?

    def to_h = { states: @states, invariants: @invariants }

    # 報告の行。観測していない状態変数がなければ空。
    def lines
      return [] if empty?

      lines = [Messages.t(:"unobserved.states", names: @states.join(", ")).to_s]
      @invariants.each do |name, vars|
        lines << Messages.t(:"unobserved.invariant", name: name, names: vars.join(", ")).to_s
      end
      lines
    end
  end
end
