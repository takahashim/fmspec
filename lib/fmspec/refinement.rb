# frozen_string_literal: true

module Fmspec
  # 詳細化の検査（docs/plans/refinement_symmetry_constants.md の2）。`Fmspec.refinement` が作る。
  #
  # 具体モデルの状態から抽象モデルの状態への写像を、抽象モデルの状態変数ごとに、具体モデルの状態を参照する式で書く。
  # 検査は、具体モデルの初期状態が抽象モデルの初期状態に写り、具体モデルの到達可能な状態からの有効な遷移が、
  # 抽象モデルの遷移か、写した状態の変わらないステップに写ることを確かめる。活性と公平性の保存は扱わない。
  #
  #   CounterRefinesAtomic = Fmspec.refinement(:counter_refines_atomic, concrete: Counter, abstract: Atomic) do
  #     map(:count) { |s| s.count }
  #   end
  #   CounterRefinesAtomic.check.refines?
  class Refinement
    # 写像のブロックの中で使えるメソッド。
    class Builder
      def initialize(refinement)
        @refinement = refinement
      end

      # 抽象モデルの状態変数 `name` の写像。ブロックは実行せず、本体の式1つを IR に変換する。
      # `s.名前` は具体モデルの状態変数を指す。
      #
      #   map(:count) { |s| s.low + s.high }
      def map(name, *rest, **options, &block)
        @refinement.add_map_ast(name, rest, options, caller_locations(1, 1)&.first, &block)
      end
    end

    attr_reader :name, :concrete, :abstract

    # 構文木から作った写像の、構文木とIRの対応の検査の結果。抽象モデルの状態変数の名前から "verified" へ。
    attr_reader :ast_checks

    def initialize(name, concrete, abstract, ast_snapshot: nil)
      { concrete: concrete, abstract: abstract }.each do |key, model|
        unless model.is_a?(Model)
          raise BuildError, Fmspec::Messages.t(:"refinement.given_to_fmspec_refinement_is_not", key: key, model: model.inspect)
        end
      end
      @name = name.to_sym
      @concrete = concrete
      @abstract = abstract
      @enums = {}
      [concrete, abstract].each { |m| merge_enums(m.to_ir) }
      @concrete_types = concrete.to_ir["states"].to_h { |s| [s["name"], Types.from_ir(s["type"], @enums)] }
      @abstract_types = abstract.to_ir["states"].to_h { |s| [s["name"], Types.from_ir(s["type"], @enums)] }
      @maps = {}
      @ast_snapshot = ast_snapshot
      @ast_records = []
      @ast_checks = {}
    end

    def add_map_ast(name, rest, options, location, &block)
      where = location && "#{location.path}:#{location.lineno}"
      raise BuildError, Fmspec::Messages.t(:"refinement.mapping_a_block_is_required", name: name, where: where) unless block
      raise BuildError, Fmspec::Messages.t(:"refinement.mapping_map_takes_only_the_name", name: name, where: where) unless rest.empty? && options.empty?

      state = name.to_s
      type = @abstract_types[state]
      raise BuildError, Fmspec::Messages.t(:"refinement.abstract_model_has_no_state_variable", abstract: @abstract.name, state: state) unless type
      raise BuildError, Fmspec::Messages.t(:"refinement.the_mapping_of_state_variable_is", state: state) if @maps.key?(state)

      expr, projection, values = InvariantAST.convert(builder: self, name: name, block: block, location: location,
                                                      snapshot: @ast_snapshot, method: :map,
                                                      what: Fmspec::Messages.t(:"refinement.mapping", state: state), kind: type.kind)
      @maps[state] = { "state" => state, "expr" => expr, "source" => source_of([location]) }
      @ast_records << [{ "kind" => "map", "name" => state }, projection, values]
      nil
    end

    # 写像を書き終えたことを確かめる。
    def finish!
      missing = @abstract_types.keys - @maps.keys
      raise BuildError, Fmspec::Messages.t(:"refinement.no_mapping_for_state_variables_of", missing: missing.join(', ')) unless missing.empty?

      @ir = Model.deep_freeze(
        {
          "ir_version" => 1,
          "name" => @name.to_s,
          "concrete" => @concrete.to_ir,
          "abstract" => @abstract.to_ir,
          "mapping" => @abstract_types.keys.map { |n| @maps[n].except("source") }
        }
      )
      @ast_checks = check_ast(@ir).freeze
      self
    end

    # ---- 構文木から作る式の変換器（InvariantAST::Compiler）が使う問い合わせ ----

    # 写像の式の `s.名前` は、具体モデルの状態変数を指す。
    def ast_reference(name, ref = "var")
      index = @concrete.to_ir["states"].index { |s| s["name"] == name.to_s }
      raise BuildError, Fmspec::Messages.t(:"refinement.concrete_model_has_no_state_variable", concrete: @concrete.name, name: name) unless index && ref == "var"

      reference(name, ref)
    end

    def ast_part?(_name) = false
    def ast_process?(_name) = false
    def ast_migration?(_name) = false
    def ast_definition(_name) = nil
    def ast_constant(name) = raise(BuildError, Fmspec::Messages.t(:"refinement.constant_cannot_be_referenced_from_a", name: name))
    def ast_definitions = []
    def enums = @enums.values.to_h { |e| [e.name, e] }

    # 具体モデルの状態変数の式。
    def reference(name, ref)
      name = name.to_s
      index = @concrete.to_ir["states"].index { |s| s["name"] == name }
      raise BuildError, Fmspec::Messages.t(:"refinement.concrete_model_has_no_state_variable", concrete: @concrete.name, name: name) unless index

      Expr.new({ ref => index }, @concrete_types.fetch(name).kind)
    end

    # 詳細化の検査の文書（docs/ir.md の「詳細化」）。
    def to_ir = @ir
    def to_json(*) = JSON.generate(@ir)

    # 詳細化の検査。具体モデルを幅優先で探索し、判定ゲートが証拠を検査してから結果を返す。
    #
    #   max_states  保持する異なる状態の数の上限。超える場合は :inconclusive
    #   max_depth、max_time_ms  深さと時間の上限（`Model#check` と同じ）
    #   actions     具体モデルの対象の操作の名前の配列。省略時はすべて
    #   max_eval_depth、max_eval_calls  式の評価の予算（`Model#check` と同じ）
    #
    # 抽象モデルの操作は、すべてを照合に使う。具体モデルの不変条件と遷移契約は検査しない。
    def check(max_states: nil, max_depth: nil, max_time_ms: nil, actions: nil, max_eval_depth: nil, max_eval_calls: nil)
      options = {}
      options["max_eval_depth"] = max_eval_depth if max_eval_depth
      options["max_eval_calls"] = max_eval_calls if max_eval_calls
      options["max_states"] = max_states if max_states
      options["max_depth"] = max_depth if max_depth
      options["max_time_ms"] = max_time_ms if max_time_ms
      options["actions"] = actions.map(&:to_s) if actions
      raw = JSON.parse(Native.refine(to_json, JSON.generate(options)))
      raise InvalidModelError, raw.fetch("message") if raw["status"] == "invalid_model"
      raise ArgumentError, raw.fetch("message") if raw["status"] == "usage_error"

      RefinementResult.new(raw)
    end

    def inspect = "#<Fmspec::Refinement #{name}: #{@concrete.name} -> #{@abstract.name}>"

    private

    # 構文木から作った写像を、中核の検査で照らす。照らすIRは、具体モデルのIRの不変条件を、詳細化の文書の写像の式に
    # 置き換えたものである（不変条件の名前は、抽象モデルの状態変数の名前）。写像の式は具体モデルの状態を参照する式なので、
    # 状態変数の添字は具体モデルのIRで決まる。
    def check_ast(ir)
      return {} if @ast_records.empty?

      records = @ast_records.map do |entry, projection, values|
        record = entry.merge("block" => projection)
        record["values"] = InvariantAST.value_records(values) unless values.nil? || values.empty?
        record
      end
      invariants = ir["mapping"].map { |m| { "name" => m["state"], "expr" => m["expr"] } }
      # 中核は、IRのどの関数にも再帰的な定義の記録があることを求める。具体モデルの関数は、そのモデルを作ったときに
      # 照らしてあり、写像の式は関数を呼べないので、関数を除いたIRと照らす。
      InvariantAST.verify!(records, ir["concrete"].except("functions").merge("invariants" => invariants))
    end

    def merge_enums(ir)
      Array(ir["enums"]).each do |e|
        type = Types::Enum.new(e["name"].to_sym, e["variants"].map(&:to_sym))
        known = @enums[e["name"]]
        if known && known != type
          raise BuildError, Fmspec::Messages.t(:"refinement.the_labels_of_enum_differ_between", e: e['name'])
        end

        @enums[e["name"]] = type
      end
    end

    def source_of(locations)
      location = locations&.first
      location && { "file" => location.path, "line" => location.lineno }
    end
  end

  # 詳細化の検査の結果。
  #
  # :refines、:not_refines、:error は、エンジンの判定ゲートが証拠を検査してから返した判定である。
  class RefinementResult
    STATUSES = %i[refines not_refines error inconclusive internal_error].freeze

    def initialize(raw)
      @raw = Model.deep_freeze(raw)
    end

    def status = @raw["status"].to_sym

    STATUSES.each do |name|
      define_method(:"#{name}?") { status == name }
    end

    # 詳細化が破れた箇所（"violation" が "initial"、"step"）、または評価エラーの箇所。
    def property = @raw["property"]

    # 詳細化が破れる、または評価エラーに至る具体モデルのトレース。
    def trace = @raw["trace"] && Trace.new(@raw["trace"])

    # トレースの各状態を写した抽象モデルの状態。初期状態を含む。写像の評価が失敗した状態は nil。
    def abstract_states
      t = @raw["trace"]
      t && [t["initial_abstract"], *t["steps"].map { |s| s["abstract"] }]
    end

    # :inconclusive の理由。:max_states、:max_depth、:max_time_ms、:abstract_failed のいずれか。
    # 割り込みの扱いは `Result#reason` と同じで、:interrupted は Ruby からは返らない。
    def reason = @raw["reason"]&.to_sym

    def search = @raw["search"]
    def visited_states = search&.fetch("visited_states")
    def rejected = @raw["rejected"]
    def to_h = @raw
    def to_s = Native.format(JSON.generate(@raw))
    def inspect = "#<Fmspec::RefinementResult #{status}>"
  end
end
