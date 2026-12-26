# frozen_string_literal: true

module Fmspec
  # 操作やステップのブロックが受け取る、状態、公開引数、内部選択。値は持たず、式ブロック（guard など）の中で
  # 名前として参照する。式ブロックの外で式に使うと（`s.sold + 1`、`quantity == 1` など）、BuildError にする。
  # 式に名前を付けて使い回すときは、`名前 = expr { 式 }`（操作の中）か `define`（仕様全体）を使う。
  class Placeholder < BasicObject
    def initialize(what)
      @what = what
    end

    def method_missing(name, *)
      ::Kernel.raise ::Fmspec::BuildError,
                     ::Fmspec::Messages.t(:"builder.has_no_value_called_use_it", what: @what, name: name)
    end

    def respond_to_missing?(*) = false
    def !(*) = method_missing(:!)
    def ==(*) = method_missing(:==)
    def !=(*) = method_missing(:!=)
    def inspect = "#<Fmspec::Placeholder #{@what}>"
  end

  # `Fmspec.define` のブロックの中で使えるメソッド。
  class Builder
    include TypeFunctions

    attr_reader :enums, :states, :ast_snapshot

    # `overrides` は、定数の名前から上書きする値への Hash（`Model#with` が渡す）。
    # `ast_snapshot` は、定義ブロックのあるファイルの写し（`Fmspec.define` が渡す）。invariant が使う。
    def initialize(name, overrides = {}, ast_snapshot: nil)
      @name = name
      @overrides = overrides.transform_keys(&:to_sym)
      @ast_snapshot = ast_snapshot
      @overridden = []
      @enums = {}
      @states = []
      @constants = {}
      @constant_types = {}
      @ast_constants = {}
      @actions = []
      @invariants = []
      # `reachable` の宣言。IR の不変条件 `{"name": "reachable.名前", "expr": {"not": [式]}}` の形で、
      # 安全性の検査のモデルには入れない（`Model#reachability` が使う）。
      @reachables = []
      # such_that のある操作の名前から、満たせるかの検査に使う形へ（ActionBuilder#such_that_check）。
      @such_that_checks = {}
      # `leads_to` の宣言。{name:, fair:}。述語は @reachables の `leads_to.名前.trigger` と `.response`。
      @leads = []
      # invariant の宣言の記録。[登録した宣言, ブロックの射影] の列。
      @ast_records = []
      # define の定義（InvariantAST::Definition）の列。宣言した順に並ぶ。
      @ast_definitions = []
      # 再帰的な定義の IR の関数（宣言した順）。
      @functions = []
      @contracts = []
      @terminal = nil
      @initially = nil
      @names = {}
      @processes = {}
      @responses = []
      @migrations = {}
      @symmetry = []
    end

    # ---- 型 ----

    # 列挙型を宣言する。`color = enum(:color, :red, :green)`。同じ宣言を繰り返すと、同じ型を返す。
    def enum(name, *labels)
      type = Types::Enum.new(name.to_sym, labels.flatten)
      known = @enums[type.name]
      raise BuildError, Fmspec::Messages.t(:"builder.enum_is_already_declared_with_different", name: name) if known && known != type

      @enums[type.name] = type
    end

    # ---- 宣言 ----

    # 状態変数。`state :sold, int(0..4), initial: 0`。
    # 複合型の初期値は Ruby の値で書く（`initial: Set[]`、`initial: { x: 0, y: 0 }`、`initial: nil`）。
    # 初期値の候補を `initial_in:` に並べると（`initial_in: 0..2`、`initial_in: [Set[], Set[:apple]]`）、
    # 状態変数ごとの候補の組み合わせがすべて初期状態になる。bool、int、enum の型を書くと、その型の値すべてが候補になる。
    def state(name, type, initial: NONE, initial_in: NONE)
      Builder.identifier!(name, Fmspec::Messages.t(:"builder.state_variable"))
      add_state(name, type, caller_locations(1, 1), initial: initial, initial_in: initial_in)
    end

    # 利用者が宣言する名前は、式ブロックで `s.名前` と書けるもの（引数のないメソッド呼び出し1つになるもの）に限る。
    # `job[0].pc` や `migration.phase` のような名前は、プロセスと移行の展開だけが作る。
    def self.identifier!(name, what)
      return unless name.is_a?(Symbol) || name.is_a?(String)

      parsed = Prism.parse("s.#{name}")
      node = parsed.value.statements.body
      call = parsed.success? && node.length == 1 && node.first
      return if call.is_a?(Prism::CallNode) && call.receiver.is_a?(Prism::CallNode) && call.receiver.name == :s &&
                call.name.to_s == name.to_s && call.arguments.nil? && call.block.nil?

      raise BuildError, Fmspec::Messages.t(:"builder.name_cannot_be_written_as_s", what: what, name: name.to_s.inspect, name3: name)
    end

    # 状態変数を加える。プロセスと移行の展開は、識別子でない名前でここを呼ぶ。
    def add_state(name, type, locations, initial: NONE, initial_in: NONE)
      claim(name, Fmspec::Messages.t(:"builder.state_variable"))
      type = Types.coerce(type, Fmspec::Messages.t(:"builder.state_variable_2", name: name))
      entry = { name: name.to_sym, type: type, source: source_of(locations) }
      if initial_in.equal?(NONE) == initial.equal?(NONE)
        raise BuildError, Fmspec::Messages.t(:"builder.state_variable_takes_exactly_one_of", name: name)
      end

      if initial_in.equal?(NONE)
        entry[:initial] = initial_node(name, type, initial)
      else
        candidates = initial_candidates(name, type, initial_in)
        raise BuildError, Fmspec::Messages.t(:"builder.initial_in_of_state_variable_is", name: name) if candidates.empty?

        entry[:initial_in] = candidates.map { |v| initial_node(name, type, v) }
      end
      @states << entry
      nil
    end
    private :add_state

    # Ghost State（仕様書 §12.3）。履歴を記録する有限の補助状態で、モデルの上では普通の状態変数である。
    # 実装との照合では、実際の外部イベント（fake が記録した呼び出しなど）から観測する。
    def ghost(name, type, initial:)
      Builder.identifier!(name, Fmspec::Messages.t(:"builder.state_variable"))
      add_state(name, type, caller_locations(1, 1), initial: initial)
      @states.last[:ghost] = true
      nil
    end

    # 操作の公開引数の動的ドメイン。action の引数に、型の代わりに渡す。
    # ブロックは、状態と前の公開引数を受け取り、Set か List の式を返す（invariant と同じ構文）。
    #
    #   action :drop, x: domain { |s| s.items } do |s, x| ... end
    def domain(*rest, **options, &block)
      location = caller_locations(1, 1)&.first
      where = location && "#{location.path}:#{location.lineno}"
      raise BuildError, Fmspec::Messages.t(:"builder.domain_a_block_is_required", where: where) unless block
      raise BuildError, Fmspec::Messages.t(:"builder.domain_domain_takes_no_arguments", where: where) unless rest.empty? && options.empty?

      InvariantAST::Domain.new(block, location)
    end

    # 初期条件。初期値の候補の組み合わせのうち、真になるものだけが初期状態になる。
    #
    #   initially { |s| s.ack == s.rdy }
    def initially(*rest, **options, &block)
      location = caller_locations(1, 1)&.first
      where = location && "#{location.path}:#{location.lineno}"
      raise BuildError, Fmspec::Messages.t(:"builder.initial_condition_a_block_is_required", where: where) unless block
      raise BuildError, Fmspec::Messages.t(:"builder.initial_condition_initially_takes_no_arguments", where: where) unless rest.empty? && options.empty?
      raise BuildError, Fmspec::Messages.t(:"builder.only_one_initially_is_allowed") if @initially

      expr, projection, values = InvariantAST.convert(builder: self, name: nil, block: block, location: location,
                                                      snapshot: @ast_snapshot, method: :initially)
      @initially = expr
      @ast_records << [{ "kind" => "initial", "name" => "initial" }, projection, values]
      nil
    end

    # 定数。式ブロックから、状態変数と同じように `s.名前` で参照できる。
    # 複合型の値は、型を添えて書く（`constant :menu, set_of(item), Set[:apple, :bread]`）。
    #
    # 定数の値（`Model#with` で上書きしたなら、上書きした値）を Ruby の値で返す。
    # 状態の型やプロセスの数を定数で決めるのに使える（`cap = constant :capacity, 3`、`int(0..cap + 1)`）。
    def constant(name, *args)
      Builder.identifier!(name, Fmspec::Messages.t(:"builder.constant"))
      claim(name, Fmspec::Messages.t(:"builder.constant"))
      raise BuildError, Fmspec::Messages.t(:"builder.write_constant_as_constant_name_value") unless [1, 2].include?(args.length)

      key = name.to_sym
      overridden = @overrides.key?(key)
      @overridden << key if overridden
      value = overridden ? @overrides[key] : args.last
      if args.length == 1
        declared = Expr.lift(args[0], enums: declared_enums)
        @constant_types[key] = Types.kind_type(declared.kind)
        @constants[key] = overridden ? Expr.lift(value, declared.kind, enums: declared_enums).expect(declared.kind, Fmspec::Messages.t(:"builder.override_value_of_constant", name: name)) : declared
      else
        type = Types.coerce(args[0], Fmspec::Messages.t(:"builder.constant_2", name: name))
        @constant_types[key] = type
        type.check!(value, overridden ? Fmspec::Messages.t(:"builder.override_value_of_constant", name: name) : Fmspec::Messages.t(:"builder.value_of_constant", name: name))
        @constants[key] = Expr.lift(value, type.kind, enums: declared_enums)
      end
      value
    end

    # 操作。キーワードは公開引数で、値はそのドメイン（型、または整数の範囲）。
    # ブロックは、状態と各引数を受け取る。それらは値を持たず、ブロックの中の式ブロック（guard など）で名前として参照する。
    def action(name, **params, &block)
      raise BuildError, Fmspec::Messages.t(:"builder.action_requires_a_block", name: name) unless block

      claim(name, Fmspec::Messages.t(:"builder.action"), :action)
      builder = ActionBuilder.new(self, name.to_sym, params, source_of(caller_locations(1, 1)))
      action, contracts = builder.build(&block)
      @actions << action
      @contracts.concat(contracts)
      @such_that_checks[name.to_s] = builder.such_that_check if builder.such_that_check
      builder.ast_records.each { |record| @ast_records << [record, nil] }
      nil
    end

    # 並行するプロセス（仕様書 §12.4）。`count` 個のインスタンスを持つ。
    # ブロックはインスタンスごとに、インスタンスの番号（0から）を受け取って実行する普通の Ruby で、
    # 中で使うメソッド（local、step、on_crash）は Fmspec::Process::Body にある。
    #
    #   process :incr, count: 2 do
    #     local :seen, int(0..2), initial: 0
    #     step(:load) { |s| update(:seen) { s.count } }
    #     step(:store) { |s| update(:count) { s.seen + 1 } }
    #   end
    #
    # 式ブロックからは、`s.incr[0].seen`、`s.incr[0].pc`、`s.incr[0].done` で各インスタンスの状態を参照する。
    #
    # `crash:` を書くと、ステップの境界でインスタンスがクラッシュする操作 `incr[0].crash` を加える。
    #
    #   crash        :abort（クラッシュしたインスタンスは終わる）か :restart（最初のステップからやり直す）
    #   crash_at     クラッシュしうる位置（そのステップを実行する前）。既定は最初のステップを除くすべてのステップ
    #   max_crashes  :restart のとき、インスタンスごとのクラッシュの回数の上限。既定は1
    #   retries      :restart のとき、実装が再試行する回数。尽きたあとのクラッシュでは、インスタンスは :crashed で終わる。
    #                max_crashes: とは一緒に書けない
    #   symmetric    真なら、インスタンスを入れ替えても区別がないと宣言する（`symmetric` を参照）
    def process(name, count: 1, crash: nil, crash_at: nil, max_crashes: nil, retries: nil, symmetric: false, &body)
      raise BuildError, Fmspec::Messages.t(:"builder.process_requires_a_block", name: name) unless body

      declared = caller_locations(1, 1)

      claim(name, Fmspec::Messages.t(:"builder.process"))
      raise BuildError, Fmspec::Messages.t(:"builder.count_of_process_must_be_an", name: name, count: count.inspect) unless count.is_a?(Integer) && count >= 1

      name = name.to_sym
      bodies = Array.new(count) { |id| Process::Body.new(self, name).tap { |b| b.instance_exec(id, &body) } }
      labels = bodies.first.steps.map(&:first)
      raise BuildError, Fmspec::Messages.t(:"builder.process_has_no_steps", name: name) if labels.empty?
      unless bodies.all? { |b| b.steps.map(&:first) == labels }
        raise BuildError, Fmspec::Messages.t(:"builder.the_step_names_and_order_of", name: name)
      end

      crash = crash_options(name, labels, bodies, crash, crash_at, max_crashes, retries)
      pc = enum(:"#{name}.pc", *labels, :done, *(crash && crash[:crashed] ? [:crashed] : []))
      bodies.each_with_index do |b, id|
        add_state(:"#{name}[#{id}].pc", pc, declared, initial: labels.first)
        b.locals.each { |local, type, initial, _| add_state(:"#{name}[#{id}].#{local}", type, declared, **initial) }
        add_state(:"#{name}[#{id}].crashes", int(0..crash[:max_crashes]), declared, initial: 0) if crash && crash[:mode] == :restart
      end
      @processes[name] = { count: count, steps: labels }
      @processes[name][:crash] = crash[:mode] if crash
      @processes[name][:retries] = crash[:max_crashes] if crash&.dig(:discard)
      location = caller_locations(1, 1)&.first
      bodies.each_with_index do |b, id|
        process_steps(name, id, b, pc)
        process_crash(name, id, b, pc, labels, crash, location) if crash
      end
      if symmetric
        raise BuildError, Fmspec::Messages.t(:"builder.symmetric_of_process_needs_at_least", name: name) if count < 2

        @symmetry << bodies.each_with_index.map do |b, id|
          crashes = crash && crash[:mode] == :restart ? ["#{name}[#{id}].crashes"] : []
          ["#{name}[#{id}].pc", *b.locals.map { |local, *| "#{name}[#{id}].#{local}" }, *crashes]
        end
      end
      nil
    end

    # 対称性による削減（docs/plans/refinement_symmetry_constants.md の3）。
    # 入れ替えても区別のない要素を、状態変数のブロックの列で宣言する。各ブロックは状態変数の名前の配列で、
    # 同じ位置の状態変数は同じ型を持つ。`symmetric [:pc_a, :seen_a], [:pc_b, :seen_b]`。
    # 検査は、隣り合うブロックを入れ替えてもモデルが変わらないことを確かめてから、代表元だけを探索する。
    def symmetric(*blocks)
      blocks = blocks.map { |b| Array(b).map(&:to_s) }
      raise BuildError, Fmspec::Messages.t(:"builder.symmetric_needs_at_least_two_blocks") if blocks.length < 2

      @symmetry << blocks
      nil
    end

    # 状態不変条件。ブロックは実行せず、Prism の構文木から、本体の式1つを IR に変換する。
    # 名前はシンボルリテラルで書き、ブロックは直接付ける。
    #
    #   invariant(:within_capacity) { |s| s.sold >= 0 && s.sold <= s.capacity }
    #
    # 定数は IR で名前参照（{"const": 名前}）にするので、`Model#with` で作り直したモデルでは、その宣言の値で評価される。
    def invariant(name, *rest, **options, &block)
      location = caller_locations(1, 1)&.first
      where = location && "#{location.path}:#{location.lineno}"
      raise BuildError, Fmspec::Messages.t(:"builder.invariant_a_block_is_required", name: name, where: where) unless block
      unless rest.empty? && options.empty?
        raise BuildError, Fmspec::Messages.t(:"builder.invariant_invariant_takes_only_a_name", name: name, where: where)
      end

      claim(name, Fmspec::Messages.t(:"builder.invariant"), :invariant)
      expr, projection, values = InvariantAST.convert(builder: self, name: name, block: block, location: location,
                                                      snapshot: @ast_snapshot)
      # 宣言の記録は、モデルへの登録と同じステップで作り、登録した宣言を指す。記録の名前は、登録した宣言の名前から読む。
      entry = { "name" => name.to_s, "expr" => expr, "source" => source_of([location]) }
      @invariants << entry
      @ast_records << [entry, projection, values]
      nil
    end

    # 到達できることの検査（docs/plans/reachability.md）。ブロックが真になる状態に到達できるかを、
    # `Model#reachability` が検査する。安全性の検査（`check`）には入らない。
    # 意味は「不変条件 ¬p が破れる」と同じなので、IR では `reachable.名前` の不変条件（`{"not": [p]}`）に還元する。
    #
    #   reachable(:stock_exhausted) { |s| s.stock == 0 }
    def reachable(name, *rest, **options, &block)
      location = caller_locations(1, 1)&.first
      where = location && "#{location.path}:#{location.lineno}"
      raise BuildError, Fmspec::Messages.t(:"builder.reachability_check_a_block_is_required", name: name, where: where) unless block
      unless name.is_a?(Symbol) && rest.empty? && options.empty?
        raise BuildError, Fmspec::Messages.t(:"builder.reachability_check_reachable_takes_a_single", name: name, where: where)
      end

      qualified = :"reachable.#{name}"
      claim(qualified, Fmspec::Messages.t(:"builder.invariant"), :invariant)
      expr, projection, values = InvariantAST.convert(builder: self, name: nil, block: block, location: location,
                                                      snapshot: @ast_snapshot, method: :reachable,
                                                      what: Fmspec::Messages.t(:"builder.reachability_check", name: name))
      entry = { "name" => qualified.to_s, "expr" => { "not" => [expr] }, "source" => source_of([location]) }
      @reachables << entry
      @ast_records << [{ "kind" => "reachable", "name" => qualified.to_s }, projection, values]
      nil
    end

    # 構文木から作る式（invariant、guard など）の中で使う、名前を付けた式。ブロックは実行しない。式ブロックの中の `名前(引数, ...)` は、本体の引数の参照を呼び出しの引数に
    # 置き換えた式を表す。本体は閉じていて、参照できるのは、定義の引数、本体の中のブロックの引数、`const(:名前)` で
    # 書く定数と、定義の位置の構築時の値だけである。本体からは、それより前の定義を呼べる。
    #
    #   define(:ready) { |c| c[:rdy] == c[:ack] }
    #   action(:send) { |s| guard { ready(s.in) } }
    def define(name, *rest, **options, &block)
      location = caller_locations(1, 1)&.first
      where = location && "#{location.path}:#{location.lineno}"
      raise BuildError, Fmspec::Messages.t(:"builder.definition_a_block_is_required", name: name, where: where) unless block
      unless name.is_a?(Symbol) && rest.empty?
        raise BuildError, Fmspec::Messages.t(:"builder.definition_define_takes_a_single_name", name: name, where: where)
      end
      unless options.empty?
        raise BuildError, Fmspec::Messages.t(:"builder.definition_a_definition_with_parameter_and", name: name, where: where, name3: name)
      end

      @ast_definitions << InvariantAST.define(builder: self, name: name, block: block, location: location,
                                              snapshot: @ast_snapshot, index: @ast_definitions.length)
      nil
    end

    # IR の関数になる定義（docs/plans/recursive_define.md）。引数の型をキーワード引数に、戻り値の型を `returns:` に書く。
    # 展開せず、呼び出しは IR の `call` になる。本体は `decreases(減少量) { 式 }` の形で、自分自身とそれより前の定義を
    # 呼べる。呼び出しのたびに、減少量が0以上で、呼び出し元より小さいことを検査する。自分自身を呼ばない関数は、減少量を
    # 省いて本体に式だけを書ける（減少量は 0 になる）。本体からは、関数の引数のほかに、定数を `const(:名前)` で参照でき、
    # 外側のローカル変数と Ruby の定数を構築時の値として読める。
    #
    #   function(:sum_from, l: list_of(int(0..9), max: 4), i: int(0..4), returns: int(0..36)) do |l, i|
    #     decreases(l.size - i) { i >= l.size ? 0 : l[i] + sum_from(l, i + 1) }
    #   end
    def function(name, *rest, **options, &block)
      location = caller_locations(1, 1)&.first
      where = location && "#{location.path}:#{location.lineno}"
      raise BuildError, Fmspec::Messages.t(:"builder.function_a_block_is_required", name: name, where: where) unless block
      unless name.is_a?(Symbol) && rest.empty?
        raise BuildError, Fmspec::Messages.t(:"builder.function_function_takes_the_name_symbol", name: name, where: where)
      end

      returns = options.fetch(:returns) do
        raise BuildError, Fmspec::Messages.t(:"builder.function_give_the_return_type_as", name: name, where: where)
      end
      types = options.except(:returns).to_h do |parameter, type|
        [parameter, Types.coerce(type, Fmspec::Messages.t(:"builder.parameter_of_function", name: name, parameter: parameter))]
      end
      function = InvariantAST.function(builder: self, name: name, types: types,
                                       returns: Types.coerce(returns, Fmspec::Messages.t(:"builder.return_value_of_function", name: name)),
                                       block: block, location: location, snapshot: @ast_snapshot,
                                       index: @ast_definitions.length)
      @ast_definitions << function
      @functions << function.ir.merge("source" => source_of([location]))
      @ast_records << [function.record, nil, nil]
      nil
    end

    # 名前 `name` の define の定義。なければ nil。
    def ast_definition(name) = @ast_definitions.find { |definition| definition.name == name }

    attr_reader :ast_definitions

    # 終端条件。真になる状態は、有効な遷移がなくてもデッドロックとみなさない。ブロックは実行せず、本体の式1つを IR に変換する。
    #
    #   terminal { |s| s.sold == s.capacity }
    def terminal(*rest, **options, &block)
      location = caller_locations(1, 1)&.first
      where = location && "#{location.path}:#{location.lineno}"
      raise BuildError, Fmspec::Messages.t(:"builder.terminal_condition_a_block_is_required", where: where) unless block
      raise BuildError, Fmspec::Messages.t(:"builder.terminal_condition_terminal_takes_no_arguments", where: where) unless rest.empty? && options.empty?
      raise BuildError, Fmspec::Messages.t(:"builder.only_one_terminal_is_allowed") if @terminal

      expr, projection, values = InvariantAST.convert(builder: self, name: nil, block: block, location: location,
                                                      snapshot: @ast_snapshot, method: :terminal)
      @terminal = expr
      @ast_records << [{ "kind" => "terminal", "name" => "terminal" }, projection, values]
      nil
    end

    # 移行（仕様書 §12.5）。段階 `phases` を順に進む。ブロックの中で使うメソッド（advance、holds）は
    # Fmspec::Migration::Body にある。意味は Fmspec::Migration を参照。
    #
    #   migration :rename, phases: %i[initial dual_write backfilled contracted] do
    #     advance(:backfilled) { |s| guard { s.unmigrated == 0 } }
    #     holds(:copied, during: %i[backfilled contracted]) { |s| s.new_name == s.old_name }
    #   end
    #
    # 式ブロックからは、`s.rename.phase`、`s.rename.reached(:backfilled)`、`s.rename.during(:a, :b)` で段階を参照する。
    def migration(name, phases:, &block)
      claim(name, Fmspec::Messages.t(:"builder.migration"))
      declared = caller_locations(1, 1)
      name = name.to_sym
      phases = Array(phases).map(&:to_sym)
      raise BuildError, Fmspec::Messages.t(:"builder.phases_of_migration_needs_at_least", name: name) if phases.length < 2
      raise BuildError, Fmspec::Messages.t(:"builder.phase_names_of_migration_are_duplicated", name: name) unless phases.uniq.length == phases.length

      body = Migration::Body.new(name, phases)
      # ブロックは普通の Ruby で、中の advance と holds のブロックが式ブロックである。
      body.instance_eval(&block) if block
      add_state(:"#{name}.phase", enum(:"#{name}.phase", *phases), declared, initial: phases.first)
      @migrations[name] = phases
      phase = reference(:"#{name}.phase", "var")
      phases.each_cons(2) do |from, to|
        action = :"#{name}.#{to}"
        claim(action, Fmspec::Messages.t(:"builder.action"), :action)
        steps, location = body.advances[to] || [proc { |_s| nil }, caller_locations(1, 1)&.first]
        builder = Migration::StepBuilder.new(self, action, source_of([location]), phase, from, to)
        built, contracts = builder.build(&steps)
        @actions << built
        @contracts.concat(contracts)
        builder.ast_records.each { |record| @ast_records << [record, nil] }
      end
      body.invariants.each do |invariant, during, condition, location|
        qualified = :"#{name}.#{invariant}"
        claim(qualified, Fmspec::Messages.t(:"builder.invariant"), :invariant)
        node, projection, values = InvariantAST.convert(
          builder: self, name: nil, block: condition, location: location, snapshot: @ast_snapshot,
          method: :holds, what: Fmspec::Messages.t(:"builder.invariant_2", qualified: qualified)
        )
        @ast_records << [{ "kind" => "holds", "name" => qualified.to_s }, projection, values]
        expr = Expr.new(node, :bool)
        node = Migration::Ref.new(self, name, phases, "var").during(*during).implies(expr).node
        @invariants << { "name" => qualified.to_s, "expr" => node, "source" => source_of([location]) }
      end
      nil
    end

    # 有界応答性（仕様書 §12.5）。トリガーが起きたら、数えるステップで `within` 以内に応答が起きる。
    # ブロックの中で使うメソッド（trigger、response）は Fmspec::Response::Body にある。意味は Fmspec::Response を参照。
    #
    #   counting     数えるステップの操作の名前の配列。省略時はすべての操作
    #   on_terminal  :violation（既定。果たされていない義務を残して終端状態に至れば違反）か :allowed
    #
    #   responds(:settled, within: 3, counting: [:run_job]) do
    #     trigger { |s| s.queued }
    #     response { |s| s.status != :pending }
    #   end
    #
    # 経過を状態変数 `名前.elapsed` に持ち、不変条件 `名前` として検査する。
    def responds(name, within:, counting: nil, on_terminal: :violation, &block)
      raise BuildError, Fmspec::Messages.t(:"builder.bounded_response_requires_a_block", name: name) unless block
      raise BuildError, Fmspec::Messages.t(:"builder.within_of_bounded_response_must_be", name: name, within: within.inspect) unless within.is_a?(Integer) && within >= 0
      unless %i[violation allowed].include?(on_terminal)
        raise BuildError, Fmspec::Messages.t(:"builder.on_terminal_of_bounded_response_must", name: name, on_terminal: on_terminal.inspect)
      end

      claim(name, Fmspec::Messages.t(:"builder.invariant"), :invariant)
      claim(:"#{name}.elapsed", Fmspec::Messages.t(:"builder.state_variable"))
      # ブロックは普通の Ruby で、中の trigger と response のブロックが式ブロックである。
      body = Response::Body.new(self, name)
      body.instance_eval(&block)
      raise BuildError, Fmspec::Messages.t(:"builder.bounded_response_requires_a_trigger", name: name) unless body.triggers[:defined]
      raise BuildError, Fmspec::Messages.t(:"builder.bounded_response_requires_a_response", name: name) unless body.responses[:defined]

      @responses << Response::Spec.new(name: name.to_s, trigger: body.triggers, response: body.responses, within: within,
                                       counting: counting && Array(counting).map(&:to_s), on_terminal: on_terminal)
      @ast_records.concat(body.ast_records)
      nil
    end

    # 上限のない応答（docs/plans/liveness.md）。トリガーが真になった状態から、`fair:` の操作を弱公平とする実行で、
    # 応答がいつか必ず真になる。トリガーと応答は、状態を受け取って Bool を返すブロックで書く。
    # 検査は `Model#liveness`（探索器の報告で、判定ゲートの検査を受けない）。安全性の検査（`check`）には入らない。
    #
    #   leads_to(:settled, fair: [:work]) do
    #     trigger { |s| s.queued }
    #     response { |s| s.done }
    #   end
    def leads_to(name, fair: [], &block)
      raise BuildError, Fmspec::Messages.t(:"builder.unbounded_response_a_block_is_required", name: name) unless block
      raise BuildError, Fmspec::Messages.t(:"builder.the_name_of_an_unbounded_response", name: name.inspect) unless name.is_a?(Symbol)

      body = Liveness::Body.new(self, name)
      body.instance_eval(&block)
      %i[trigger response].each do |what|
        raise BuildError, Fmspec::Messages.t(:"builder.unbounded_response_requires", name: name, what: what) unless body.parts.key?(what)
      end

      %i[trigger response].each do |what|
        qualified = :"leads_to.#{name}.#{what}"
        claim(qualified, Fmspec::Messages.t(:"builder.invariant"), :invariant)
        expr, projection, values, location = body.parts.fetch(what)
        entry = { "name" => qualified.to_s, "expr" => expr, "source" => source_of([location]) }
        @reachables << entry
        @ast_records << [entry, projection, values]
      end
      @leads << { name: name, fair: Array(fair).map(&:to_s) }
      nil
    end

    # ---- 組み立て ----

    # 名前を、状態変数（`ref` は "var" か "next"）または定数の式にする。
    def reference(name, ref)
      index = @states.index { |s| s[:name] == name }
      return Expr.new({ ref => index }, @states[index][:type].kind) if index
      return @constants[name] if @constants.key?(name)

      raise BuildError, Fmspec::Messages.t(:"builder.undefined_state_variable_or_constant", name: name)
    end

    # 構文木から作る式の、状態の参照 `s.名前`。状態変数は宣言順の添字にする。定数は `const(:名前)` で参照する。
    # `ref` は、遷移前の状態なら "var"、遷移契約の遷移後の状態なら "next"。
    def ast_reference(name, ref = "var")
      index = @states.index { |s| s[:name] == name }
      return Expr.new({ ref => index }, @states[index][:type].kind) if index

      if @constants.key?(name)
        raise BuildError, Fmspec::Messages.t(:"builder.constant_is_referenced_as_const_s", name: name, name3: name)
      end

      raise BuildError, Fmspec::Messages.t(:"builder.the_state_of_process_cannot_be", name: name) if @processes.key?(name) && ref == "next"
      raise BuildError, Fmspec::Messages.t(:"builder.the_state_of_process_is_referenced", name: name, name3: name) if @processes.key?(name)
      if @migrations.key?(name)
        raise BuildError, Fmspec::Messages.t(:"builder.the_phase_of_migration_is_referenced", name: name, name3: name, name4: name, name5: name)
      end

      raise BuildError, Fmspec::Messages.t(:"builder.undefined_state_variable", name: name)
    end

    def ast_process?(name) = @processes.key?(name)
    def ast_migration?(name) = @migrations.key?(name)
    # 合成の接頭辞か（Composer だけが真を返す）。
    def ast_part?(_name) = false

    # 構文木から作る式の、移行の段階の参照（`s.移行.phase` など）。遷移前の状態だけを参照する。
    def ast_migration(name) = Migration::Ref.new(self, name, @migrations.fetch(name), "var")
    def ast_process_count(name) = @processes.fetch(name)[:count]

    # invariant の、プロセスのインスタンスの状態への参照。`name` は pc、done、crashed、crashes か、ローカル変数。
    def ast_instance_reference(process, id, name)
      Process::Ref.new(self, process, @processes.fetch(process), "var").instance(id).reference(name, "var")
    end

    # 構文木から作る式の、定数の参照 `const(:名前)`。IR の名前付き参照にし、使った定数を記録する。
    def ast_constant(name)
      raise BuildError, Fmspec::Messages.t(:"builder.undefined_constant", name: name) unless @constants.key?(name)

      @ast_constants[name] = @constants[name]
      Expr.new({ "const" => name.to_s }, @constant_types.fetch(name).kind)
    end

    # 状態変数か定数の名前か。
    def defined?(name) = @states.any? { |s| s[:name] == name.to_sym } || @constants.key?(name.to_sym)

    def state_index(name)
      @states.index { |s| s[:name] == name.to_sym } or raise BuildError, Fmspec::Messages.t(:"builder.undefined_state_variable", name: name)
    end

    def claim_contract(name)
      claim(name, Fmspec::Messages.t(:"builder.transition_contract"), :contract)
    end

    # `definition` は、上書きを受け取ってモデルを作り直す手続き（`Model#with` が使う）。
    def build(definition: nil)
      unknown = @overrides.keys - @overridden
      raise BuildError, Fmspec::Messages.t(:"builder.constants_that_were_not_declared_cannot", unknown: unknown.join(', ')) unless unknown.empty?

      ir = to_ir
      # 構文木とIRの対応は、到達できることの検査の不変条件を加えたIRと照らす。加えるのは不変条件の末尾だけなので、
      # ほかの宣言の対応は変わらない。
      reach_ir = @reachables.empty? ? nil : ir.merge("invariants" => ir["invariants"] + @reachables)
      Model.new(@name.to_sym, ir, ghosts: @states.select { |s| s[:ghost] }.map { |s| s[:name] },
                                  processes: @processes, definition: definition, overrides: @overrides,
                                  ast_checks: check_invariant_ast(reach_ir || ir), reach_ir: reach_ir, leads: @leads,
                                  such_that_checks: @such_that_checks)
    end

    # invariant、terminal、initially と、操作の式ブロック（guard、update、returns、ensures）の宣言ごとに、構文木とIRの
    # 対応を中核の検証済みの検査で確かめる。不変条件の名前（終端条件は
    # シンボル :terminal、初期条件は :initial、操作の guard は [:guard, 操作の名前]、更新式は [:update, 操作の名前, 状態変数の名前]、
    # 出力は [:output, 操作の名前]、遷移契約は [:contract, 遷移契約の名前]）から、
    # "verified"（対応を確かめた）への Hash を返す。対応しないか、対応を定めていない構文を含むなら、変換器の誤りか
    # 変換器と中核の受理文法のずれなので InternalError にする。
    def check_invariant_ast(ir)
      return {} if @ast_records.empty?

      # 不変条件の記録は、登録した宣言（entry）から名前を読む。終端条件の記録は、IRの terminal を指す。
      # 操作の式の記録は、操作の名前と、外側の名前と、ブロック（guard はブロックの列、更新式と出力は値）を持つ。
      # 構築時の値は、名前と値（リテラルの射影）の組の列 "values" にする。
      phases = @migrations.map { |name, list| { "name" => name.to_s, "variants" => list.map(&:to_s) } }
      records = @ast_records.map do |entry, projection, values|
        record = { "kind" => entry.fetch("kind", "invariant"), "name" => entry.fetch("name") }
        record["block"] = projection if projection
        record["values"] = InvariantAST.value_records(values) unless values.nil? || values.empty?
        # 有界応答性の展開は、初期条件をモニタの初期条件との all で1つずつ包む（Response.constrain）。
        record["wrapped"] = @responses.length if record["kind"] == "initial"
        # trigger と response は、その有界応答性のモニタの初期条件を指す。モニタの初期条件は、宣言した順に
        # それまでの初期条件と all でまとめるので、外側から数えた深さは後に宣言した数で、最初のモニタは initially が
        # なければ all で包まれない（Response.constrain）。
        if %w[trigger response].include?(record["kind"])
          position = @responses.index { |spec| spec.name == record["name"] }
          record["depth"] = @responses.length - 1 - position
          record["leaf"] = position.zero? && @initially.nil?
        end
        record = record.merge(entry.slice("blocks", "scope", "target", "value", "action", "block", "values", "process",
                                          "parameters", "body",
                                          "gotos", "lets", "index", "prefix"))
        # 移行の段階の列。式ブロックの s.移行.reached などが段階の順を使う。検査器はIRの列挙型 移行.phase と照らす。
        phases.empty? ? record : record.merge("phases" => phases)
      end
      # プロセスごとのインスタンスの数。インスタンスをたどる書き方の展開の数で、検査器はIRの状態変数と突き合わせる。
      instances = @processes.map { |process, entry| { "name" => process.to_s, "count" => entry.fetch(:count) } }
      # 式ブロックの中で展開した define の定義。展開した定義の本体から呼ぶ定義も展開しているので、
      # 宣言した順に並べたこの列でも、本体から呼ぶ定義は前にある。再帰的な定義は展開しないので入れない。
      definitions = @ast_definitions.grep(InvariantAST::Definition).select(&:used).map(&:projection)
      InvariantAST.verify!(records, ir, instances: instances, definitions: definitions)
    end

    def declared_enums = @enums.values

    private

    # 省略されたキーワード引数の印。
    NONE = Object.new.freeze

    def initial_node(name, type, initial)
      if Types.scalar?(type.kind)
        value = type.literal(initial)
        if type.is_a?(Types::Int) && !value.between?(type.min, type.max)
          raise BuildError, Fmspec::Messages.t(:"builder.initial_value_of_state_variable_is", name: name, value: value, type: type)
        end

        Expr.lift(value, type.kind).node
      else
        type.check!(initial, Fmspec::Messages.t(:"builder.initial_value_of_state_variable", name: name))
        Expr.lift(initial, type.kind, enums: declared_enums).node
      end
    end

    def initial_candidates(name, type, initial_in)
      case initial_in
      when Types::Int then initial_in.min.upto(initial_in.max).to_a
      when Types::Bool, :bool then [false, true]
      when Types::Enum then initial_in.labels
      when Types::Common
        raise BuildError, Fmspec::Messages.t(:"builder.initial_in_of_state_variable_accepts", name: name)
      when Enumerable then initial_in.to_a
      else raise BuildError, Fmspec::Messages.t(:"builder.initial_in_of_state_variable_must", name: name)
      end
    end

    def to_ir
      ir = {
        "ir_version" => 1,
        "name" => @name.to_s,
        "enums" => @enums.values.map { |e| { "name" => e.name.to_s, "variants" => e.labels.map(&:to_s) } },
        "states" => @states.each_with_index.map do |s, i|
          initial = s.key?(:initial_in) ? { "initial_in" => s[:initial_in] } : { "initial" => s[:initial] }
          { "id" => i, "name" => s[:name].to_s, "type" => s[:type].to_ir, **initial, "source" => s[:source] }
        end,
        "actions" => @actions,
        "invariants" => @invariants,
        "contracts" => @contracts
      }
      unless @ast_constants.empty?
        ir["constants"] = @ast_constants.map do |name, value|
          { "name" => name.to_s, "type" => @constant_types.fetch(name).to_ir, "value" => value.node }
        end
      end
      ir["functions"] = @functions unless @functions.empty?
      terminal = @terminal || processes_done
      ir["terminal"] = terminal if terminal
      ir["initial_constraint"] = @initially if @initially
      ir["symmetry"] = @symmetry unless @symmetry.empty?
      @responses.empty? ? ir : Response.expand(ir, @responses)
    end

    # プロセスのインスタンス `id` のステップを、操作に展開する。
    def process_steps(name, id, body, pc)
      prefix = "#{name}[#{id}]"
      scope = Process::Scope.new(self, prefix, body.locals.map(&:first), process: name, instance: id)
      index = state_index(:"#{prefix}.pc")
      labels = pc.labels
      body.steps.each_with_index do |(label, block, location), k|
        action = :"#{prefix}.#{label}"
        claim(action, Fmspec::Messages.t(:"builder.action"), :action)
        builder = Process::StepBuilder.new(scope, action, source_of([location]),
                                           { index: index, type: pc, label: label }, pc[labels[k + 1]])
        built, contracts = builder.build(&block)
        @actions << built
        @contracts.concat(contracts)
        # 遷移契約の名前は、IRと同じく、インスタンスの接頭辞を付けた名前にする。
        builder.ast_records.each do |record|
          record = record.merge("name" => scope.qualify(record["name"])) if record["kind"] == "contract"
          @ast_records << [record, nil]
        end
      end
    end

    # `crash:` の指定を検査し、展開に使う形にする。`crash:` がなければ nil。
    def crash_options(name, labels, bodies, mode, at, max_crashes, retries)
      if mode.nil?
        unless at.nil? && max_crashes.nil? && retries.nil?
          raise BuildError, Fmspec::Messages.t(:"builder.process_crash_at_max_crashes_and", name: name)
        end
        raise BuildError, Fmspec::Messages.t(:"builder.process_on_crash_goes_with_crash", name: name) if bodies.any?(&:crash)

        return nil
      end
      raise BuildError, Fmspec::Messages.t(:"builder.crash_of_process_must_be_abort", name: name, mode: mode.inspect) unless %i[abort restart].include?(mode)
      if mode == :abort
        raise BuildError, Fmspec::Messages.t(:"builder.process_max_crashes_and_retries_go", name: name) unless max_crashes.nil? && retries.nil?
        if bodies.any? { |b| !b.durable.empty? }
          raise BuildError, Fmspec::Messages.t(:"builder.process_a_durable_local_variable_is", name: name)
        end
      end
      raise BuildError, Fmspec::Messages.t(:"builder.process_max_crashes_and_retries_cannot", name: name) unless max_crashes.nil? || retries.nil?
      if retries && !(retries.is_a?(Integer) && retries >= 1)
        raise BuildError, Fmspec::Messages.t(:"builder.retries_of_process_must_be_an", name: name, retries: retries.inspect)
      end

      max_crashes = retries || max_crashes || 1 if mode == :restart
      if mode == :restart && !(max_crashes.is_a?(Integer) && max_crashes >= 1)
        raise BuildError, Fmspec::Messages.t(:"builder.max_crashes_of_process_must_be", name: name, max_crashes: max_crashes.inspect)
      end

      at = at.nil? ? labels.drop(1) : Array(at)
      unknown = at.reject { |label| label.is_a?(Symbol) && labels.include?(label) }
      raise BuildError, Fmspec::Messages.t(:"builder.crash_at_of_process_names_unknown", name: name, unknown: unknown.map(&:inspect).join(', ')) unless unknown.empty?
      raise BuildError, Fmspec::Messages.t(:"builder.process_there_is_no_position_where", name: name) if at.empty?

      { mode: mode, at: labels & at, max_crashes: max_crashes, discard: !retries.nil?, crashed: mode == :abort || !retries.nil? }
    end

    # プロセスのインスタンス `id` の、クラッシュの操作を加える。
    # on_crash がなければ、ソースの位置は process の宣言である。
    def process_crash(name, id, body, pc, labels, crash, declared)
      prefix = "#{name}[#{id}]"
      action = :"#{prefix}.crash"
      claim(action, Fmspec::Messages.t(:"builder.action"), :action)
      block, location = body.crash || [nil, declared]
      locals = body.locals.map do |local, *|
        [local, state_index(:"#{prefix}.#{local}"), body.durable.include?(local)]
      end
      plan = { mode: crash[:mode], pc: { index: state_index(:"#{prefix}.pc"), type: pc }, at: crash[:at],
               first: labels.first, locals: locals, max_crashes: crash[:max_crashes], discard: crash[:discard] }
      plan[:crashes] = state_index(:"#{prefix}.crashes") if crash[:mode] == :restart
      scope = Process::Scope.new(self, prefix, body.locals.map(&:first), process: name, instance: id)
      builder = Process::CrashBuilder.new(scope, action, source_of([location]), plan)
      built, contracts = builder.build(&block)
      @actions << built
      @contracts.concat(contracts)
      builder.ast_records.each do |record|
        record = record.merge("name" => scope.qualify(record["name"])) if record["kind"] == "contract"
        @ast_records << [record, nil]
      end
    end

    # 終端条件の既定。プロセスがあれば、すべてのインスタンスがプロセスを終えたこと。
    # `crash: :abort` と `retries:` のプロセスでは、クラッシュして終えたことも含む。
    def processes_done
      return nil if @processes.empty?

      done = @processes.flat_map do |name, p|
        Array.new(p[:count]) do |id|
          pc = reference(:"#{name}[#{id}].pc", "var")
          crashed = p[:crash] == :abort || p.key?(:retries)
          crashed ? { "any" => [pc.eq(:done).node, pc.eq(:crashed).node] } : pc.eq(:done).node
        end
      end
      done.length == 1 ? done[0] : { "all" => done }
    end

    # 名前の重複を拒否する。状態変数と定数は同じ名前空間で、操作、不変条件、遷移契約はそれぞれ別。
    def claim(name, what, space = :value)
      raise BuildError, Fmspec::Messages.t(:"builder.the_name_of_must_be_a", what: what, name: name.inspect) unless name.is_a?(Symbol) || name.is_a?(String)

      key = [space, name.to_sym]
      raise BuildError, Fmspec::Messages.t(:"builder.is_already_defined_as", what: what, name: name, names: @names[key]) if @names.key?(key)

      @names[key] = what
    end

    def source_of(locations)
      location = locations&.first
      location && { "file" => location.path, "line" => location.lineno }
    end
  end

  # 操作のブロックの中で使えるメソッド。
  class ActionBuilder
    include TypeFunctions

    # 受理と拒否の枝（と、枝の外）の更新と出力。`ast_updates` は update で書いた更新の、更新先から
    # ブロックの射影へ、`ast_output` は returns で書いた出力のブロックの射影。
    Branch = Struct.new(:updates, :output, :ast_updates, :ast_output) do
      def self.empty = new({}, nil, {}, nil)
    end

    def initialize(model, name, params, source)
      @model = model
      @name = name
      @source = source
      # 型、または動的ドメイン（domain）。
      @params = params.map do |param, domain|
        [param.to_sym, domain.is_a?(InvariantAST::Domain) ? domain : Types.coerce(domain, Fmspec::Messages.t(:"builder.parameter_of_action", name: name, param: param))]
      end
      @choices = []
      # 引数と内部選択の、動的ドメインの式。
      @domains = {}
      @guards = []
      @always = Branch.empty
      @accept = nil
      @reject = nil
      @condition = nil
      @branch = @always
      @ensures = []
      # guard のブロックの射影と、accept_if のブロックの射影と、外側の名前の記録（最後に変換したときのもの）。
      @ast_guards = []
      @ast_condition = nil
      @ast_scope = nil
      # ensures の、遷移契約の名前とブロックの射影。
      @ast_contracts = []
      # 操作の式ブロックが読んだ構築時の値。名前からリテラルの射影へ。
      @ast_values = {}
      # expr の、名前とブロックの射影の記録の列と、名前から本体の式の構文木への Hash。
      @ast_lets = []
      @let_bodies = {}
      # domain の記録の列（公開引数のドメインと、内部選択のドメインの {"index", "block"}）。
      @ast_domains = []
      @ast_choices = []
      # modifies で挙げた状態変数の番号から、その値の内部選択の式へ。such_that は遷移契約の名前。
      @modifies = {}
      @preserved = []
      @such_that = nil
    end

    # such_that のある操作の、満たせるかの検査に使う形（Model#feasibility）。such_that がなければ nil。
    # "condition" は guard に加えた条件、"guard" は guard のブロックの式（なければ nil）、"choices" は modifies の
    # 内部選択の番号の列。
    attr_reader :such_that_check

    # 操作の式ブロック（guard、update、returns、ensures）の、構文木とIRの対応の記録の列。
    #
    # 外側の名前の記録は、最後に変換したときのものを使う。内部選択は増えるだけなので、それより前に変換した
    # ブロックが参照する名前も含む。受理と拒否の枝の update と returns は、accept_if の条件式と
    # 合わせて、IRの ite に対応させる。
    def ast_records
      records = []
      # プロセスのステップでは、プロセスの名前、インスタンスの番号、ブロックの引数、ローカル変数を "process" に添える。
      values = @ast_values.empty? ? {} : { "values" => InvariantAST.value_records(@ast_values) }
      values = values.merge("process" => @ast_scope["process"]) if @ast_scope&.key?("process")
      values = values.merge("lets" => @ast_lets) unless @ast_lets.empty?
      scope = @ast_scope&.except("process")
      record = lambda do |kind, extra|
        records << { "kind" => kind, "name" => @name.to_s, "scope" => scope }.merge(extra).merge(values)
      end
      # such_that の条件は guard の連言の1つ目に置くので、guard のブロックは2つ目に対応する。
      guard = { "blocks" => @ast_guards }
      guard["prefix"] = 1 if @such_that
      record.("guard", guard) unless @ast_guards.empty?
      @always.ast_updates.each { |target, block| record.("update", "target" => state_name(target), "value" => block) }
      record.("output", "value" => @always.ast_output) if @always.ast_output
      branch_records(record) if @ast_condition
      step_records(record)
      records.concat(@ast_domains)
      @ast_choices.each { |choice| record.("choice", choice) }
      @ast_contracts.each do |name, block|
        records << { "kind" => "contract", "name" => name.to_s, "action" => @name.to_s, "scope" => scope,
                     "block" => block }.merge(values)
      end
      records
    end

    # プロセスのステップだけが持つ記録（StepBuilder の goto）。
    def step_records(_record); end

    # 受理と拒否の枝の update と returns の記録。
    def branch_records(record)
      accept = @accept || Branch.empty
      reject = @reject || Branch.empty
      (accept.ast_updates.keys | reject.ast_updates.keys).each do |target|
        value = branch_value(accept.ast_updates[target], reject.ast_updates[target])
        record.("update", "target" => state_name(target), "value" => value)
      end
      return unless accept.ast_output || reject.ast_output

      record.("output", "value" => branch_value(accept.ast_output, reject.ast_output))
    end

    # 操作のブロックを実行し、IRの操作と遷移契約を返す。
    def build(&block)
      unless block.arity.negative? || block.arity == @params.length + 1
        names = ["s", *@params.map(&:first)].join(", ")
        raise BuildError, Fmspec::Messages.t(:"builder.the_block_of_action_takes", name: @name, names: names)
      end

      args = []
      @params = @params.each_with_index.map do |(param, spec), i|
        type = spec.is_a?(InvariantAST::Domain) ? ast_domain(i, param, spec, args) : spec
        args << Expr.new({ "param" => i }, type.kind)
        [param, type]
      end
      @args = args
      instance_exec(Placeholder.new(Fmspec::Messages.t(:"builder.the_state_of_action", name: @name)),
                    *@params.map { |param, _| Placeholder.new(Fmspec::Messages.t(:"builder.parameter_of_action", name: @name, param: param)) }, &block)

      raise BuildError, Fmspec::Messages.t(:"builder.such_that_requires_modifies", name: @name) if @such_that && @modifies.empty?

      updates, output = merge
      contracts = contracts(output)
      action = {
        "name" => @name.to_s,
        "params" => bindings(@params, :param),
        "choices" => bindings(@choices, :choice),
        "guard" => such_that_guard(contracts, updates),
        "updates" => updates.map { |target, expr| { "target" => target, "expr" => expr.node } },
        "source" => @source
      }
      action["output"] = { "type" => output[1].to_ir, "expr" => output[0].node } if output
      [action, contracts]
    end

    # 列挙型。仕様の定義の `enum` と同じで、宣言済みの型を返す。
    def enum(name, *labels) = @model.enum(name, *labels)

    # 遷移の有効性。複数書くと、すべてが真のときに有効になる。ブロックは実行せず、本体の式1つを IR に変換する。
    # ブロックは引数を取らず、操作のブロックの引数（状態と公開引数）と、`名前 = one_of(...)` で
    # 代入した内部選択を、そのままの名前で参照する。
    #
    #   action :purchase, quantity: 1..2 do |s, quantity|
    #     guard { s.sold + quantity <= s.capacity }
    #   end
    def guard(*rest, **options, &block)
      location = caller_locations(1, 1)&.first
      where = location && "#{location.path}:#{location.lineno}"
      raise BuildError, Fmspec::Messages.t(:"builder.guard_of_action_a_block_is", name: @name, where: where) unless block
      raise BuildError, Fmspec::Messages.t(:"builder.guard_of_action_guard_takes_no", name: @name, where: where) unless rest.empty? && options.empty?

      top_level!("guard")
      expr, projection = convert_ast(block, location, :guard, Fmspec::Messages.t(:"builder.guard_of_action", name: @name))
      @guards << expr
      @ast_guards << projection
      nil
    end

    # 名前付きの式。`total = expr { s.sold + quantity }` と書くと、後に書く
    # 操作の式ブロックで、total をこの式として参照できる。ブロックの書き方は guard と同じで、式の型は参照した
    # 位置で決まる（`c ? :a : :b` のような、相手から型が決まる式も書ける）。式には、ブロック（量化や繰り返し）を
    # 書けない。式ブロックの中だけで参照でき、nil を返す。
    #
    #   action :purchase, quantity: 1..2 do |s, quantity|
    #     total = expr { s.sold + quantity }
    #     guard { total <= const(:capacity) }
    #     update(:sold) { total }
    #   end
    #
    # 内部の名前（宣言の記録の "lets"、中核の let_expands など）は let のまま変えない（docs/plans/notation_revision.md の7）。
    def expr(*rest, **options, &block)
      location = caller_locations(1, 1)&.first
      where = location && "#{location.path}:#{location.lineno}"
      raise BuildError, Fmspec::Messages.t(:"builder.expr_of_action_a_block_is", name: @name, where: where) unless block
      raise BuildError, Fmspec::Messages.t(:"builder.expr_of_action_expr_takes_no", name: @name, where: where) unless rest.empty? && options.empty?

      top_level!("expr")
      body, projection, name = convert_ast(block, location, :expr, Fmspec::Messages.t(:"builder.expr_of_action", name: @name), kind: nil)
      @let_bodies[name] = body
      @ast_lets << { "name" => name.to_s, "block" => projection }
      nil
    end

    # 以前の名前付きの式の書き方。`expr` で書くことを案内する。
    def let(*)
      location = caller_locations(1, 1)&.first
      raise BuildError, Fmspec::Messages.t(:"builder.let_of_action_write_a_named", name: @name, location: location && "#{location.path}:#{location.lineno}")
    end

    # 状態更新。`update(:sold) { s.sold + quantity }`。同時代入で、書かれていない変数は維持する。
    # 式は遷移前の状態で評価する。ブロックの書き方は guard と同じ。
    def update(target = nil, *rest, **options, &block)
      location = caller_locations(1, 1)&.first
      head = Fmspec::Messages.t(:"builder.update_of_in_action", name: @name, target: target, location: location && "#{location.path}:#{location.lineno}")
      raise BuildError, Fmspec::Messages.t(:"builder.a_block_is_required", head: head) unless block
      unless target.is_a?(Symbol) && rest.empty? && options.empty?
        raise BuildError, Fmspec::Messages.t(:"builder.update_takes_the_name_of_the", head: head)
      end

      index = @model.state_index(target)
      type = @model.states[index][:type]
      raise BuildError, Fmspec::Messages.t(:"builder.modifies_and_update", name: @name, target: target) if @modifies.key?(index)
      raise BuildError, Fmspec::Messages.t(:"builder.action_is_assigned_more_than_once", name: @name, target: target) if @branch.updates.key?(index)

      expr, projection = convert_ast(block, location, :update, Fmspec::Messages.t(:"builder.update_of_in_action_2", name: @name, target: target),
                                     name: target, kind: type.kind)
      @branch.updates[index] = expr
      @branch.ast_updates[index] = projection
      nil
    end

    # 出力。`returns(int(0..9)) { s.sold }`。型を省略すると、式から決める（整数は範囲なし）。
    def returns(type = nil, &block)
      location = caller_locations(1, 1)&.first
      raise BuildError, Fmspec::Messages.t(:"builder.output_of_action_a_block_is", name: @name) unless block

      raise BuildError, Fmspec::Messages.t(:"builder.action_returns_is_given_more_than", name: @name) if @branch.output

      type &&= Types.coerce(type, Fmspec::Messages.t(:"builder.output_of_action", name: @name))
      expr, projection = convert_ast(block, location, :returns, Fmspec::Messages.t(:"builder.output_of_action", name: @name), kind: type&.kind)
      output!(expr, type)
      @branch.ast_output = projection
      nil
    end

    # 業務上の受理条件。on_accept と on_reject で、受理と拒否それぞれの更新と出力を書く。
    # 拒否も有効な遷移であり、guard のように遷移を無効にはしない（仕様書 §5.2、§12.1）。
    def accept_if(*rest, **options, &block)
      location = caller_locations(1, 1)&.first
      raise BuildError, Fmspec::Messages.t(:"builder.accept_if_of_action_a_block", name: @name) unless block
      raise BuildError, Fmspec::Messages.t(:"builder.accept_if_of_action_accept_if", name: @name) unless rest.empty? && options.empty?

      top_level!("accept_if")
      raise BuildError, Fmspec::Messages.t(:"builder.action_only_one_accept_if_is", name: @name) if @condition

      @condition, @ast_condition = convert_ast(block, location, :accept_if, Fmspec::Messages.t(:"builder.accept_if_of_action", name: @name))
      nil
    end

    # choose は one_of に改めた（docs/plans/naming.md の2）。
    def choose(*, **)
      raise BuildError, Fmspec::Messages.t(:"builder.choose_is_renamed", name: @name)
    end

    # 引数のない unchanged はなくした（docs/plans/naming.md の3）。update を書かない状態変数は変わらないので、何も書かなくてよい。
    def unchanged(*)
      raise BuildError, Fmspec::Messages.t(:"builder.unchanged_is_removed", name: @name)
    end

    # 内部選択を宣言する。`allowed = one_of(bool)` と操作のブロックの文として書き、代入先の局所変数の名前を
    # 内部選択の名前にする。式ブロックの中では、その名前で参照する。ドメインに domain を渡すと、その Set か List の
    # 要素から選ぶ（`victim = one_of(domain { s.users })`）。
    #
    # TLA+ の CHOOSE（決定的な選択）と区別するため、choose から改めた（docs/plans/naming.md の2）。
    #
    # 名前は、呼ばれた順ではなく、呼び出しの位置の構文木の節点で決める（docs/plans/notation_revision.md の5）。
    def one_of(domain = nil, *rest, **options)
      location = caller_locations(1, 1)&.first
      head = Fmspec::Messages.t(:"builder.choice_of_action", name: @name, location: location && "#{location.path}:#{location.lineno}")
      if domain.is_a?(Symbol)
        raise BuildError, Fmspec::Messages.t(:"builder.write_one_of_type_instead_of_one_of", head: head, domain: domain, domain3: domain)
      end
      raise BuildError, Fmspec::Messages.t(:"builder.one_of_takes_a_type_or_domain", head: head) unless domain && rest.empty? && options.empty?

      top_level!("one_of")
      name, call = InvariantAST::Locator.choice_name(@model.ast_snapshot, location, ast_owner, head)
      if (@choice_calls ||= []).any? { |seen| seen.equal?(call) }
        raise BuildError, Fmspec::Messages.t(:"builder.the_same_one_of_ran_more_than", head: head, ast_owner: ast_owner)
      end
      @choice_calls << call
      one_of!(name, domain)
      Placeholder.new(Fmspec::Messages.t(:"builder.choice_of_action_2", name: @name, name3: name))
    end

    # 内部選択の動的ドメイン。one_of の2つ目の引数に渡す。ブロックは guard と同じく
    # 引数を取らず、操作のブロックの引数と、それより前の内部選択を代入した局所変数を参照する。
    #
    #   i = one_of(domain { s.unchecked })
    def domain(*rest, **options, &block)
      location = caller_locations(1, 1)&.first
      raise BuildError, Fmspec::Messages.t(:"builder.choice_domain_of_action_a_block", name: @name) unless block
      unless rest.empty? && options.empty?
        raise BuildError, Fmspec::Messages.t(:"builder.choice_domain_of_action_domain_takes", name: @name)
      end

      top_level!("domain")
      expr, projection = convert_ast(block, location, :domain, Fmspec::Messages.t(:"builder.choice_domain_of_action", name: @name), kind: nil)
      InvariantAST::ChoiceDomain.new(expr, projection)
    end

    def on_accept(&block)
      @accept = branch("on_accept", @accept, &block)
      nil
    end

    def on_reject(&block)
      @reject = branch("on_reject", @reject, &block)
      nil
    end

    # 遷移契約。この操作のすべての有効な遷移で成り立つべき事後条件。
    # ブロックは遷移後の状態（と、出力を宣言していれば出力）を受け取り、
    # 遷移前の状態と引数と内部選択は、guard と同じく操作のブロックの名前のまま参照する。
    #
    #   ensures(:sold_grows) { |t| t.sold >= s.sold }
    def ensures(name = nil, *rest, **options, &block)
      location = caller_locations(1, 1)&.first
      raise BuildError, Fmspec::Messages.t(:"builder.transition_contract_of_action_a_block", name: @name, name3: name) unless block
      unless name.is_a?(Symbol) && rest.empty? && options.empty?
        raise BuildError, Fmspec::Messages.t(:"builder.action_ensures_takes_a_single_transition", name: @name)
      end

      top_level!("ensures")
      @model.claim_contract(name)
      source = location && { "file" => location.path, "line" => location.lineno }
      @ensures << [name, source, nil, [block, location]]
      nil
    end

    # 指定した状態変数が、この操作で変わらないことを遷移契約にする。
    def preserves(*names)
      top_level!("preserves")
      location = caller_locations(1, 1)&.first
      source = location && { "file" => location.path, "line" => location.lineno }
      names.each do |name|
        index = @model.state_index(name)
        raise BuildError, Fmspec::Messages.t(:"builder.modifies_and_preserves", name: @name, target: name) if @modifies.key?(index)

        @preserved << index
        kind = @model.states[index][:type].kind
        contract = :"#{@name}_preserves_#{name}"
        @model.claim_contract(contract)
        unchanged = Expr.new({ "next" => index }, kind).eq(Expr.new({ "var" => index }, kind))
        @ensures << [contract, source, unchanged]
      end
      nil
    end

    # 操作が変えてよい状態変数（docs/plans/action_contracts.md の案1）。挙げた状態変数の次の値は、型のどの値にも
    # なりうる内部選択 `名前'` の値で、such_that がそれを絞る。挙げた状態変数には update と preserves を書けない。
    # 型は、量化でたどれる型（キー型）に限る。満たせるかの検査で、値をすべてたどるからである。
    #
    #   action :reserve do |s|
    #     modifies :count
    #     such_that { |t| t.count > s.count }
    #   end
    def modifies(*names)
      location = caller_locations(1, 1)&.first
      top_level!("modifies")
      contract_action!("modifies")
      raise BuildError, Fmspec::Messages.t(:"builder.modifies_takes_state_names", name: @name) if names.empty? || !names.all?(Symbol)

      names.each do |name|
        index = @model.state_index(name)
        type = @model.states[index][:type]
        raise BuildError, Fmspec::Messages.t(:"builder.modifies_is_given_twice", name: @name, target: name) if @modifies.key?(index)
        raise BuildError, Fmspec::Messages.t(:"builder.modifies_and_update", name: @name, target: name) if @always.updates.key?(index)
        raise BuildError, Fmspec::Messages.t(:"builder.modifies_and_preserves", name: @name, target: name) if @preserved.include?(index)
        unless type.keyable?
          raise BuildError, Fmspec::Messages.t(:"builder.modifies_requires_a_key_type", name: @name, target: name,
                                                                                         location: location && "#{location.path}:#{location.lineno}")
        end

        @modifies[index] = one_of!(:"#{name}'", type)
        @always.updates[index] = @modifies[index]
      end
      nil
    end

    # modifies で挙げた状態変数の次の値が満たす条件。ブロックは遷移後の状態だけを受け取り、ensures と同じく
    # 遷移前の状態と引数と内部選択を操作のブロックの名前で参照する。条件を満たさない値への遷移はない。
    # 条件は遷移契約 `操作_such_that` にもなる。中核は、すべての遷移でそれが成り立つことを確かめる。
    def such_that(*rest, **options, &block)
      location = caller_locations(1, 1)&.first
      raise BuildError, Fmspec::Messages.t(:"builder.such_that_requires_a_block", name: @name) unless block
      unless rest.empty? && options.empty? && block.arity == 1
        raise BuildError, Fmspec::Messages.t(:"builder.such_that_takes_the_next_state", name: @name)
      end

      top_level!("such_that")
      contract_action!("such_that")
      raise BuildError, Fmspec::Messages.t(:"builder.such_that_is_given_twice", name: @name) if @such_that

      @such_that = :"#{@name}_such_that"
      @model.claim_contract(@such_that)
      source = location && { "file" => location.path, "line" => location.lineno }
      @ensures << [@such_that, source, nil, [block, location, :such_that]]
      nil
    end

    private

    # modifies と such_that は、action の操作にだけ書ける（プロセスのステップと移行の advance では使えない）。
    def contract_action!(what)
      return if instance_of?(ActionBuilder)

      raise BuildError, Fmspec::Messages.t(:"builder.contract_methods_only_in_action", name: @name, what: what)
    end

    # such_that のある操作の guard。条件の遷移後の状態の参照を、更新式（なければ遷移前の状態変数）に置き換えて、
    # guard に加える。guard のブロックが偽の状態で条件を評価しないように、`all[implies(guard, 条件), guard]` とする。
    def such_that_guard(contracts, updates)
      guard = guard_node
      return guard unless @such_that

      after = updates.to_h { |target, expr| [target, expr.node] }
      condition = ActionBuilder.after(contracts.find { |c| c["name"] == @such_that.to_s }.fetch("expr"), after)
      user = @guards.empty? ? nil : guard
      @such_that_check = { "condition" => condition, "guard" => user, "choices" => @modifies.values.map { |e| e.node["choice"] } }
      user ? { "all" => [{ "implies" => [user, condition] }, user] } : condition
    end

    # 遷移契約の式の遷移後の状態の参照 `{"next": i}` を、`after[i]`（なければ `{"var": i}`）に置き換える。
    def self.after(node, after)
      case node
      when Array then node.map { |x| self.after(x, after) }
      when Hash
        return after.fetch(node["next"], { "var" => node["next"] }) if node.length == 1 && node.key?("next")

        node.transform_values { |x| self.after(x, after) }
      else node
      end
    end

    def declared_enums = @model.declared_enums

    def state_name(index) = @model.states[index][:name].to_s

    # 構文木から作る式の記録に添える、プロセスの情報。操作ではなし（StepBuilder が上書きする）。
    def ast_process = nil

    # 操作の式ブロックを直接書くブロックのメソッド名。
    def ast_owner = :action

    # 操作の式ブロックを変換し、[式, ブロックの射影, expr なら定義する名前] を返す。外側の名前の記録は @ast_scope に残す。
    def convert_ast(block, location, method, what, name: nil, kind: :bool, contract: nil)
      choices = @choices.each_with_index.to_h { |(choice, type), i| [choice, Expr.new({ "choice" => i }, type.kind)] }
      expr, projection, @ast_scope, values, defined = InvariantAST.convert_in_action(
        builder: @model, block: block, location: location, snapshot: @model.ast_snapshot, args: @args,
        choices: choices, method: method, what: what, name: name, kind: kind, contract: contract, process: ast_process,
        lets: @let_bodies, owner: ast_owner
      )
      # 同じ操作の式ブロックは同じ Ruby の局所変数を読み、2回以上代入される名前は読まないので、値は食い違わない。
      @ast_values.merge!(values) do |key, old, new|
        raise InternalError, Fmspec::Messages.t(:"builder.action_build_time_value_differs_between", name: @name, key: key) unless old == new

        old
      end
      [expr, projection, defined]
    end

    # 内部選択を宣言し、その値の式を返す。domain は、型か domain。
    def one_of!(name, domain)
      taken = (@params + @choices).any? { |n, _| n == name.to_sym }
      raise BuildError, Fmspec::Messages.t(:"builder.action_parameter_is_already_defined", name: @name, name3: name) if taken

      type = if domain.is_a?(InvariantAST::ChoiceDomain)
               @ast_choices << { "index" => @choices.length, "block" => domain.projection }
               domain_type(domain.expr, Fmspec::Messages.t(:"builder.choice", name: name)).tap { @domains[[:choice, @choices.length]] = domain.expr.node }
             else
               Types.coerce(domain, Fmspec::Messages.t(:"builder.choice_of_action_2", name: @name, name3: name))
             end
      @choices << [name.to_sym, type]
      Expr.new({ "choice" => @choices.length - 1 }, type.kind)
    end

    def output!(expr, type)
      unless Types.scalar?(type ? type.kind : expr.kind)
        raise BuildError, Fmspec::Messages.t(:"builder.action_the_output_type_must_be", name: @name, kind_name: Types.kind_name(type ? type.kind : expr.kind))
      end

      type ||= output_type(expr)
      @branch.output = [expr.expect(type.kind, Fmspec::Messages.t(:"builder.output_of_action", name: @name)), type]
    end

    # 受理と拒否の枝の値の記録。書かれていない枝は、IRでは更新先の状態変数をそのまま残す。
    def branch_value(accept, reject)
      arms = { "condition" => @ast_condition }
      arms["accept"] = accept if accept
      arms["reject"] = reject if reject
      { "branch" => arms }
    end

    def top_level!(what)
      return if @branch.equal?(@always)

      raise BuildError, Fmspec::Messages.t(:"builder.action_write_outside_on_accept_and", name: @name, what: what)
    end

    def branch(what, existing, &block)
      top_level!(what)
      raise BuildError, Fmspec::Messages.t(:"builder.action_requires_a_block_2", name: @name, what: what) unless block
      raise BuildError, Fmspec::Messages.t(:"builder.action_only_one_is_allowed", name: @name, what: what) if existing
      raise BuildError, Fmspec::Messages.t(:"builder.action_write_accept_if_before", name: @name, what: what) unless @condition

      @branch = Branch.empty
      block.call
      @branch
    ensure
      @branch = @always
    end

    def output_type(expr)
      case expr.kind
      when :int then Types::ANY_INT
      when :bool then Types::BOOL
      else expr.kind
      end
    end

    def bindings(list, kind)
      list.each_with_index.map do |(name, type), i|
        binding = { "name" => name.to_s, "type" => type.to_ir }
        binding["in"] = @domains[[kind, i]] if @domains.key?([kind, i])
        binding
      end
    end

    # domain のブロックを、状態と前の引数の名前のもとで変換し、ドメインの式から引数の型を決める。
    def ast_domain(index, param, spec, args)
      domain, projection, values = InvariantAST.convert_domain(
        builder: @model, block: spec.block, location: spec.location, snapshot: @model.ast_snapshot, args: args,
        what: Fmspec::Messages.t(:"builder.domain_of_parameter_of_action", name: @name, param: param)
      )
      record = { "kind" => "domain", "name" => @name.to_s, "index" => index, "block" => projection }
      record["values"] = InvariantAST.value_records(values) unless values.empty?
      @ast_domains << record
      domain_type(domain, Fmspec::Messages.t(:"builder.parameter", param: param)).tap { @domains[[:param, index]] = domain.node }
    end

    def domain_type(domain, what)
      case domain.kind
      when Types::SetOf, Types::ListOf then domain.kind.elem
      else
        raise BuildError, Fmspec::Messages.t(:"builder.of_action_the_domain_must_be", name: @name, what: what, kind_name: Types.kind_name(domain.kind))
      end
    end

    def guard_node
      case @guards.length
      when 0 then { "bool" => true }
      when 1 then @guards[0].node
      else { "all" => @guards.map(&:node) }
      end
    end

    # 受理と拒否の更新と出力を、受理条件による条件式にまとめる。
    def merge
      updates = @always.updates.dup
      output = @always.output
      return [updates, output] unless @condition

      accept = @accept || Branch.empty
      reject = @reject || Branch.empty
      (accept.updates.keys | reject.updates.keys).each do |target|
        name = @model.states[target][:name]
        raise BuildError, Fmspec::Messages.t(:"builder.action_is_assigned_more_than_once_2", name: @name, name3: name) if updates.key?(target)

        current = Expr.new({ "var" => target }, @model.states[target][:type].kind)
        updates[target] = Functions.ite(@condition, accept.updates[target] || current, reject.updates[target] || current)
      end
      if accept.output || reject.output
        raise BuildError, Fmspec::Messages.t(:"builder.action_write_returns_in_both_on", name: @name) unless accept.output && reject.output
        raise BuildError, Fmspec::Messages.t(:"builder.action_returns_is_given_more_than", name: @name) if output
        unless accept.output[1].kind == reject.output[1].kind
          raise BuildError, Fmspec::Messages.t(:"builder.action_the_output_types_of_on", name: @name)
        end

        type = [accept.output[1], reject.output[1]].find { |t| t != Types::ANY_INT } || Types::ANY_INT
        output = [Functions.ite(@condition, accept.output[0], reject.output[0]), type]
      end
      [updates, output]
    end

    def contracts(output)
      result = output && Expr.new({ "output" => {} }, output[1].kind)
      @ensures.map do |name, source, fixed, ast|
        expr = if ast
                 # 出力の型は、操作のブロックを最後まで実行してから決まるので、ここで変換する。
                 block, location, method = ast
                 converted, projection = convert_ast(block, location, method || :ensures, Fmspec::Messages.t(:"builder.transition_contract_2", name: name),
                                                     name: name, contract: { output: result&.kind })
                 @ast_contracts << [name, projection]
                 converted
               else
                 fixed
               end
        { "name" => name.to_s, "action" => @name.to_s, "expr" => expr.node, "source" => source }
      end
    end
  end
end
