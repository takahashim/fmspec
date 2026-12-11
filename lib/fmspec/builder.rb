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
                     "#{@what} は値を持ちません（#{name} を呼びました）。式ブロック（guard { ... } など）の中で参照します。" \
                     "値に名前を付けて使い回すなら、操作の中では `名前 = expr { 式 }`、仕様全体では `define` を使います"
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
      raise BuildError, "列挙型 #{name} は、別のラベルで宣言済みです" if known && known != type

      @enums[type.name] = type
    end

    # ---- 宣言 ----

    # 状態変数。`state :sold, int(0..4), initial: 0`。
    # 複合型の初期値は Ruby の値で書く（`initial: Set[]`、`initial: { x: 0, y: 0 }`、`initial: nil`）。
    # 初期値の候補を `initial_in:` に並べると（`initial_in: 0..2`、`initial_in: [Set[], Set[:apple]]`）、
    # 状態変数ごとの候補の組み合わせがすべて初期状態になる。bool、int、enum の型を書くと、その型の値すべてが候補になる。
    def state(name, type, initial: NONE, initial_in: NONE)
      Builder.identifier!(name, "状態変数")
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

      raise BuildError, "#{what}の名前 #{name.to_s.inspect} は、式ブロックで s.#{name} と書けません。英数字と _ の名前にします"
    end

    # 状態変数を加える。プロセスと移行の展開は、識別子でない名前でここを呼ぶ。
    def add_state(name, type, locations, initial: NONE, initial_in: NONE)
      claim(name, "状態変数")
      type = Types.coerce(type, "状態変数 #{name}")
      entry = { name: name.to_sym, type: type, source: source_of(locations) }
      if initial_in.equal?(NONE) == initial.equal?(NONE)
        raise BuildError, "状態変数 #{name} には initial と initial_in のどちらか一方を書きます"
      end

      if initial_in.equal?(NONE)
        entry[:initial] = initial_node(name, type, initial)
      else
        candidates = initial_candidates(name, type, initial_in)
        raise BuildError, "状態変数 #{name} の initial_in が空です" if candidates.empty?

        entry[:initial_in] = candidates.map { |v| initial_node(name, type, v) }
      end
      @states << entry
      nil
    end
    private :add_state

    # Ghost State（仕様書 §12.3）。履歴を記録する有限の補助状態で、モデルの上では普通の状態変数である。
    # 実装との照合では、実際の外部イベント（fake が記録した呼び出しなど）から観測する。
    def ghost(name, type, initial:)
      Builder.identifier!(name, "状態変数")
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
      raise BuildError, "ドメイン: #{where}: ブロックが必要です" unless block
      raise BuildError, "ドメイン: #{where}: domain は引数を取りません" unless rest.empty? && options.empty?

      InvariantAST::Domain.new(block, location)
    end

    # 初期条件。初期値の候補の組み合わせのうち、真になるものだけが初期状態になる。
    #
    #   initially { |s| s.ack == s.rdy }
    def initially(*rest, **options, &block)
      location = caller_locations(1, 1)&.first
      where = location && "#{location.path}:#{location.lineno}"
      raise BuildError, "初期条件: #{where}: ブロックが必要です" unless block
      raise BuildError, "初期条件: #{where}: initially は引数を取りません" unless rest.empty? && options.empty?
      raise BuildError, "initially は1つだけ書けます" if @initially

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
      Builder.identifier!(name, "定数")
      claim(name, "定数")
      raise BuildError, "constant は constant(名前, 値) か constant(名前, 型, 値) と書きます" unless [1, 2].include?(args.length)

      key = name.to_sym
      overridden = @overrides.key?(key)
      @overridden << key if overridden
      value = overridden ? @overrides[key] : args.last
      if args.length == 1
        declared = Expr.lift(args[0], enums: declared_enums)
        @constant_types[key] = Types.kind_type(declared.kind)
        @constants[key] = overridden ? Expr.lift(value, declared.kind, enums: declared_enums).expect(declared.kind, "定数 #{name} の上書きの値") : declared
      else
        type = Types.coerce(args[0], "定数 #{name}")
        @constant_types[key] = type
        type.check!(value, overridden ? "定数 #{name} の上書きの値" : "定数 #{name} の値")
        @constants[key] = Expr.lift(value, type.kind, enums: declared_enums)
      end
      value
    end

    # 操作。キーワードは公開引数で、値はそのドメイン（型、または整数の範囲）。
    # ブロックは、状態と各引数を受け取る。それらは値を持たず、ブロックの中の式ブロック（guard など）で名前として参照する。
    def action(name, **params, &block)
      raise BuildError, "操作 #{name} にはブロックが必要です" unless block

      claim(name, "操作", :action)
      builder = ActionBuilder.new(self, name.to_sym, params, source_of(caller_locations(1, 1)))
      action, contracts = builder.build(&block)
      @actions << action
      @contracts.concat(contracts)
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
      raise BuildError, "プロセス #{name} にはブロックが必要です" unless body

      declared = caller_locations(1, 1)

      claim(name, "プロセス")
      raise BuildError, "プロセス #{name} の count: は1以上の整数です: #{count.inspect}" unless count.is_a?(Integer) && count >= 1

      name = name.to_sym
      bodies = Array.new(count) { |id| Process::Body.new(self, name).tap { |b| b.instance_exec(id, &body) } }
      labels = bodies.first.steps.map(&:first)
      raise BuildError, "プロセス #{name} にステップがありません" if labels.empty?
      unless bodies.all? { |b| b.steps.map(&:first) == labels }
        raise BuildError, "プロセス #{name} のステップの名前と順序は、インスタンスごとに同じにします"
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
        raise BuildError, "プロセス #{name} の symmetric: には、2つ以上のインスタンスが必要です" if count < 2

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
      raise BuildError, "symmetric には2つ以上のブロックが必要です" if blocks.length < 2

      @symmetry << blocks
      nil
    end

    # 状態不変条件。ブロックは実行せず、Prism の構文木から、本体の式1つを IR に変換する（docs/plans/invariant_ast.md）。
    # 名前はシンボルリテラルで書き、ブロックは直接付ける。
    #
    #   invariant(:within_capacity) { |s| s.sold >= 0 && s.sold <= s.capacity }
    #
    # 定数は IR で名前参照（{"const": 名前}）にするので、`Model#with` で作り直したモデルでは、その宣言の値で評価される。
    def invariant(name, *rest, **options, &block)
      location = caller_locations(1, 1)&.first
      where = location && "#{location.path}:#{location.lineno}"
      raise BuildError, "不変条件 #{name}: #{where}: ブロックが必要です" unless block
      unless rest.empty? && options.empty?
        raise BuildError, "不変条件 #{name}: #{where}: invariant の引数は名前だけです。" \
                          "外側の値は constant で宣言して、const(:名前) で参照します"
      end

      claim(name, "不変条件", :invariant)
      expr, projection, values = InvariantAST.convert(builder: self, name: name, block: block, location: location,
                                                      snapshot: @ast_snapshot)
      # 宣言の記録は、モデルへの登録と同じステップで作り、登録した宣言を指す（docs/plans/ast_unification.md の
      # 「検証したモデル」）。記録の名前は、登録した宣言の名前から読む。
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
      raise BuildError, "到達できることの検査 #{name}: #{where}: ブロックが必要です" unless block
      unless name.is_a?(Symbol) && rest.empty? && options.empty?
        raise BuildError, "到達できることの検査 #{name}: #{where}: reachable の引数は、名前のシンボル1つです"
      end

      qualified = :"reachable.#{name}"
      claim(qualified, "不変条件", :invariant)
      expr, projection, values = InvariantAST.convert(builder: self, name: nil, block: block, location: location,
                                                      snapshot: @ast_snapshot, method: :reachable,
                                                      what: "到達できることの検査 #{name}")
      entry = { "name" => qualified.to_s, "expr" => { "not" => [expr] }, "source" => source_of([location]) }
      @reachables << entry
      @ast_records << [{ "kind" => "reachable", "name" => qualified.to_s }, projection, values]
      nil
    end

    # 構文木から作る式（invariant、guard など）の中で使う、名前を付けた式（docs/plans/ast_unification.md の
    # 「式の定義」）。ブロックは実行しない。式ブロックの中の `名前(引数, ...)` は、本体の引数の参照を呼び出しの引数に
    # 置き換えた式を表す。本体は閉じていて、参照できるのは、定義の引数、本体の中のブロックの引数、`const(:名前)` で
    # 書く定数と、定義の位置の構築時の値だけである。本体からは、それより前の定義を呼べる。
    #
    #   define(:ready) { |c| c[:rdy] == c[:ack] }
    #   action(:send) { |s| guard { ready(s.in) } }
    def define(name, *rest, **options, &block)
      location = caller_locations(1, 1)&.first
      where = location && "#{location.path}:#{location.lineno}"
      raise BuildError, "定義 #{name}: #{where}: ブロックが必要です" unless block
      unless name.is_a?(Symbol) && rest.empty?
        raise BuildError, "定義 #{name}: #{where}: define の引数は、定義の名前のシンボル1つです"
      end
      unless options.empty?
        raise BuildError, "定義 #{name}: #{where}: 引数と戻り値の型を書いた定義は、function で書きます" \
                          "（function(:#{name}, 引数: 型, ..., returns: 型)）"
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
      raise BuildError, "関数 #{name}: #{where}: ブロックが必要です" unless block
      unless name.is_a?(Symbol) && rest.empty?
        raise BuildError, "関数 #{name}: #{where}: function の引数は、関数の名前のシンボルと、引数と戻り値の型です"
      end

      returns = options.fetch(:returns) do
        raise BuildError, "関数 #{name}: #{where}: 戻り値の型を returns: に書きます"
      end
      types = options.except(:returns).to_h do |parameter, type|
        [parameter, Types.coerce(type, "関数 #{name} の引数 #{parameter}")]
      end
      function = InvariantAST.function(builder: self, name: name, types: types,
                                       returns: Types.coerce(returns, "関数 #{name} の戻り値"),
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
      raise BuildError, "終端条件: #{where}: ブロックが必要です" unless block
      raise BuildError, "終端条件: #{where}: terminal は引数を取りません" unless rest.empty? && options.empty?
      raise BuildError, "terminal は1つだけ書けます" if @terminal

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
      claim(name, "移行")
      declared = caller_locations(1, 1)
      name = name.to_sym
      phases = Array(phases).map(&:to_sym)
      raise BuildError, "移行 #{name} の phases: には2つ以上の段階を書きます" if phases.length < 2
      raise BuildError, "移行 #{name} の段階の名前が重複しています" unless phases.uniq.length == phases.length

      body = Migration::Body.new(name, phases)
      # ブロックは普通の Ruby で、中の advance と holds のブロックが式ブロックである。
      body.instance_eval(&block) if block
      add_state(:"#{name}.phase", enum(:"#{name}.phase", *phases), declared, initial: phases.first)
      @migrations[name] = phases
      phase = reference(:"#{name}.phase", "var")
      phases.each_cons(2) do |from, to|
        action = :"#{name}.#{to}"
        claim(action, "操作", :action)
        steps, location = body.advances[to] || [proc { |_s| nil }, caller_locations(1, 1)&.first]
        builder = Migration::StepBuilder.new(self, action, source_of([location]), phase, from, to)
        built, contracts = builder.build(&steps)
        @actions << built
        @contracts.concat(contracts)
        builder.ast_records.each { |record| @ast_records << [record, nil] }
      end
      body.invariants.each do |invariant, during, condition, location|
        qualified = :"#{name}.#{invariant}"
        claim(qualified, "不変条件", :invariant)
        node, projection, values = InvariantAST.convert(
          builder: self, name: nil, block: condition, location: location, snapshot: @ast_snapshot,
          method: :holds, what: "不変条件 #{qualified}"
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
      raise BuildError, "有界応答性 #{name} にはブロックが必要です" unless block
      raise BuildError, "有界応答性 #{name} の within: は0以上の整数です: #{within.inspect}" unless within.is_a?(Integer) && within >= 0
      unless %i[violation allowed].include?(on_terminal)
        raise BuildError, "有界応答性 #{name} の on_terminal: は :violation か :allowed です: #{on_terminal.inspect}"
      end

      claim(name, "不変条件", :invariant)
      claim(:"#{name}.elapsed", "状態変数")
      # ブロックは普通の Ruby で、中の trigger と response のブロックが式ブロックである。
      body = Response::Body.new(self, name)
      body.instance_eval(&block)
      raise BuildError, "有界応答性 #{name} には trigger が必要です" unless body.triggers[:defined]
      raise BuildError, "有界応答性 #{name} には response が必要です" unless body.responses[:defined]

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
      raise BuildError, "上限のない応答 #{name}: ブロックが必要です" unless block
      raise BuildError, "上限のない応答の名前はシンボルです: #{name.inspect}" unless name.is_a?(Symbol)

      body = Liveness::Body.new(self, name)
      body.instance_eval(&block)
      %i[trigger response].each do |what|
        raise BuildError, "上限のない応答 #{name} には #{what} が必要です" unless body.parts.key?(what)
      end

      %i[trigger response].each do |what|
        qualified = :"leads_to.#{name}.#{what}"
        claim(qualified, "不変条件", :invariant)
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

      raise BuildError, "未定義の状態変数または定数です: #{name}"
    end

    # 構文木から作る式の、状態の参照 `s.名前`。状態変数は宣言順の添字にする。定数は `const(:名前)` で参照する。
    # `ref` は、遷移前の状態なら "var"、遷移契約の遷移後の状態なら "next"。
    def ast_reference(name, ref = "var")
      index = @states.index { |s| s[:name] == name }
      return Expr.new({ ref => index }, @states[index][:type].kind) if index

      if @constants.key?(name)
        raise BuildError, "定数 #{name} は const(:#{name}) で参照します（s.名前 と t.名前 は状態変数だけを指します）"
      end

      raise BuildError, "遷移後の状態からは、プロセス #{name} の状態を参照できません" if @processes.key?(name) && ref == "next"
      raise BuildError, "プロセス #{name} の状態は、#{name}[番号].名前 の形で参照します" if @processes.key?(name)
      if @migrations.key?(name)
        raise BuildError, "移行 #{name} の段階は、#{name}.phase、#{name}.during(:段階, ...)、#{name}.reached(:段階) で参照します"
      end

      raise BuildError, "未定義の状態変数です: #{name}"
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
      raise BuildError, "未定義の定数です: #{name}" unless @constants.key?(name)

      @ast_constants[name] = @constants[name]
      Expr.new({ "const" => name.to_s }, @constant_types.fetch(name).kind)
    end

    # 状態変数か定数の名前か。
    def defined?(name) = @states.any? { |s| s[:name] == name.to_sym } || @constants.key?(name.to_sym)

    def state_index(name)
      @states.index { |s| s[:name] == name.to_sym } or raise BuildError, "未定義の状態変数です: #{name}"
    end

    def claim_contract(name)
      claim(name, "遷移契約", :contract)
    end

    # `definition` は、上書きを受け取ってモデルを作り直す手続き（`Model#with` が使う）。
    def build(definition: nil)
      unknown = @overrides.keys - @overridden
      raise BuildError, "宣言していない定数は上書きできません: #{unknown.join(', ')}" unless unknown.empty?

      ir = to_ir
      # 構文木とIRの対応は、到達できることの検査の不変条件を加えたIRと照らす。加えるのは不変条件の末尾だけなので、
      # ほかの宣言の対応は変わらない。
      reach_ir = @reachables.empty? ? nil : ir.merge("invariants" => ir["invariants"] + @reachables)
      Model.new(@name.to_sym, ir, ghosts: @states.select { |s| s[:ghost] }.map { |s| s[:name] },
                                  processes: @processes, definition: definition, overrides: @overrides,
                                  ast_checks: check_invariant_ast(reach_ir || ir), reach_ir: reach_ir, leads: @leads)
    end

    # invariant、terminal、initially と、操作の式ブロック（guard、update、returns、ensures）の宣言ごとに、構文木とIRの
    # 対応を中核の検証済みの検査で確かめる（docs/plans/ast_unification.md の段階2）。不変条件の名前（終端条件は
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
      # プロセスごとのインスタンスの数。インスタンスをたどる書き方の展開の数で、検査器はIRの状態変数と突き合わせる
      # （docs/plans/ast_unification.md の「インスタンスの数」）。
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
          raise BuildError, "状態変数 #{name} の初期値 #{value} が #{type} の範囲外です"
        end

        Expr.lift(value, type.kind).node
      else
        type.check!(initial, "状態変数 #{name} の初期値")
        Expr.lift(initial, type.kind, enums: declared_enums).node
      end
    end

    def initial_candidates(name, type, initial_in)
      case initial_in
      when Types::Int then initial_in.min.upto(initial_in.max).to_a
      when Types::Bool, :bool then [false, true]
      when Types::Enum then initial_in.labels
      when Types::Common
        raise BuildError, "状態変数 #{name} の initial_in に型を書けるのは bool、int、enum だけです"
      when Enumerable then initial_in.to_a
      else raise BuildError, "状態変数 #{name} の initial_in は、値の配列、範囲、または型です"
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
        claim(action, "操作", :action)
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
          raise BuildError, "プロセス #{name}: crash_at:、max_crashes:、retries: は crash: と一緒に書きます"
        end
        raise BuildError, "プロセス #{name}: on_crash は crash: と一緒に書きます" if bodies.any?(&:crash)

        return nil
      end
      raise BuildError, "プロセス #{name} の crash: は :abort か :restart です: #{mode.inspect}" unless %i[abort restart].include?(mode)
      if mode == :abort
        raise BuildError, "プロセス #{name}: max_crashes: と retries: は crash: :restart で書きます" unless max_crashes.nil? && retries.nil?
        if bodies.any? { |b| !b.durable.empty? }
          raise BuildError, "プロセス #{name}: durable: のローカル変数は crash: :restart で使います"
        end
      end
      raise BuildError, "プロセス #{name}: max_crashes: と retries: は一緒に書けません" unless max_crashes.nil? || retries.nil?
      if retries && !(retries.is_a?(Integer) && retries >= 1)
        raise BuildError, "プロセス #{name} の retries: は1以上の整数です（再試行しないなら crash: :abort）: #{retries.inspect}"
      end

      max_crashes = retries || max_crashes || 1 if mode == :restart
      if mode == :restart && !(max_crashes.is_a?(Integer) && max_crashes >= 1)
        raise BuildError, "プロセス #{name} の max_crashes: は1以上の整数です: #{max_crashes.inspect}"
      end

      at = at.nil? ? labels.drop(1) : Array(at)
      unknown = at.reject { |label| label.is_a?(Symbol) && labels.include?(label) }
      raise BuildError, "プロセス #{name} の crash_at: にないステップがあります: #{unknown.map(&:inspect).join(', ')}" unless unknown.empty?
      raise BuildError, "プロセス #{name}: クラッシュしうる位置がありません。crash_at: で指定します" if at.empty?

      { mode: mode, at: labels & at, max_crashes: max_crashes, discard: !retries.nil?, crashed: mode == :abort || !retries.nil? }
    end

    # プロセスのインスタンス `id` の、クラッシュの操作を加える。
    # on_crash がなければ、ソースの位置は process の宣言である。
    def process_crash(name, id, body, pc, labels, crash, declared)
      prefix = "#{name}[#{id}]"
      action = :"#{prefix}.crash"
      claim(action, "操作", :action)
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
      raise BuildError, "#{what}の名前は Symbol か String で書きます: #{name.inspect}" unless name.is_a?(Symbol) || name.is_a?(String)

      key = [space, name.to_sym]
      raise BuildError, "#{what} #{name} は、#{@names[key]}として定義済みです" if @names.key?(key)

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
        [param.to_sym, domain.is_a?(InvariantAST::Domain) ? domain : Types.coerce(domain, "操作 #{name} の引数 #{param}")]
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
    end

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
      record.("guard", "blocks" => @ast_guards) unless @ast_guards.empty?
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
        raise BuildError, "操作 #{@name} のブロックは |#{names}| を受け取ります"
      end

      args = []
      @params = @params.each_with_index.map do |(param, spec), i|
        type = spec.is_a?(InvariantAST::Domain) ? ast_domain(i, param, spec, args) : spec
        args << Expr.new({ "param" => i }, type.kind)
        [param, type]
      end
      @args = args
      instance_exec(Placeholder.new("操作 #{@name} の状態"),
                    *@params.map { |param, _| Placeholder.new("操作 #{@name} の引数 #{param}") }, &block)

      updates, output = merge
      action = {
        "name" => @name.to_s,
        "params" => bindings(@params, :param),
        "choices" => bindings(@choices, :choice),
        "guard" => guard_node,
        "updates" => updates.map { |target, expr| { "target" => target, "expr" => expr.node } },
        "source" => @source
      }
      action["output"] = { "type" => output[1].to_ir, "expr" => output[0].node } if output
      [action, contracts(output)]
    end

    # 列挙型。仕様の定義の `enum` と同じで、宣言済みの型を返す。
    def enum(name, *labels) = @model.enum(name, *labels)

    # 遷移の有効性。複数書くと、すべてが真のときに有効になる。ブロックは実行せず、本体の式1つを IR に変換する。
    # ブロックは引数を取らず、操作のブロックの引数（状態と公開引数）と、`名前 = choose(...)` で
    # 代入した内部選択を、そのままの名前で参照する。
    #
    #   action :purchase, quantity: 1..2 do |s, quantity|
    #     guard { s.sold + quantity <= s.capacity }
    #   end
    def guard(*rest, **options, &block)
      location = caller_locations(1, 1)&.first
      where = location && "#{location.path}:#{location.lineno}"
      raise BuildError, "操作 #{@name} の guard: #{where}: ブロックが必要です" unless block
      raise BuildError, "操作 #{@name} の guard: #{where}: guard は引数を取りません" unless rest.empty? && options.empty?

      top_level!("guard")
      expr, projection = convert_ast(block, location, :guard, "操作 #{@name} の guard")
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
      raise BuildError, "操作 #{@name} の expr: #{where}: ブロックが必要です" unless block
      raise BuildError, "操作 #{@name} の expr: #{where}: expr は引数を取りません" unless rest.empty? && options.empty?

      top_level!("expr")
      body, projection, name = convert_ast(block, location, :expr, "操作 #{@name} の expr", kind: nil)
      @let_bodies[name] = body
      @ast_lets << { "name" => name.to_s, "block" => projection }
      nil
    end

    # 以前の名前付きの式の書き方。`expr` で書くことを案内する。
    def let(*)
      location = caller_locations(1, 1)&.first
      raise BuildError, "操作 #{@name} の let: #{location && "#{location.path}:#{location.lineno}"}: " \
                        "名前付きの式は、名前 = expr { 式 } と書きます（let は expr に改めました）"
    end

    # 状態更新。`update(:sold) { s.sold + quantity }`。同時代入で、書かれていない変数は維持する。
    # 式は遷移前の状態で評価する。ブロックの書き方は guard と同じ。
    def update(target = nil, *rest, **options, &block)
      location = caller_locations(1, 1)&.first
      head = "操作 #{@name} の #{target} の更新: #{location && "#{location.path}:#{location.lineno}"}"
      raise BuildError, "#{head}: ブロックが必要です" unless block
      unless target.is_a?(Symbol) && rest.empty? && options.empty?
        raise BuildError, "#{head}: update の引数は、更新する状態変数の名前1つです"
      end

      index = @model.state_index(target)
      type = @model.states[index][:type]
      raise BuildError, "操作 #{@name}: #{target} への代入が重複しています" if @branch.updates.key?(index)

      expr, projection = convert_ast(block, location, :update, "操作 #{@name} の #{target} の更新",
                                     name: target, kind: type.kind)
      @branch.updates[index] = expr
      @branch.ast_updates[index] = projection
      nil
    end

    # 出力。`returns(int(0..9)) { s.sold }`。型を省略すると、式から決める（整数は範囲なし）。
    def returns(type = nil, &block)
      location = caller_locations(1, 1)&.first
      raise BuildError, "操作 #{@name} の出力: ブロックが必要です" unless block

      raise BuildError, "操作 #{@name}: returns が重複しています" if @branch.output

      type &&= Types.coerce(type, "操作 #{@name} の出力")
      expr, projection = convert_ast(block, location, :returns, "操作 #{@name} の出力", kind: type&.kind)
      output!(expr, type)
      @branch.ast_output = projection
      nil
    end

    # 業務上の受理条件。on_accept と on_reject で、受理と拒否それぞれの更新と出力を書く。
    # 拒否も有効な遷移であり、guard のように遷移を無効にはしない（仕様書 §5.2、§12.1）。
    def accept_if(*rest, **options, &block)
      location = caller_locations(1, 1)&.first
      raise BuildError, "操作 #{@name} の accept_if: ブロックが必要です" unless block
      raise BuildError, "操作 #{@name} の accept_if: accept_if は引数を取りません" unless rest.empty? && options.empty?

      top_level!("accept_if")
      raise BuildError, "操作 #{@name}: accept_if は1つだけ書けます" if @condition

      @condition, @ast_condition = convert_ast(block, location, :accept_if, "操作 #{@name} の accept_if")
      nil
    end

    # 状態を変えないことを明示する。
    def unchanged
      nil
    end

    # 内部選択を宣言する。`allowed = choose(bool)` と操作のブロックの文として書き、代入先の局所変数の名前を
    # 内部選択の名前にする。式ブロックの中では、その名前で参照する。ドメインに domain を渡すと、その Set か List の
    # 要素から選ぶ（`victim = choose(domain { s.users })`）。
    #
    # 名前は、呼ばれた順ではなく、呼び出しの位置の構文木の節点で決める（docs/plans/notation_revision.md の5）。
    def choose(domain = nil, *rest, **options)
      location = caller_locations(1, 1)&.first
      head = "操作 #{@name} の内部選択: #{location && "#{location.path}:#{location.lineno}"}"
      if domain.is_a?(Symbol)
        raise BuildError, "#{head}: choose(:#{domain}, 型) は、#{domain} = choose(型) と書きます。" \
                          "代入先の局所変数の名前が、内部選択の名前になります"
      end
      raise BuildError, "#{head}: choose の引数は、型か domain { ... } の1つです" unless domain && rest.empty? && options.empty?

      top_level!("choose")
      name, call = InvariantAST::Locator.choice_name(@model.ast_snapshot, location, ast_owner, head)
      if (@choice_calls ||= []).any? { |seen| seen.equal?(call) }
        raise BuildError, "#{head}: 同じ choose が2回以上実行されました。choose は、#{ast_owner} のブロックの直下に、" \
                          "1回だけ実行される文として書きます"
      end
      @choice_calls << call
      choose!(name, domain)
      Placeholder.new("操作 #{@name} の内部選択 #{name}")
    end

    # 内部選択の動的ドメイン。choose の2つ目の引数に渡す。ブロックは guard と同じく
    # 引数を取らず、操作のブロックの引数と、それより前の内部選択を代入した局所変数を参照する。
    #
    #   i = choose(domain { s.unchecked })
    def domain(*rest, **options, &block)
      location = caller_locations(1, 1)&.first
      raise BuildError, "操作 #{@name} の内部選択のドメイン: ブロックが必要です" unless block
      unless rest.empty? && options.empty?
        raise BuildError, "操作 #{@name} の内部選択のドメイン: domain は引数を取りません"
      end

      top_level!("domain")
      expr, projection = convert_ast(block, location, :domain, "操作 #{@name} の内部選択のドメイン", kind: nil)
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
      raise BuildError, "操作 #{@name} の遷移契約 #{name}: ブロックが必要です" unless block
      unless name.is_a?(Symbol) && rest.empty? && options.empty?
        raise BuildError, "操作 #{@name}: ensures の引数は、遷移契約の名前のシンボル1つです"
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
        kind = @model.states[index][:type].kind
        contract = :"#{@name}_preserves_#{name}"
        @model.claim_contract(contract)
        unchanged = Expr.new({ "next" => index }, kind).eq(Expr.new({ "var" => index }, kind))
        @ensures << [contract, source, unchanged]
      end
      nil
    end

    private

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
        raise InternalError, "操作 #{@name}: 構築時の値 #{key} が式ブロックによって違います" unless old == new

        old
      end
      [expr, projection, defined]
    end

    # 内部選択を宣言し、その値の式を返す。domain は、型か domain。
    def choose!(name, domain)
      taken = (@params + @choices).any? { |n, _| n == name.to_sym }
      raise BuildError, "操作 #{@name}: 引数 #{name} は定義済みです" if taken

      type = if domain.is_a?(InvariantAST::ChoiceDomain)
               @ast_choices << { "index" => @choices.length, "block" => domain.projection }
               domain_type(domain.expr, "内部選択 #{name}").tap { @domains[[:choice, @choices.length]] = domain.expr.node }
             else
               Types.coerce(domain, "操作 #{@name} の内部選択 #{name}")
             end
      @choices << [name.to_sym, type]
      Expr.new({ "choice" => @choices.length - 1 }, type.kind)
    end

    def output!(expr, type)
      unless Types.scalar?(type ? type.kind : expr.kind)
        raise BuildError, "操作 #{@name}: 出力の型は bool、int、enum に限ります（#{Types.kind_name(type ? type.kind : expr.kind)}）"
      end

      type ||= output_type(expr)
      @branch.output = [expr.expect(type.kind, "操作 #{@name} の出力"), type]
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

      raise BuildError, "操作 #{@name}: #{what} は on_accept と on_reject の外に書きます"
    end

    def branch(what, existing, &block)
      top_level!(what)
      raise BuildError, "操作 #{@name}: #{what} にはブロックが必要です" unless block
      raise BuildError, "操作 #{@name}: #{what} は1つだけ書けます" if existing
      raise BuildError, "操作 #{@name}: #{what} の前に accept_if を書きます" unless @condition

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
        what: "操作 #{@name} の引数 #{param} のドメイン"
      )
      record = { "kind" => "domain", "name" => @name.to_s, "index" => index, "block" => projection }
      record["values"] = InvariantAST.value_records(values) unless values.empty?
      @ast_domains << record
      domain_type(domain, "引数 #{param}").tap { @domains[[:param, index]] = domain.node }
    end

    def domain_type(domain, what)
      case domain.kind
      when Types::SetOf, Types::ListOf then domain.kind.elem
      else
        raise BuildError, "操作 #{@name} の#{what}: ドメインは set_of か list_of の式です（#{Types.kind_name(domain.kind)} の式です）"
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
        raise BuildError, "操作 #{@name}: #{name} への代入が重複しています" if updates.key?(target)

        current = Expr.new({ "var" => target }, @model.states[target][:type].kind)
        updates[target] = Functions.ite(@condition, accept.updates[target] || current, reject.updates[target] || current)
      end
      if accept.output || reject.output
        raise BuildError, "操作 #{@name}: returns は on_accept と on_reject の両方に書きます" unless accept.output && reject.output
        raise BuildError, "操作 #{@name}: returns が重複しています" if output
        unless accept.output[1].kind == reject.output[1].kind
          raise BuildError, "操作 #{@name}: on_accept と on_reject の出力の型が合いません"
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
                 converted, projection = convert_ast(*ast, :ensures, "遷移契約 #{name}", name: name,
                                                                                           contract: { output: result&.kind })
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
