# frozen_string_literal: true

module Fmspec
  # 並行するプロセス（仕様書 §12.4）。`Builder#process` が使う。
  #
  # プロセスのインスタンスごとに、プログラムカウンタとローカル変数を状態変数として加え、
  # 各ステップを1つの操作に展開する（仕様書 §12.6）。ステップは atomic で、ステップのインターリーブを列挙する。
  #
  # - プログラムカウンタ `プロセス[i].pc` は、ステップの名前と `:done` をラベルに持つ列挙型 `プロセス.pc` の値である。
  #   最初のステップから始まる。
  # - ローカル変数 `プロセス[i].名前` は、そのインスタンスのステップからだけ名前で参照、更新できる。
  # - ステップ `プロセス[i].名前` は、プログラムカウンタがそのステップのときだけ有効になる。
  #   実行すると、プログラムカウンタは次のステップ（最後のステップなら `:done`）に進む。`goto` で行き先を変えられる。
  module Process
    # ステップとローカル変数に使えない名前。
    RESERVED_STEPS = %i[done crash crashed crashes].freeze
    RESERVED_LOCALS = %i[pc done crash crashed crashes].freeze

    # 仕様の定義の `process` のブロックの中で使えるメソッド。インスタンスごとに、インスタンスの番号を渡して実行する。
    class Body
      include TypeFunctions

      attr_reader :locals, :steps, :crash, :durable

      def initialize(model, name)
        @model = model
        @name = name
        @locals = []
        @steps = []
        @crash = nil
        @durable = []
      end

      # ローカル変数。`state` と同じく、initial か initial_in のどちらか一方を書く。
      # `durable: true` のローカル変数は、`crash: :restart` のクラッシュで初期値に戻らない。
      def local(name, type, durable: false, **initial)
        Builder.identifier!(name, Fmspec::Messages.t(:"process.process_local_variable", name: @name))
        name = name.to_sym
        raise BuildError, Fmspec::Messages.t(:"process.process_the_local_variable_name_is", name: @name, name3: name) if RESERVED_LOCALS.include?(name)
        raise BuildError, Fmspec::Messages.t(:"process.process_durable_of_local_variable_must", name: @name, name3: name) unless [true, false].include?(durable)
        raise BuildError, Fmspec::Messages.t(:"process.process_local_variable_is_already_defined", name: @name, name3: name) if @locals.any? { |l| l[0] == name }
        if @model.defined?(name)
          raise BuildError, Fmspec::Messages.t(:"process.process_local_variable_has_the_same", name: @name, name3: name)
        end

        @locals << [name, type, initial, caller_locations(1, 1)]
        @durable << name if durable
        nil
      end

      # クラッシュの遷移の中身。`process` に `crash:` を書いたときだけ使える。ブロックは状態を受け取り、
      # `update`、`unchanged`、`choose`、`guard`、`ensures`、`preserves` で、クラッシュで環境に起きることを書く。
      def on_crash(&block)
        raise BuildError, Fmspec::Messages.t(:"process.on_crash_of_process_requires_a", name: @name) unless block
        raise BuildError, Fmspec::Messages.t(:"process.process_only_one_on_crash_is", name: @name) if @crash

        @crash = [block, caller_locations(1, 1)&.first]
        nil
      end

      # atomic なステップ。ブロックは状態を受け取り、`action` のブロックと同じメソッド（guard、update、choose、
      # returns、accept_if、ensures など）に加えて、`goto` と `goto` を使える。公開引数は持たない。
      def step(name, &block)
        raise BuildError, Fmspec::Messages.t(:"process.step_of_process_requires_a_block", name: @name, name3: name) unless block

        name = name.to_sym
        raise BuildError, Fmspec::Messages.t(:"process.process_the_step_name_is_reserved", name: @name, name3: name) if RESERVED_STEPS.include?(name)
        raise BuildError, Fmspec::Messages.t(:"process.process_step_is_already_defined", name: @name, name3: name) if @steps.any? { |s| s[0] == name }

        @steps << [name, block, caller_locations(1, 1)&.first]
        nil
      end

      def enum(name, *labels) = @model.enum(name, *labels)

      private

      def declared_enums = @model.declared_enums
    end

    # ステップのブロックから見た名前の解決。ローカル変数とプログラムカウンタを、インスタンスの状態変数にする。
    class Scope
      attr_reader :prefix, :process, :instance, :locals

      # `process` と `instance` は、プロセスの名前とインスタンスの番号（構文木から作る式の記録に使う）。
      def initialize(model, prefix, locals, process: nil, instance: nil)
        @model = model
        @prefix = prefix
        @locals = locals
        @process = process
        @instance = instance
      end

      def states = @model.states
      def declared_enums = @model.declared_enums
      def enum(name, *labels) = @model.enum(name, *labels)

      def state_index(name)
        raise BuildError, Fmspec::Messages.t(:"process.the_program_counter_cannot_be_changed") if name.to_sym == :pc

        @model.state_index(local?(name) ? :"#{@prefix}.#{name}" : name)
      end

      def claim_contract(name) = @model.claim_contract(qualify(name))

      # 構文木から作る式（guard など）の、状態の参照。ローカル変数はインスタンスの状態変数にする。
      # プログラムカウンタは goto で変えるので、式からは参照しない。
      def ast_reference(name, ref = "var")
        raise BuildError, Fmspec::Messages.t(:"process.the_program_counter_pc_cannot_be") if name.to_sym == :pc
        return @model.ast_reference(:"#{@prefix}.#{name}", ref) if local?(name)

        @model.ast_reference(name, ref)
      end

      def ast_process?(name) = @model.ast_process?(name)
      # 移行の名前か。プロセスのローカル変数の名前なら、ローカル変数を指す（`s.名前` の読み方と同じ）。
      def ast_migration?(name) = !local?(name) && @model.ast_migration?(name)
      def ast_migration(name) = @model.ast_migration(name)
      def ast_part?(_name) = false
      def ast_definition(name) = @model.ast_definition(name)
      def ast_constant(name) = @model.ast_constant(name)
      def ast_definitions = @model.ast_definitions
      def ast_process_count(name) = @model.ast_process_count(name)
      def ast_instance_reference(process, id, name) = @model.ast_instance_reference(process, id, name)
      def enums = @model.enums
      def ast_snapshot = @model.ast_snapshot

      # 遷移契約の名前に、インスタンスの接頭辞を付ける。
      def qualify(name)
        name = name.to_s
        name.start_with?("#{@prefix}.") ? name : "#{@prefix}.#{name}"
      end

      private

      def local?(name) = name.to_sym == :pc || @locals.include?(name.to_sym)
    end

    # ステップのブロックの中で使えるメソッド。`action` のメソッドに `goto` を加える。
    class StepBuilder < ActionBuilder
      def initialize(scope, name, source, pc, following)
        super(scope, name, {}, source)
        @pc = pc
        @following = following
        # [行き先, 条件（なければ nil）] の列。書いた順に並べる。
        @gotos = []
        # goto の {"target" => 行き先, "block" => ブロックの射影} の列。書いた順に並べる。
        @ast_gotos = []
      end

      # 次に実行するステップを変える。`goto :done` で、プロセスを終える。ブロックを渡すと、条件が真のときだけ変える
      # （`goto(:e2) { !empty }`。ブロックの書き方は guard と同じ）。複数書くと、書いた順に条件を調べ、最初に真になった
      # goto の行き先に進む。どれも偽なら次のステップに進む。ブロックのない goto は「それ以外」で、そのあとには goto を
      # 書けない。条件は遷移前の状態で評価する。
      def goto(step = nil, *rest, **options, &block)
        location = caller_locations(1, 1)&.first
        head = Fmspec::Messages.t(:"process.goto_of_action", name: @name, location: location && "#{location.path}:#{location.lineno}")
        unless (block.nil? || step.is_a?(Symbol)) && rest.empty? && options.empty?
          raise BuildError, Fmspec::Messages.t(:"process.goto_takes_the_name_of_the", head: head)
        end

        top_level!("goto")
        if @gotos.any? { |_, c| c.nil? }
          raise BuildError, Fmspec::Messages.t(:"process.action_no_goto_may_follow_an", name: @name)
        end

        target = label(step)
        unless block
          @gotos << [target, nil]
          return
        end

        expr, projection = convert_ast(block, location, :goto, Fmspec::Messages.t(:"process.condition_of_goto_of_action", name: @name), name: step)
        @gotos << [target, expr]
        @ast_gotos << { "target" => step.to_s, "block" => projection }
        nil
      end

      # 構文木から作る式の記録に添える、プロセスの名前、インスタンスの番号、ローカル変数の名前。
      def ast_process
        { "name" => @model.process.to_s, "instance" => @model.instance, "locals" => @model.locals.map(&:to_s) }
      end

      def ast_owner = :step

      def build(&block)
        action, contracts = super
        at = Expr.new({ "var" => @pc[:index] }, @pc[:type]).eq(@pc[:type][@pc[:label]])
        guard = action["guard"]
        action["guard"] = guard == { "bool" => true } ? at.node : { "all" => [at.node, guard] }
        action["updates"] << { "target" => @pc[:index], "expr" => next_step.node }
        [action, contracts.map { |c| c.merge("name" => @model.qualify(c["name"])) }]
      end

      private

      # goto の記録。IRのプログラムカウンタの更新の、条件の連なりに対応する。
      def step_records(record)
        record.("goto", "gotos" => @ast_gotos) unless @ast_gotos.empty?
      end

      # 次のプログラムカウンタの式。goto を書いた順に条件式で重ね、最後は次のステップにする。
      def next_step
        @gotos.reverse.reduce(@following) do |rest, (target, condition)|
          condition.nil? ? target : Functions.ite(condition, target, rest)
        end
      end

      def label(step)
        unless step.is_a?(Symbol) && @pc[:type].labels.include?(step)
          raise BuildError, Fmspec::Messages.t(:"process.action_the_destination_of_goto_must", name: @name, step: step.inspect)
        end

        @pc[:type][step]
      end
    end

    # クラッシュの遷移で使うメソッド。`on_crash` のブロックを、`action` のメソッドのうち update、unchanged、choose、guard、
    # ensures、preserves で書く。プログラムカウンタとローカル変数は、クラッシュの方式に従って展開が更新する。
    #
    # - `:abort` なら、プログラムカウンタを `:crashed` にする。
    # - `:restart` なら、プログラムカウンタを最初のステップに、`durable: true` でないローカル変数を初期値に戻し、
    #   クラッシュの回数を1増やす。初期値の候補が複数あるローカル変数は、同じ名前の内部選択で選ぶ。
    # - `retries:` なら、回数が上限未満のときは `:restart` と同じで、上限に達したあとはプログラムカウンタを `:crashed` にする。
    #
    # guard は、プログラムカウンタが `crash_at:` のどれかであること（`max_crashes:` なら、回数が上限未満であること）と、
    # on_crash の guard の連言である。
    class CrashBuilder < ActionBuilder
      # plan は、:mode、:pc（index と type）、:at（ラベルの配列）、:first、:locals（[名前, index, durable] の配列）、
      # :crashes（回数の状態変数の index）、:max_crashes、:discard（retries: のとき真）。
      def initialize(scope, name, source, plan)
        super(scope, name, {}, source)
        @plan = plan
      end

      %i[on_accept on_reject goto returns accept_if].each do |word|
        define_method(word) { |*| raise BuildError, Fmspec::Messages.t(:"process.action_cannot_be_used_in_on", name: @name, word: word) }
      end

      # 構文木から作る式の記録に添える、プロセスの名前、インスタンスの番号、ローカル変数の名前。
      def ast_process
        { "name" => @model.process.to_s, "instance" => @model.instance, "locals" => @model.locals.map(&:to_s) }
      end

      def ast_owner = :on_crash

      # 構文木から作る式の記録。guard の all のうち、展開が作る前の要素（クラッシュの位置、回数の上限、ローカル変数の
      # 初期値の選び直し）の数を "prefix" に添える（中核の guard_prefix）。
      def ast_records
        super.map { |record| record.merge("prefix" => @guard_prefix) }
      end

      def build(&block)
        block ||= proc { |_s| nil }
        unless block.arity.negative? || block.arity == 1
          raise BuildError, Fmspec::Messages.t(:"process.action_the_block_of_on_crash", name: @name)
        end

        plan = @plan
        # ローカル変数の初期値を選び直す内部選択の条件。on_crash の guard より前に置く。
        @reset_guards = []
        action, contracts = super() do |s|
          instance_exec(s, &block)
          reset(plan)
        end
        guards = [crash_point.node]
        guards << (counter < plan[:max_crashes]).node if plan[:mode] == :restart && !plan[:discard]
        guards.concat(@reset_guards.map(&:node))
        @guard_prefix = guards.length
        guards << action["guard"] unless action["guard"] == { "bool" => true }
        action["guard"] = guards.length == 1 ? guards[0] : { "all" => guards }
        [action, contracts.map { |c| c.merge("name" => @model.qualify(c["name"])) }]
      end

      private

      def pc = Expr.new({ "var" => @plan[:pc][:index] }, @plan[:pc][:type])
      def counter = Expr.new({ "var" => @plan[:crashes] }, :int)

      def crash_point
        points = @plan[:at].map { |label| pc.eq(@plan[:pc][:type][label]) }
        points.length == 1 ? points[0] : Expr.new({ "any" => points.map(&:node) }, :bool)
      end

      # プログラムカウンタ、ローカル変数、回数の更新を加える。on_crash がそれらを更新していれば拒否する。
      def reset(plan)
        updates = @always.updates
        plan[:locals].each do |name, index, _|
          raise BuildError, Fmspec::Messages.t(:"process.action_local_variable_cannot_be_updated", name: @name, name3: name) if updates.key?(index)
        end
        if plan[:mode] == :abort
          updates[plan[:pc][:index]] = plan[:pc][:type][:crashed]
          return
        end

        # retries: なら、再試行が残っているときだけやり直し、尽きていれば :crashed で終える。
        retry_left = plan[:discard] ? counter < plan[:max_crashes] : nil
        pick = ->(restart, &discard) { retry_left ? Functions.ite(retry_left, restart, discard.call) : restart }
        updates[plan[:pc][:index]] = pick.call(plan[:pc][:type][plan[:first]]) { plan[:pc][:type][:crashed] }
        plan[:locals].each do |name, index, durable|
          next if durable

          updates[index] = pick.call(initial_value(name, index)) { Expr.new({ "var" => index }, @model.states[index][:type].kind) }
        end
        updates[plan[:crashes]] = pick.call(counter + 1) { counter }
      end

      def initial_value(name, index)
        entry = @model.states[index]
        kind = entry[:type].kind
        return Expr.new(entry[:initial], kind) if entry.key?(:initial)

        candidates = entry[:initial_in].map { |node| Expr.new(node, kind) }
        return candidates[0] if candidates.length == 1

        value = choose!(name, entry[:type])
        @reset_guards << Expr.new({ "any" => candidates.map { |c| value.eq(c).node } }, :bool)
        value
      end
    end

    # プロセスの状態の参照。`instance` で、インスタンスの状態を参照する。
    class Ref
      # info は、Builder が記録したプロセスの情報（:count、:crash、:retries）。
      def initialize(model, name, info, ref)
        @model = model
        @name = name
        @count = info[:count]
        @ref = ref
        @crash = info[:crash] == :abort || info.key?(:retries) ? :abort : info[:crash]
        @counted = info[:crash] == :restart
      end

      # 番号 `id` のインスタンス。
      def instance(id)
        unless id.is_a?(Integer) && id.between?(0, @count - 1)
          raise BuildError, Fmspec::Messages.t(:"process.the_instance_index_of_process_must", name: @name, count: @count - 1, id: id.inspect)
        end

        Instance.new(@model, "#{@name}[#{id}]", crashed: @crash == :abort, counted: @counted)
      end

      def inspect = "#<Fmspec::Process::Ref #{@name}>"
    end

    # 1つのインスタンスの、プログラムカウンタとローカル変数。`done` は、最後のステップまで実行してプロセスを終えたこと。
    # `crashed` は `crash: :abort` か `retries:` でクラッシュして終えたこと、`crashes` は `crash: :restart` でクラッシュした回数。
    class Instance
      def initialize(model, prefix, crashed: false, counted: false)
        @model = model
        @prefix = prefix
        @crashed = crashed
        @counted = counted
      end

      def reference(name, ref)
        return @model.reference(:"#{@prefix}.pc", ref).eq(:done) if name == :done
        if name == :crashed
          raise BuildError, Fmspec::Messages.t(:"process.crashed_is_available_in_processes_with", prefix: @prefix) unless @crashed

          return @model.reference(:"#{@prefix}.pc", ref).eq(:crashed)
        end
        if name == :crashes && !@counted
          raise BuildError, Fmspec::Messages.t(:"process.crashes_is_available_in_processes_with", prefix: @prefix)
        end

        @model.reference(:"#{@prefix}.#{name}", ref)
      end
    end
  end
end
