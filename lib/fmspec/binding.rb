# frozen_string_literal: true

module Fmspec
  # 仕様と実装の結合（仕様書 §11.1）。操作ごとのハンドラと、観測対象ごとのアクセサを持つ。
  #
  #   binding = Tickets.bind do
  #     setup { BoxOffice.new(capacity: 3) }
  #     command(:purchase) { |office, quantity:| office.sell(quantity) }
  #     command(:cancel, method: :refund)
  #     observe(:sold) { |office| office.sold }
  #   end
  #
  # command と observe のブロックは実装を操作する普通の Ruby で、仕様の式ブロックとは別のものである。
  class Binding
    # `worker` は、プロセスのステップなら [プロセス名, インスタンスの番号]。`crash` は、プロセスのクラッシュのハンドラか。
    Handler = Struct.new(:name, :callable, :source, :inject, :worker, :crash)

    # プロセスの実装。setup と teardown は、インスタンスのスレッドで実行する。
    ProcessSpec = Struct.new(:name, :setup, :teardown, :timeout)

    # 既定の、ステップの実行を待つ秒数。
    DEFAULT_TIMEOUT = 5

    attr_reader :model, :commands, :observers, :processes

    def initialize(model, &block)
      raise BuildError, Fmspec::Messages.t(:"binding.bind_requires_a_block") unless block

      @model = model
      @setup = nil
      @teardown = nil
      @commands = {}
      @observers = {}
      @processes = {}
      instance_eval(&block)
      validate!
      freeze
    end

    # 各テストケースで、新しい実装のコンテキストを返す。
    def setup(&block)
      raise BuildError, Fmspec::Messages.t(:"binding.setup_requires_a_block") unless block
      raise BuildError, Fmspec::Messages.t(:"binding.only_one_setup_is_allowed") if @setup

      @setup = block
    end

    # 各テストケースの終わりに、失敗したときも呼ばれる。
    def teardown(&block)
      raise BuildError, Fmspec::Messages.t(:"binding.teardown_requires_a_block") unless block
      raise BuildError, Fmspec::Messages.t(:"binding.only_one_teardown_is_allowed") if @teardown

      @teardown = block
    end

    # 操作のハンドラ。ブロックは実装のコンテキストと、操作の引数（キーワード）を受け取る。
    # 操作が出力を宣言していれば、ブロックの戻り値を仕様の出力と比べる。
    # `command :cancel, method: :refund` は、コンテキストの refund を引数付きで呼ぶ。
    #
    # `inject:` は障害注入である（仕様書 §12.3）。名前を挙げた内部選択は、実装が決めるのではなく、
    # テストが値を選んでブロックにキーワードで渡す。ブロックは、その値のとおりに振る舞うよう
    # fake や注入点に指示してから、実装を呼ぶ。
    def command(name, method: nil, inject: [], &block)
      register(@commands, name, "command", method, block) do |m|
        ->(context, **args) { args.empty? ? context.public_send(m) : context.public_send(m, **args) }
      end
      @commands[name.to_sym].inject = Array(inject).map(&:to_sym).freeze
    end

    # 状態変数の観測。ブロックは実装のコンテキストを受け取り、仕様上の値を返す。
    def observe(name, method: nil, &block)
      register(@observers, name, "observe", method, block) { |m| ->(context) { context.public_send(m) } }
    end

    # 観測していない状態変数の名前（Symbol の配列）。観測のない状態変数は照合されないので、実装がそこで仕様から外れても、
    # テストは気付けない。プロセスのプログラムカウンタとローカル変数は、利用者が観測するものではないので除く。
    # `ghosts: true` なら、仕様だけが持つ変数（`ghost`）も含める（既定は除く）。
    def unobserved_states(ghosts: false)
      ir = @model.to_ir
      names = BindingScaffold.observable_states(ir, @model).map { |s| s["name"].to_sym }
      names -= @model.ghosts.map(&:to_sym) unless ghosts
      names - @observers.keys
    end

    # 観測していない状態変数があれば、`BuildError` にする。観測しなくてよいものは `except:` に挙げる。
    # 仕様の状態変数を足したのに観測を足し忘れたことを、テストで気付けるようにする。
    def assert_observed!(except: [])
      missing = unobserved_states - Array(except).map(&:to_sym)
      return self if missing.empty?

      raise BuildError, Fmspec::Messages.t(:"binding.state_variables_are_not_observed", missing: missing.join(", "))
    end

    # 並行するプロセスの実装（仕様書 §12.4）。ブロックの中で使うメソッド（setup、teardown、step）は Binding::Process にある。
    # インスタンスごとに専用のスレッドを立て、ステップをテストが選んだ順に1つずつ実行する（Fmspec::Scheduler）。
    # ステップが `timeout:` 秒以内に終わらなければ、そのケースは :inconclusive（理由は :step_timeout）になる。
    #
    #   process :incr do
    #     setup { |counter, id| counter.client(id) }
    #     step(:load) { |client| client.load }
    #     step(:store) { |client| client.store }
    #   end
    def process(name, timeout: DEFAULT_TIMEOUT, &block)
      raise BuildError, Fmspec::Messages.t(:"binding.process_requires_a_block", name: name) unless block

      name = name.to_sym
      declared = @model.processes[name]
      raise BuildError, Fmspec::Messages.t(:"binding.the_spec_has_no_process", name: name) unless declared
      raise BuildError, Fmspec::Messages.t(:"binding.process_is_registered_more_than_once", name: name) if @processes.key?(name)
      raise BuildError, Fmspec::Messages.t(:"binding.timeout_of_process_must_be_a", name: name, timeout: timeout.inspect) unless timeout.is_a?(Numeric) && timeout.positive?

      body = Process.new(name, declared[:steps], declared[:crash])
      body.instance_eval(&block)
      @processes[name] = ProcessSpec.new(name, body.setup_block || default_process_setup, body.teardown_block, timeout).freeze
      handlers = body.steps.to_a
      handlers << [:crash, body.crash_handler] if body.crash_handler
      handlers.each do |step, (callable, source, inject)|
        declared[:count].times do |id|
          action = :"#{name}[#{id}].#{step}"
          raise BuildError, Fmspec::Messages.t(:"binding.command_is_registered_more_than_once", action: action) if @commands.key?(action)

          @commands[action] = Handler.new(action, callable, source, inject, [name, id].freeze, step == :crash)
        end
      end
    end

    # `process` のブロックの中で使えるメソッド。
    class Process
      attr_reader :steps, :setup_block, :teardown_block, :crash_handler

      def initialize(name, declared, crash)
        @name = name
        @declared = declared
        @crash = crash
        @steps = {}
        @setup_block = nil
        @teardown_block = nil
        @crash_handler = nil
      end

      # インスタンスのスレッドで最初に呼ばれる。ブロックはテストケースのコンテキストとインスタンスの番号を受け取り、
      # ステップに渡すインスタンスのコンテキスト（DBの接続など）を返す。省略すると、テストケースのコンテキストを渡す。
      def setup(&block)
        raise BuildError, Fmspec::Messages.t(:"binding.setup_of_process_requires_a_block", name: @name) unless block
        raise BuildError, Fmspec::Messages.t(:"binding.only_one_setup_is_allowed_in", name: @name) if @setup_block

        @setup_block = block
      end

      # インスタンスのスレッドで最後に呼ばれる。失敗したときも呼ばれる。
      def teardown(&block)
        raise BuildError, Fmspec::Messages.t(:"binding.teardown_of_process_requires_a_block", name: @name) unless block
        raise BuildError, Fmspec::Messages.t(:"binding.only_one_teardown_is_allowed_in", name: @name) if @teardown_block

        @teardown_block = block
      end

      # ステップのハンドラ。ブロックはインスタンスのコンテキストと、注入する選択（キーワード）を受け取る。
      def step(name, method: nil, inject: [], &block)
        name = name.to_sym
        raise BuildError, Fmspec::Messages.t(:"binding.process_has_no_step", name: @name, name3: name) unless @declared.include?(name)
        raise BuildError, Fmspec::Messages.t(:"binding.step_of_process_is_registered_more", name: @name, name3: name) if @steps.key?(name)

        @steps[name] = handler("step #{name}", method, inject, block)
      end

      # クラッシュのハンドラ（仕様の process の crash:）。インスタンスのスレッドで実行し、そのあとスレッドを終える。
      # ブロックは、接続を閉じる、メモリ上の状態を捨てるなど、実装でインスタンスを落とす。teardown は呼ばない。
      # crash: :restart なら、そのあと新しいスレッドで setup をもう一度呼ぶ。
      def crash(method: nil, inject: [], &block)
        raise BuildError, Fmspec::Messages.t(:"binding.process_in_the_spec_has_no", name: @name) unless @crash
        raise BuildError, Fmspec::Messages.t(:"binding.crash_of_process_is_registered_more", name: @name) if @crash_handler

        @crash_handler = handler("crash", method, inject, block)
      end

      private

      def handler(what, method, inject, block)
        raise BuildError, Fmspec::Messages.t(:"binding.takes_exactly_one_of_a_block", what: what) unless method.nil? ^ block.nil?

        location = caller_locations(2, 1)&.first
        source = block ? block.source_location&.join(":") : location && "#{location.path}:#{location.lineno}"
        callable = block || ->(local, **args) { args.empty? ? local.public_send(method) : local.public_send(method, **args) }
        [callable, source, Array(inject).map(&:to_sym).freeze]
      end
    end

    # 観測（observe のブロックの呼び出し）を包む。ブロックは、すべての観測を評価する。サブクラスが、
    # 観測の前後の処理（キャッシュを避けるなど）を足す。
    def around_observe(_context) = yield

    # インスタンスの文脈の既定（process に setup を書かなかったとき）。nil なら、テストケースの文脈をそのまま渡す。
    # サブクラスが、`->(context, id) { ... }` を返して変える。
    def default_process_setup = nil

    # テストケースの初期状態（状態変数の名前の Symbol から値への Hash）を、第1引数に受け取って呼ぶ。
    # `setup` のブロックは、使わなければ引数を書かなくてよい。
    def setup_block = @setup
    def teardown_block = @teardown

    private

    def register(table, name, what, method, block)
      name = name.to_sym
      raise BuildError, Fmspec::Messages.t(:"binding.is_registered_more_than_once", what: what, name: name) if table.key?(name)
      raise BuildError, Fmspec::Messages.t(:"binding.takes_exactly_one_of_a_block_2", what: what, name: name) unless method.nil? ^ block.nil?

      location = caller_locations(2, 1)&.first
      source = block ? block.source_location&.join(":") : location && "#{location.path}:#{location.lineno}"
      table[name] = Handler.new(name, block || yield(method.to_sym), source, [].freeze, nil)
    end

    # 登録を、実行の前に仕様と照合する。
    def validate!
      raise BuildError, Fmspec::Messages.t(:"binding.bind_requires_a_setup") if setup_required? && !@setup

      ir = @model.to_ir
      actions = ir["actions"].to_h { |a| [a["name"].to_sym, a] }
      states = ir["states"].map { |s| s["name"].to_sym }
      missing = actions.keys - @commands.keys
      raise BuildError, Fmspec::Messages.t(:"binding.actions_without_a_command", missing: missing.join(', ')) unless missing.empty?

      extra = @commands.keys - actions.keys
      raise BuildError, Fmspec::Messages.t(:"binding.commands_for_actions_that_are_not", extra: extra.join(', ')) unless extra.empty?

      unknown = @observers.keys - states
      raise BuildError, Fmspec::Messages.t(:"binding.observe_for_state_variables_that_are", unknown: unknown.join(', ')) unless unknown.empty?

      @commands.each_value { |handler| check_keywords(handler, actions[handler.name]) }
    end

    def setup_required? = true

    # command のブロックのキーワード引数が、操作の公開引数と合うことを確かめる。
    def check_keywords(handler, action)
      choices = action["choices"].map { |c| c["name"].to_sym }
      unknown = handler.inject - choices
      unless unknown.empty?
        raise BuildError, Fmspec::Messages.t(:"binding.inject_of_command_names_choices_that", handler: handler.name, unknown: unknown.join(', '))
      end
      return unless handler.callable.is_a?(Proc) && !handler.callable.lambda?

      params = action["params"].map { |p| p["name"].to_sym } + handler.inject
      kinds = handler.callable.parameters
      return if kinds.any? { |kind, _| kind == :keyrest }

      keywords = kinds.select { |kind, _| %i[key keyreq].include?(kind) }.map(&:last)
      unexpected = kinds.select { |kind, _| kind == :keyreq }.map(&:last) - params
      unhandled = params - keywords
      return if unexpected.empty? && unhandled.empty?

      raise BuildError, Fmspec::Messages.t(:"binding.the_keyword_arguments_of_the_block", handler: handler.name, keywords: keywords.join(', '), params: params.join(', '))
    end
  end
end
