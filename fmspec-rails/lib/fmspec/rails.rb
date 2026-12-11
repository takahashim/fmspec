# frozen_string_literal: true

require "fmspec"
require "active_record"
require "active_job"
require "active_support/testing/time_helpers"
require "action_controller"
require "action_dispatch"
require "action_dispatch/testing/integration"
require_relative "rails/job"

module Fmspec
  # Rails アプリケーションとの結合（仕様書 §12）。
  #
  #   binding = Fmspec::Rails.bind(Checkout, app: MyApp::Application, records: [Order, Fulfillment]) do
  #     setup { |c| c[:order] = Order.create!(owner_id: 0) }
  #     command(:checkout) { |c| c.post("/orders/#{c[:order].id}/checkout") }
  #     command(:run_job, inject: [:response]) do |c, response:|
  #       FakeGateway.current.next_response = response
  #       c.perform_next_job
  #     end
  #     observe(:status) { |c| c[:order].reload.status.to_sym }
  #     observe(:queued) { |c| c.enqueued_jobs.any? }
  #   end
  #
  # 各テストケースは新しい Context で実行する。Context は、DBの変更、Active Job のキュー、時刻を
  # ケースの中に閉じ込め、ケースの終わりに元へ戻す。戻せなかった場合は例外を上げるので、
  # 隔離に失敗したテスト実行が成功として扱われることはない。
  module Rails
    # 隔離に失敗した。ケースの終わりに、DBの行やトランザクションが残っている。
    class IsolationError < Fmspec::Error; end

    # テストケースの時刻の既定値。
    EPOCH = Time.utc(2026, 1, 1).freeze

    # 仕様と Rails アプリケーションを結合する。ブロックで使えるメソッドは Fmspec::Binding と同じで、
    # setup、teardown、command、observe のブロックは Context を受け取る。
    #
    #   app        Rack アプリケーション。Context#get や #post の送り先
    #   records    隔離を検査する Active Record のクラス。ケースの前後で行数が変わっていれば失敗にする。
    #              :all なら、アプリケーションのすべてのテーブルが対象で、:deletion では外部キーを無視して消す
    #   isolation  :transaction（既定。ケースをトランザクションで包み、終わりにロールバックする）、
    #              :deletion（ケースの前後に records の行をすべて削除する）、false（何もしない）
    #   time       ケースの開始時刻。false なら時刻を固定しない
    def self.bind(model, app: nil, records: [], isolation: :transaction, time: EPOCH, &block)
      unless records == :all || records.is_a?(Array)
        raise ArgumentError, Fmspec::Messages.t(:"rails.records_must_be_an_array_of", records: records.inspect)
      end
      unless Context::ISOLATIONS.include?(isolation)
        raise ArgumentError, Fmspec::Messages.t(:"rails.isolation_must_be_transaction_deletion_or", isolation: isolation.inspect)
      end

      Binding.new(model, app: app, records: records, isolation: isolation, time: time, &block)
    end

    # コールバックの本体を、次のステップまで遅らせる。`after_save_commit` のコールバックのように、1つの呼び出しの
    # 中で起きる処理を、仕様のステップに分けて実行したいときに使う。
    #
    #   room = room.becomes!(Rooms::Open)
    #   deferred = Fmspec::Rails.defer_callback(room, :grant_access_to_all_users)
    #   room.save!          # コールバックは呼ばれるが、本体は実行しない
    #   deferred.release    # 次のステップで、元の本体を実行する
    #
    # 引数（位置、キーワード、ブロック）のあるメソッドも遅らせられる。遅らせている間の呼び出しを、引数ごと記録し、
    # `release` が、同じ順序で、同じ引数で、元の本体を呼ぶ。
    #
    #   deferred = Fmspec::Rails.defer_callback(room, :push_later)
    #   room.messages.create!(...)   # room.push_later(message) は、記録だけする
    #   deferred.release             # room.push_later(message) を、元の本体で実行する
    #
    # `record` の特異メソッドで、遅らせている間の呼び出しを記録する。元の本体（private でもよい）は、`release` が
    # `record` に対して呼ぶ。`release` のあとの呼び出しは、そのまま元の本体を呼ぶ。遅らせている間に一度も呼ばれなければ、
    # `release` は何も実行しない。
    def self.defer_callback(record, name)
      original = record.method(name).unbind
      deferred = Deferred.new(record, original)
      record.define_singleton_method(name) do |*args, **kwargs, &block|
        deferred.call(args, kwargs, block)
      end
      deferred
    end

    # `defer_callback` が返す。`release` で、遅らせた呼び出しを実行する。
    class Deferred
      def initialize(record, original)
        @record = record
        @original = original
        @calls = []
        @released = false
      end

      def released? = @released

      # 遅らせている間に記録した呼び出しの数。
      def pending = @calls.length

      # 記録した呼び出しを、順に実行する。1回だけ実行する（2回目は何もしない）。1つ以上実行したら true。
      def release
        return false if @released

        @released = true
        calls = @calls.dup
        @calls.clear
        calls.each { |args, kwargs, block| @original.bind_call(@record, *args, **kwargs, &block) }
        !calls.empty?
      end

      # 特異メソッドが呼ぶ。遅らせている間は記録し、`release` のあとは、元の本体を呼ぶ。
      def call(args, kwargs, block)
        if @released
          @original.bind_call(@record, *args, **kwargs, &block)
        else
          @calls << [args, kwargs, block]
          nil
        end
      end
    end

    # process に setup を書かなかったときの、インスタンスの文脈。ステップに渡る。
    # `[]` と `[]=` で、インスタンスだけの値を持つ。`context` はテストケースの文脈（`c`）、`id` はインスタンスの番号。
    # そのほかのメソッドは、テストケースの文脈に渡す（`i.post(...)` など）。
    class Instance
      attr_reader :context, :id

      def initialize(context, id)
        @context = context
        @id = id
        @values = {}
      end

      def [](key) = @values.fetch(key)

      def []=(key, value)
        @values[key] = value
      end

      def method_missing(name, ...)
        @context.respond_to?(name) ? @context.public_send(name, ...) : super
      end

      def respond_to_missing?(name, include_private = false) = @context.respond_to?(name) || super
    end

    # Binding#job の crash: の値。
    JOB_CRASHES = %i[exception kill].freeze

    # 1つのテストケースの実行環境。command と observe のブロックに渡る。
    class Context
      include ActiveSupport::Testing::TimeHelpers

      ISOLATIONS = [:transaction, :deletion, false].freeze

      # jobs は、Binding#job に結合したジョブのクラス。perform_next_job では実行しない。
      def initialize(app:, records:, isolation:, time:, jobs: [])
        @app = app
        @records = records
        @isolation = isolation
        @time = time
        @jobs = jobs
        @values = {}
        @session = nil
        @started = false
        @runners = {}
        @claimed = {}
        @names = {}
        @lock = Mutex.new
      end

      # ケースの中で使う値の置き場。setup で作ったレコードや fake を入れる。
      def [](key) = @values.fetch(key)

      def []=(key, value)
        @values[key] = value
      end

      # ---- 実体の名前 ----

      # レコードに、仕様での名前（ユーザー 0、:alice など、仕様が使う値）を付ける。`labels` が、観測でレコードの ID を
      # 仕様の名前に写す。レコードを返す。インスタンスのスレッドからも呼べる。
      def name(label, record)
        @lock.synchronize { @names[[record.class.base_class.name, record.id]] = label }
        record
      end

      # `name` で付けた名前。付けていなければ nil。
      def label_of(record)
        @lock.synchronize { @names[[record.class.base_class.name, record.id]] }
      end

      # `klass` のレコードの ID の列を、`name` で付けた名前の集合にする。名前のないレコードは `:unnamed` にする
      # （仕様にないレコードが現れたことは、観測の食い違いとして見える）。
      def labels(klass, ids)
        base = klass.base_class.name
        @lock.synchronize { ids.map { |id| @names.fetch([base, id], :unnamed) }.to_set }
      end

      # ---- リクエスト ----

      %i[get post put patch delete].each do |verb|
        define_method(verb) do |path, **options|
          session.public_send(verb, path, **options)
          session.response
        end
      end

      # 直前のリクエストのレスポンス。
      def response = session.response

      # ---- Active Job ----

      # キューにあるジョブ。キューに入った順に並ぶ。
      def enqueued_jobs = adapter.enqueued_jobs

      # キューの先頭のジョブを1つ実行する。ジョブが再試行を予約すれば、そのジョブはキューに戻る。
      # ジョブがなければ nil を返す。ジョブが処理しなかった例外は、そのまま上がる。
      def perform_next_job
        payload = adapter.enqueued_jobs.first
        return nil unless payload
        if @jobs.any? { |job| job.name == payload["job_class"] }
          raise IsolationError, Fmspec::Messages.t(:"rails.is_bound_with_binding_job_so", payload: payload['job_class'])
        end

        adapter.enqueued_jobs.shift
        ActiveJob::Base.execute(Context.job_data(payload))
        true
      end

      # ActiveJob::Base.execute に渡す形にする。
      def self.job_data(payload) = payload.transform_keys(&:to_s).slice(*JOB_KEYS)

      # ---- Binding#job の実行器（Fmspec::Rails::JobRunner）が使う ----

      # インスタンスの実行器。なければ、ブロックで作る。
      def job_runner(name, id, &create)
        @lock.synchronize { @runners[[name, id]] ||= create&.call }
      end

      # キューからジョブを取り出す。job_id を渡せば、そのジョブ（再試行で積み直されたもの）を取り出す。
      # 渡さなければ、そのクラスのジョブのうち、まだ取り出していないもので、ブロックが真になる最初のもの。
      def claim_job(job_class, job_id, &accept)
        @lock.synchronize do
          jobs = adapter.enqueued_jobs
          index = jobs.index do |payload|
            if job_id
              payload["job_id"] == job_id
            else
              payload["job_class"] == job_class.name && !@claimed.key?(payload["job_id"]) && accept.call(payload)
            end
          end
          next nil unless index

          jobs.delete_at(index).tap { |payload| @claimed[payload["job_id"]] = true }
        end
      end

      # キューに、その job_id のジョブがあるか。
      def enqueued?(job_id) = @lock.synchronize { adapter.enqueued_jobs.any? { |payload| payload["job_id"] == job_id } }

      # 取り出したジョブを、同じ内容でキューに戻す。
      def redeliver(payload)
        @lock.synchronize { adapter.enqueued_jobs << payload }
      end

      # ---- ケースの開始と終了（Binding が呼ぶ） ----

      def start
        # :deletion は、ケースの前にあった行も削除する。行数の基準は、削除したあとに取る。
        delete_records if @isolation == :deletion
        @baseline = counts
        @previous_adapter = ActiveJob::Base.queue_adapter
        ActiveJob::Base.queue_adapter = ActiveJob::QueueAdapters::TestAdapter.new
        travel_to(@time) if @time
        case @isolation
        when :transaction
          @connection = ActiveRecord::Base.lease_connection
          @open_transactions = @connection.open_transactions
          @connection.begin_transaction(joinable: false)
        end
        @started = true
      end

      # 変更を元へ戻し、戻ったことを確かめる。
      def finish
        return unless @started

        @started = false
        problems = []
        case @isolation
        when :transaction
          extra = @connection.open_transactions - @open_transactions
          problems << Fmspec::Messages.t(:"rails.transaction_depth_does_not_match_levels", extra: extra - 1) unless extra == 1
          @connection.rollback_transaction while @connection.open_transactions > @open_transactions
        when :deletion then delete_records
        end
        travel_back if @time
        ActiveJob::Base.queue_adapter = @previous_adapter
        leaked = counts.reject { |name, count| @baseline[name] == count }
        leaked.each { |name, count| problems << Fmspec::Messages.t(:"rails.the_row_count_of_stayed_changed", name: name, baseline: @baseline[name], count: count) }
        raise IsolationError, Fmspec::Messages.t(:"rails.failed_to_isolate_the_test_case", problems: problems.join(Fmspec::Messages.t(:"common.list_separator"))) unless problems.empty?
      end

      private

      JOB_KEYS = %w[job_class job_id provider_job_id queue_name priority arguments executions exception_executions
                    locale timezone enqueued_at scheduled_at].freeze

      def session
        raise ArgumentError, Fmspec::Messages.t(:"rails.to_send_requests_give_app_to") unless @app

        @session ||= ActionDispatch::Integration::Session.new(@app)
      end

      def adapter
        adapter = ActiveJob::Base.queue_adapter
        return adapter if adapter.is_a?(ActiveJob::QueueAdapters::TestAdapter)

        raise IsolationError, Fmspec::Messages.t(:"rails.the_active_job_adapter_was_replaced")
      end

      def counts
        return @records.to_h { |record| [record.name, record.unscoped.count] } unless @records == :all

        connection = ActiveRecord::Base.connection
        tables.to_h { |table| [table, connection.select_value("select count(*) from #{connection.quote_table_name(table)}")] }
      end

      def delete_records
        return @records.reverse_each { |record| record.unscoped.delete_all } unless @records == :all

        connection = ActiveRecord::Base.connection
        connection.disable_referential_integrity do
          tables.each { |table| connection.execute("delete from #{connection.quote_table_name(table)}") }
        end
      end

      # records: :all の対象。Active Record 自身が使うテーブルは除く。
      def tables
        ActiveRecord::Base.connection.tables - [ActiveRecord::Base.schema_migrations_table_name,
                                                ActiveRecord::Base.internal_metadata_table_name]
      end
    end

    # Rails アプリケーションとの結合。setup と teardown を、Context の開始と終了で包む。
    class Binding < Fmspec::Binding
      def initialize(model, app:, records:, isolation:, time:, &block)
        @context_options = { app: app, records: records, isolation: isolation, time: time }
        @user_setup = nil
        super(model, &block)
      end

      # setup のブロックは Context を受け取る。省略できる。
      def setup(&block)
        raise BuildError, Fmspec::Messages.t(:"rails.setup_requires_a_block") unless block
        raise BuildError, Fmspec::Messages.t(:"rails.only_one_setup_is_allowed") if @user_setup

        @user_setup = block
      end

      # 仕様のプロセスを、Active Job のジョブに結合する（docs/rails_jobs_design.md §4）。
      # ジョブは Fmspec::Rails::Checkpoints を include し、perform の中の checkpoint でステップの境界を示す。
      #
      #   crash    :exception（既定。checkpoint から error: の例外を上げ、retry_on に処理させる）か
      #            :kill（ワーカーの停止。retry_on を通らず、仕様が :restart ならジョブを同じ内容でキューに戻す）
      #   error    crash: :exception で上げる例外のクラス。既定は Fmspec::Rails::InjectedFailure
      #   claim    ->(payload, id) { ... }。インスタンスが取り出すジョブを選ぶ。既定は、そのクラスの最初のジョブ
      #   enqueue  ->(context, id) { ... }。インスタンスの最初の setup で、ジョブを積む
      #
      # プロセスの setup、各ステップ、crash と、プログラムカウンタ `プロセス[i].pc` の observe を組み立てる。
      def job(name, job_class, crash: :exception, error: InjectedFailure, claim: nil, enqueue: nil, timeout: DEFAULT_TIMEOUT)
        name = name.to_sym
        declared = model.processes[name]
        raise BuildError, Fmspec::Messages.t(:"rails.the_spec_has_no_process", name: name) unless declared
        raise BuildError, Fmspec::Messages.t(:"rails.the_job_class_of_job_must", name: name, job_class: job_class.inspect) unless job_class.is_a?(Class) && job_class <= ActiveJob::Base
        raise BuildError, Fmspec::Messages.t(:"rails.crash_of_job_must_be_exception", name: name, crash: crash.inspect) unless JOB_CRASHES.include?(crash)
        raise BuildError, Fmspec::Messages.t(:"rails.error_of_job_must_be_an", name: name, error: error.inspect) unless error.is_a?(Class) && error <= Exception

        steps = declared[:steps]
        spec_crash = declared[:crash]
        runner = lambda do |c, id|
          c.job_runner(name, id) do
            enqueue&.call(c, id)
            JobRunner.new(context: c, name: name, id: id, job_class: job_class, steps: steps, spec_crash: spec_crash,
                          crash: crash, error: error, claim: claim)
          end
        end
        @context_options[:jobs] = [*@context_options[:jobs], job_class]
        process(name, timeout: timeout) do
          setup { |c, id| runner.call(c, id) }
          teardown(&:unwind)
          steps.each { |label| step(label) { |r| r.step(label) } }
          crash(&:crash) if spec_crash
        end
        declared[:count].times do |id|
          observe(:"#{name}[#{id}].pc") { |c| runner.call(c, id).pc }
        end
        nil
      end

      # 観測は、クエリキャッシュを使わずに行う。Rails のテストはクエリキャッシュを有効にするので、
      # 別のスレッドや接続の変更が、観測に反映されないことがある。
      def around_observe(_context, &) = ActiveRecord::Base.uncached(&)

      # process に setup がなければ、インスタンスだけの値を持てる文脈（Fmspec::Rails::Instance）を渡す。
      def default_process_setup = ->(context, id) { Instance.new(context, id) }

      def setup_block
        options = @context_options
        user_setup = @user_setup
        lambda do |initial = nil|
          context = Context.new(**options)
          context.start
          begin
            user_setup&.call(context, initial)
          rescue StandardError
            context.finish
            raise
          end
          context
        end
      end

      def teardown_block
        user_teardown = super
        lambda do |context|
          user_teardown&.call(context)
        ensure
          context.finish
        end
      end

      private

      # プロセスは、それぞれ別のスレッドと接続で動く。テストのスレッドの接続のトランザクションでは、
      # プロセスの接続での変更は戻らないので、:transaction では隔離できない（仕様書 §12.4）。
      def validate!
        super
        return if processes.empty? || @context_options[:isolation] != :transaction

        raise BuildError, Fmspec::Messages.t(:"rails.a_binding_that_uses_process_cannot")
      end

      # setup は Context の開始で代えられるので、省略を許す。
      def setup_required? = false
    end
  end
end
