# チュートリアル：Rails アプリケーションを仕様と照合する

このチュートリアルは、fmspec と `fmspec-rails` を使って、Rails のアプリケーションを、書いた仕様と照合する手順を、1つの題材で最後まで試す。
題材は、注文の決済である。
決済ジョブが外部の決済サービスを呼び、応答がタイムアウトすると、再試行する。

[tutorial.md](tutorial.md) と重なる部分（仕様の書き方、検査）があるが、この文書だけで読めるように、必要なところは繰り返して書く。
詳しい仕様は [dsl.md](dsl.md) に、`fmspec-rails` のリファレンスは [rails.md](rails.md) にある。

書いたコードは、続けて1つのファイルに貼ると、そのまま動く。
動かすには、`fmspec`、`fmspec-rails`、`railties`、`activerecord`、`activejob`、`actionpack`、`sqlite3` が要る。

## 1. 照合する Rails のアプリケーション

まず、検査される側のアプリケーションを作る。
データベースはメモリ上の SQLite、ジョブのキューはテスト用のアダプターにして、1つのファイルに収める。

```ruby
require "logger"
require "rails"
require "active_record/railtie"
require "active_job/railtie"
require "action_controller/railtie"
require "fmspec/rails"

# メモリ上の SQLite を使う。
ENV["DATABASE_URL"] = "sqlite3::memory:"

class ShopApp < Rails::Application
  config.load_defaults Rails::VERSION::STRING.to_f
  config.eager_load = false
  config.secret_key_base = "tutorial"
  config.logger = Logger.new(nil)
  config.hosts.clear
  config.active_job.queue_adapter = :test
  config.action_dispatch.show_exceptions = :none

  class << self
    # 決済に冪等キーを付けるか。最初は付けない（あとで不具合として見つける）。
    attr_accessor :idempotent
  end
end

ShopApp.initialize!
ActiveJob::Base.logger = Logger.new(nil)

ActiveRecord::Schema.verbose = false
ActiveRecord::Schema.define do
  create_table :orders do |t|
    t.string :status, null: false, default: "pending"
  end
end

ShopApp.idempotent = false
```

外部の決済サービスは、`PaymentGateway.client` に差し込む。
テストでは、応答を指示できる fake に差し替える。

```ruby
module PaymentGateway
  class Timeout < StandardError; end

  class << self
    attr_accessor :client
  end
end

# 決済サービスの fake。次の応答を指示でき、実際に行った決済を記録する。
# 冪等キーのついた請求は、同じキーの2回目以降、新しい決済にならない。
class FakeGateway
  attr_accessor :next_response
  attr_reader :charges

  def initialize
    @charges = []
    @keys = {}
  end

  def charge(order_id:, idempotency_key: nil)
    return :declined if next_response == :declined

    if %i[ok timeout_charged].include?(next_response) && !(idempotency_key && @keys[idempotency_key])
      @charges << order_id
      @keys[idempotency_key] = true if idempotency_key
    end
    raise PaymentGateway::Timeout unless next_response == :ok

    :ok
  end
end
```

注文、決済ジョブ、リクエストを受けるコントローラーを書く。

```ruby
class Order < ActiveRecord::Base; end

class ChargeJob < ActiveJob::Base
  retry_on PaymentGateway::Timeout, wait: 1.minute, attempts: 1000

  def perform(order_id)
    order = Order.find(order_id)
    return unless order.status == "pending"

    key = ShopApp.idempotent ? "order-#{order.id}" : nil
    order.update!(status: "paid") if PaymentGateway.client.charge(order_id: order.id, idempotency_key: key) == :ok
  end
end

class OrdersController < ActionController::API
  def checkout
    ChargeJob.perform_later(Order.find(params[:id]).id)
    head :accepted
  end
end

ShopApp.routes.draw do
  post "/orders/:id/checkout", to: "orders#checkout"
end
```

`POST /orders/:id/checkout` は、決済ジョブを積む。
ジョブは、決済サービスを呼び、成功なら注文を支払い済みにする。
タイムアウトすると、`retry_on` が、同じジョブを積み直す。

## 2. 仕様を書く

注文の決済を、有限の状態と遷移として書く。
決済サービスの応答は、ジョブが決められないので、内部選択（`choose`）で、取りうる応答のすべてを試す。

```ruby
Checkout = Fmspec.define(:checkout) do
  state :status, enum(:status, :pending, :paid), initial: :pending
  state :queued, bool, initial: false # 決済ジョブがキューにある
  # 決済サービスが実際に行った決済の数。0 と 1 以上を区別するので、0..2 に飽和させる。
  ghost :charges, int(0..2), initial: 0

  action :checkout do |s|
    guard { s.status == :pending && !s.queued }
    update(:queued) { true }
  end

  # ワーカーが決済ジョブを実行する。応答は、決済サービスが決める。
  action :run_job do |s|
    response = choose(enum(:response, :ok, :declined, :timeout_charged))
    guard { s.queued && (response != :declined || s.charges == 0) }
    charged = expr { response == :ok || response == :timeout_charged }
    update(:queued) { response == :timeout_charged } # タイムアウトは、再試行される
    # 再試行の請求は、冪等キーによって、新しい決済にならない。
    update(:charges) { charged ? max(s.charges, 1) : s.charges }
    update(:status) { response == :ok ? :paid : s.status }
  end

  invariant(:no_double_charge) { |s| s.charges <= 1 }
  invariant(:paid_means_charged) { |s| implies(s.status == :paid, s.charges == 1) }
end

Checkout.check.status # => :verified
```

- `ghost` は、実装の状態に現れない、履歴を記録するための状態変数である。モデル検査では、普通の状態変数として扱う。実装との照合では、期待した回数を代入せず、fake やデータベースに残った実際の記録から観測する。
- `timeout_charged` は、決済は行われたのに、応答がタイムアウトしたことを表す。次の `run_job` で、同じ注文を請求し直すが、冪等キーがあれば、決済は1回のままである。
- `charges` を `max(s.charges, 1)` で更新するのが、「再試行は新しい決済にならない」という仕様の主張である。実装がこれを守らないと、照合が失敗する。

`:verified` は、仕様そのものに、二重決済が起きないことを表す。
実装が、この仕様に従うかは、次の節で照合する。

## 3. 仕様と実装を結ぶ

`Fmspec::Rails.bind` で、仕様の操作と状態を、リクエストやジョブの実行と、データベースの観測に結ぶ。

```ruby
checkout_binding = Fmspec::Rails.bind(Checkout, app: ShopApp, records: [Order]) do
  setup do |c|
    c[:order] = Order.create!
    c[:gateway] = PaymentGateway.client = FakeGateway.new
  end

  command(:checkout) { |c| c.post("/orders/#{c[:order].id}/checkout") }

  # 応答を fake に指示してから、キューのジョブを実行する。
  command(:run_job, inject: [:response]) do |c, response:|
    c[:gateway].next_response = response
    c.perform_next_job
  end

  observe(:status) { |c| c[:order].reload.status.to_sym }
  observe(:queued) { |c| c.enqueued_jobs.any? }
  observe(:charges) { |c| [c[:gateway].charges.length, 2].min }
end
```

- `setup` は、テストケースごとに実行する。作った値は、`c[:名前]` に入れて、`command` や `observe` から使う。
- `command` は、仕様の操作を、実装の呼び出しにする。`c.post` は、アプリケーション（`app:`）へのリクエストで、`c.perform_next_job` は、キューの先頭のジョブを1つ実行する。
- `inject: [:response]` は、内部選択 `response` の値を、実装ではなくテストが決めて、ブロックにキーワードで渡す、という指定である。ここでは、決済サービスの応答を、fake に指示するのに使う。
- `observe` は、実装の状態を、仕様の値にする。`ghost` の `charges` は、fake の記録から観測する。

`fmspec-rails` は、各テストケースを、新しい `Context` で実行する。
データベースの変更は、トランザクションのロールバックで元に戻し、キューのアダプターと時刻も、ケースの中に閉じ込める。
戻せなかったときは、`Fmspec::Rails::IsolationError` で、テストを失敗させる。

## 4. 照合する

```ruby
result = Checkout.test(checkout_binding, cases: 100, steps: 8, seed: 1)
result.status # => :conformance_failure
```

`test` は、仕様から操作列を作り、実装に適用して、各ステップのあとで、観測を仕様の状態と比べる。
`seed` を固定すると、同じ操作列で再現できる。

結果は、食い違いが見つかったことを示す。
報告を読む。

```ruby
puts result
# Conformance failure: checkout / charges
#   seed: 1
#   1. checkout()
#   2. run_job(response: :timeout_charged)
#   3. run_job(response: :timeout_charged)
#   (5 steps before shrinking)
#   expected charges: 1
#   observed charges: 2
#   ...
```

報告は、再現する最短の操作列を示す。
決済は行われたが、応答がタイムアウトし、ジョブが再試行される。
実装は、再試行の請求にも、新しい決済を行ったので、決済サービスの記録は2件になった。
仕様は、再試行は新しい決済にならない、と言っているので、`charges` が食い違った。

原因は、ジョブが冪等キーを付けていないことである（`ShopApp.idempotent` が偽）。

## 5. 実装を直して、もう一度照合する

冪等キーを付ける。

```ruby
ShopApp.idempotent = true

result = Checkout.test(checkout_binding, cases: 100, steps: 8, seed: 1)
result.status          # => :passed
result.matched_steps   # => 421
```

100ケースの、すべての観測が、仕様と一致した。
照合したステップは421で、100ケース × 8ステップの800に満たない。注文が支払い済みになると、実行できる操作がなくなり、そのケースは、8ステップより早く終わるからである。

`:passed` は、実装が正しい証明ではない。
試した操作列の範囲で、仕様と一致した、という意味である。
仕様に書いていない性質は、検査されない。

## 6. 失敗の再現と縮小

失敗した操作列は、`replay:` で、再現できる。
仕様のモデル検査が見つけた反例のトレースも、同じ方法で、実装に再生できる。

```ruby
ShopApp.idempotent = false

buggy = Checkout.test(checkout_binding, cases: 100, steps: 8, seed: 1)
buggy.inputs.length # => 3
again = Checkout.test(checkout_binding, replay: buggy.inputs)
again.status        # => :conformance_failure

ShopApp.idempotent = true
```

`TestResult#inputs` は、失敗を再現する操作列（縮小したもの）である。
`replay:` は、生成せずに、その操作列を1回だけ実行する。

モデル検査の反例を、実装で再現するときは、`Checkout.test(binding, replay: Checkout.check.trace)` のようにする。
実装も、仕様と同じ違反に至れば、`:model_violation` になる。

## 7. binding を書きやすくする補助

実際のアプリケーションでは、binding が長くなる。
`fmspec-rails` は、よく出る定型の補助を持つ。

| 補助 | 使いどころ |
|---|---|
| `records: :all` | アプリケーションのすべてのテーブルを、隔離の検査の対象にする。`isolation: :deletion` では、外部キーを無視して消す |
| `c.name(名前, レコード)` と `c.labels(クラス, ID の列)` | 観測で、レコードの ID を、仕様が使う値（ユーザーの番号など）に写す |
| `Fmspec::Rails.defer_callback(レコード, :メソッド)` | コールバックやメソッドの呼び出しを、次のステップまで遅らせ、`release` で実行する。1回の呼び出しの中で起きる処理を、仕様の2つのステップに分けるときに使う |
| process に `setup` を書かない | ステップに `Fmspec::Rails::Instance` が渡り、`i[:名前]` で、インスタンスだけの値を持てる |
| `observe` のキャッシュ | 観測は、クエリキャッシュを使わずに行う。別の接続の変更が、観測に反映される |

binding の雛形は、仕様から作れる。

```ruby
puts Checkout.binding_scaffold(const: "Checkout", rails: true)
```

雛形は、すべての操作、プロセスのステップ、状態変数を並べ、本体は `raise NotImplementedError` にする。
書き忘れた箇所は、実行すると、その場で止まる。

## 8. 並行するリクエストとジョブ

ここまでの検査は、操作を1つずつ、順に実行した。
並行して動くリクエストやジョブの競合を検査するには、仕様に `process` を書き、binding の `process` で、ステップごとの実装を結ぶ。

- 各プロセスのインスタンスは、専用のスレッドと、データベースの接続を持つ。
- テストは、ステップを、仕様のとおりの順に、1つずつ実行する。スレッドを自由に走らせるストレステストではなく、反例のスケジュールを、実装で再現する。
- `isolation: :transaction` は使えない。`:deletion` と専用のデータ、または専用のデータベースを使う。メモリ上の SQLite は、接続ごとに別のデータベースになるので、複数の接続を使うテストはできない。

ジョブの途中のクラッシュと再試行は、`Fmspec::Rails::Checkpoints` で、ジョブの `perform` の中にステップの境界を書き、`Binding#job` で、仕様のプロセスに結ぶ。
ここでは扱わない。設計は [rails_jobs_design.md](rails_jobs_design.md)、使い方は [rails.md](rails.md) にある。

実際のアプリケーション（Campfire）で、並行するリクエストの競合を、仕様と実装の両方で調べた例は、[examples/campfire/README.md](../examples/campfire/README.md) にある。

## 9. 次に読むもの

| 知りたいこと | 文書 |
|---|---|
| `fmspec-rails` の API の全体 | [rails.md](rails.md) |
| 仕様の書き方 | [dsl.md](dsl.md)、[tutorial.md](tutorial.md) |
| ジョブのステップとクラッシュ | [rails_jobs_design.md](rails_jobs_design.md) |
| 実アプリケーション（Campfire）での適用 | [examples/campfire/README.md](../examples/campfire/README.md) |
| 検査の保証の範囲 | [verification.md](verification.md) |
