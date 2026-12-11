# チュートリアル：チケット販売から決済ジョブまで

このチュートリアルは、1つの題材を段階的に育てながら、fmspec の使い方を一通り試す。
前半はチケット販売の仕様で、仕様を書き、検査し、誤りを見つけ、検証が空虚でないことを確かめる。
後半は決済ジョブの仕様で、再試行、外部サービスの応答、応答の期限を扱い、最後に、仕様を Ruby の実装と照合する。

各段階の終わりに、実行した結果を示す。
書いたコードは、そのまま `ruby` で動く（`require "fmspec"` が要る。インストールは README にある）。
詳しい書き方は [dsl.md](dsl.md) にある。

## 1. 最初の仕様

チケットを売る仕様を書く。
状態は売った枚数で、買うと増え、取り消すと減る。
売れる枚数には上限がある。

```ruby
require "fmspec"

Tickets = Fmspec.define(:tickets) do
  state :sold, int(0..4), initial: 0
  constant :CAPACITY, 3

  action :purchase, quantity: 1..2 do |s, quantity|
    guard { s.sold + quantity <= const(:CAPACITY) }
    update(:sold) { s.sold + quantity }
  end

  action :cancel do |s|
    guard { s.sold > 0 }
    update(:sold) { s.sold - 1 }
  end

  invariant(:capacity_respected) { |s| s.sold <= const(:CAPACITY) }
  reachable(:sold_out) { |s| s.sold == const(:CAPACITY) } # 4章で説明する。検査の結果には影響しない
end

result = Tickets.check
result.status       # => :verified
result.verified?    # => true
result.visited_states # => 4
```

- `state` は状態変数で、型と初期値を持つ。`int(0..4)` は、0から4までの整数である。
- `constant` は、検査のあいだ変わらない値である。名前は大文字で書く。
- `action` は、状態を変える操作である。`guard` が真のときだけ実行でき、`update` が次の状態を決める。`purchase` は公開引数 `quantity` を、1か2の値で取る。
- `invariant` は、到達できるすべての状態で成り立つべき性質である。

`check` は、初期状態から、すべての操作とすべての引数の組をたどる。
到達できる状態は4つ（0、1、2、3枚）で、不変条件はどれでも成り立つので、結果は `:verified` になる。
`:verified` は、検証済みの中核が、探索の結果を確かめたときだけ返る。

## 2. 誤りと反例

`purchase` の上限を取り違えた版を書く。

```ruby
Buggy = Fmspec.define(:buggy_tickets) do
  state :sold, int(0..4), initial: 0
  constant :CAPACITY, 3

  action :purchase, quantity: 1..2 do |s, quantity|
    guard { s.sold + quantity <= 4 } # 上限を取り違えた
    update(:sold) { s.sold + quantity }
  end

  invariant(:capacity_respected) { |s| s.sold <= const(:CAPACITY) }
end

result = Buggy.check
result.status                  # => :violated
result.property["name"]        # => "capacity_respected"

result.trace.initial           # => {"sold" => 0}
result.trace.steps.map { |s| [s.action, s.args, s.state] }
# => [[:purchase, {"quantity" => 2}, {"sold" => 2}],
#     [:purchase, {"quantity" => 2}, {"sold" => 4}]]
```

不変条件が破れると、`:violated` と、初期状態からの操作の列（トレース）が返る。
トレースは、最短のものである。
ここでは、2枚を2回買うと、4枚になって、上限の3枚を超える。

トレースは、判定ゲートが、初期状態から再生して確かめたものだけが返る。
探索器が間違えても、誤った反例は返らない。

長いトレースは、`Model#shrink` で、同じ違反を保ったまま短くできる。

```ruby
Buggy.shrink(result.trace).trace.length # => 2
```

## 3. 定数を変えて検査する

上限の3枚は、定数 `CAPACITY` に置いた。
`with` で、定数を変えた仕様を作り、`sweep` で、複数の値をまとめて検査できる。

```ruby
Tickets.with(CAPACITY: 4).check.verified?
# => true

Tickets.sweep(CAPACITY: [2, 3, 4]) { |model| model.check.status }
# => [[{CAPACITY: 2}, :verified], [{CAPACITY: 3}, :verified], [{CAPACITY: 4}, :verified]]
```

検査の結果は、その値のモデルについてだけの判定である。
定数のほかの値については、何も言わない。

## 4. 検証が空虚でないことを確かめる

不変条件は、「悪いことが起きない」という主張なので、モデルが何もしなくても `:verified` になる。
`guard` が強すぎて、`purchase` が一度も実行できなくなっても、同じである。

```ruby
Vacuous = Fmspec.define(:vacuous) do
  state :sold, int(0..4), initial: 0
  constant :CAPACITY, 3

  action :purchase, quantity: 1..2 do |s, quantity|
    guard { s.sold + quantity <= const(:CAPACITY) && s.sold > 5 } # 常に偽
    update(:sold) { s.sold + quantity }
  end

  invariant(:capacity_respected) { |s| s.sold <= const(:CAPACITY) }
  reachable(:sold_out) { |s| s.sold == const(:CAPACITY) }
end

Vacuous.check.status                        # => :verified
Vacuous.dead_actions                        # => [:purchase]
Vacuous.reachability.fetch(:sold_out).status # => :unreachable
```

`:verified` でも、`purchase` は一度も実行されていない。
次の2つで、そのことが分かる。

- `reachable` は、述語が真になる状態に到達できるかを検査する。`:reached`（最短のトレースつき）、`:unreachable`、`:unknown`、`:error` のどれかを返す。安全性の判定（`check`）には、影響しない。
- `dead_actions` は、到達できるどの状態でも実行できない操作の名前を返す。探索器の報告であり、検証済みの値ではない。

正しい版では、売り切れに到達でき、実行できない操作はない。

```ruby
Tickets.reachability.fetch(:sold_out).status # => :reached
Tickets.dead_actions                         # => []
```

この確認は、`audit` で一度にできる。
`check`、`dead_actions`、`reachability`、`liveness` を実行して、所見を重さ別に並べる。

```ruby
puts Vacuous.audit
# audit: failures found
# failures (1)
#   - reachable sold_out cannot be reached
# suspicious (1)
#   - action purchase is never enabled in any reachable state
# info (2)
#   - 1 reachable state(s) visited
#   - 1 initial state(s)

Vacuous.audit.ok?  # => false
Tickets.audit.ok?  # => true
```

`ok?` は、失敗の所見がないことを表す。
実行できない操作や、上限で打ち切られた探索は「疑わしい点」として並び、`audit(strict: true)` なら `ok?` を偽にする。
`ok?` が真でも仕様が正しいとは限らない。空洞の兆候が見つからなかった、という報告である。

## 5. 並行するプロセスと障害

ここから、決済ジョブの仕様に移る。
ジョブは、決済を呼んでから、注文を保存する。
途中で落ちると、最初からやり直す。

```ruby
Naive = Fmspec.define(:charge_naive) do
  state :charges, int(0..2), initial: 0 # 決済サービスが行った決済の数
  state :paid, bool, initial: false

  process :job, crash: :restart do
    step(:charge) { |s| update(:charges) { min(s.charges + 1, 2) } }
    step(:save) { |_s| update(:paid) { true } }
  end

  invariant(:charged_at_most_once) { |s| s.charges <= 1 }
end

result = Naive.check(deadlock: true)
result.status                         # => :violated
result.trace.steps.map(&:action)
# => [:"job[0].charge", :"job[0].crash", :"job[0].charge"]
```

`process` は、プログラムカウンタをもつ、並行するプロセスである。
ステップは、それぞれ atomic に実行される。
`crash: :restart` は、プロセスがステップの間で落ち、最初のステップからやり直すことを表す。
`deadlock: true` は、操作が1つもできない状態を、検査の対象にする。

トレースが示すとおり、決済のあとで落ち、再試行で、決済を2回行ってしまう。
決済サービスに、冪等キーを渡せば、2回目は新しい決済にならない。

```ruby
Idempotent = Fmspec.define(:charge_idempotent) do
  state :charges, int(0..2), initial: 0
  state :key_used, bool, initial: false # 決済サービスが、冪等キーを受け取ったか
  state :paid, bool, initial: false

  process :job, crash: :restart do
    step(:charge) do |s|
      update(:charges) { s.key_used ? s.charges : s.charges + 1 }
      update(:key_used) { true }
    end
    step(:save) { |_s| update(:paid) { true } }
  end

  invariant(:charged_at_most_once) { |s| s.charges <= 1 }
end

Idempotent.check(deadlock: true).status # => :verified
```

## 6. 外部サービスの応答を選ぶ

決済サービスの応答は、ジョブが決められない。
`choose` で、取りうる応答のすべてを試す。

```ruby
Gateway = Fmspec.define(:gateway) do
  state :charges, int(0..2), initial: 0
  state :status, enum(:status, :pending, :paid, :failed), initial: :pending

  action :pay do |s|
    response = choose(enum(:response, :ok, :declined, :timeout_charged))
    guard { s.status == :pending }
    update(:charges) { response == :declined ? s.charges : min(s.charges + 1, 2) }
    update(:status) { response == :ok ? :paid : (response == :declined ? :failed : s.status) }
  end

  invariant(:charged_at_most_once) { |s| s.charges <= 1 }
end

result = Gateway.check
result.status # => :violated
result.trace.steps.map { |s| [s.action, s.choices] }
# => [[:pay, {"response" => "timeout_charged"}], [:pay, {"response" => "ok"}]]
```

`timeout_charged` は、決済は行われたのに、応答がタイムアウトしたことを表す。
状態は `pending` のままなので、`pay` をもう一度実行でき、決済が2回になる。
`choose` の名前（`response`）は、代入先の局所変数の名前から決まる。

## 7. 応答の期限と、いつか必ず

ジョブを待ち行列に入れると、ワーカーが処理する。
処理は失敗することがあり、失敗すると待ち行列に戻る。

`responds` は、トリガーのあと、数えるステップで期限以内に応答が起きることを、有限の観測器で検査する。

```ruby
Jobs = Fmspec.define(:jobs) do
  state :queued, bool, initial: false
  state :tries, int(0..2), initial: 0
  state :done, bool, initial: false

  action :enqueue do |s|
    guard { !s.queued && !s.done }
    update(:queued) { true }
  end

  action :work do |s|
    ok = choose(bool)
    guard { s.queued && (ok || s.tries < 2) } # 失敗は2回まで
    update(:queued) { !ok }
    update(:done) { ok }
    update(:tries) { ok ? s.tries : s.tries + 1 }
  end

  terminal { |s| s.done }

  responds(:processed, within: 3, counting: [:work]) do
    trigger :enqueue
    response { |s| s.done }
  end
end

Jobs.check(deadlock: true).status # => :verified
```

失敗できる回数を3回にすると（`s.tries < 3`、`int(0..3)`）、3回の `work` で終わらない実行が現れ、`responds` が破れる。
そのときのトレースは、`enqueue`、失敗が3回、成功、の5ステップである。

期限を書きたくないときは、`leads_to` を使う。
「トリガーのあと、応答がいつか必ず起きる」ことを、公平性の仮定の下で調べる。

```ruby
Retry = Fmspec.define(:retry_forever) do
  state :queued, bool, initial: false
  state :done, bool, initial: false

  action :enqueue do |s|
    guard { !s.queued && !s.done }
    update(:queued) { true }
  end

  action :succeed do |s|
    guard { s.queued }
    update(:queued) { false }
    update(:done) { true }
  end

  action :retry_job do |s|
    guard { s.queued }
    unchanged
  end

  terminal { |s| s.done }

  leads_to(:settled, fair: [:succeed]) do
    trigger { |s| s.queued }
    response { |s| s.done }
  end
end

Retry.liveness.fetch(:settled).status # => :no_counterexample
```

`fair: [:succeed]` は、`succeed` がずっと実行できるなら、いつかは実行される、という仮定である。
`fair:` を外すと、`retry_job` を永久に繰り返す実行が、反例になる（`:counterexample`）。

`leads_to` は、今は反例の探索だけで、「反例がない」ことは、検証済みの主張ではない。
そのため、結果は `:verified` でなく `:no_counterexample` になる。

## 8. 実装と照合する

仕様が正しくても、実装が仕様に従うとは限らない。
`bind` で、仕様の操作と状態を、実装の呼び出しと観測に結び、`test` で照合する。

照合する実装は、チケット販売の仕様に対する、次の Ruby のクラスとする。

```ruby
class BoxOffice
  attr_reader :sold

  def initialize(capacity)
    @capacity = capacity
    @sold = 0
  end

  def sell(quantity)
    raise ArgumentError, "sold out" if @sold + quantity > @capacity

    @sold += quantity
  end

  def refund
    @sold -= 1
  end
end

def binding_for(model, klass)
  model.bind do
    setup { klass.new(3) }                                             # 各ケースで、新しい実装を作る
    command(:purchase) { |office, quantity:| office.sell(quantity) }   # 仕様の操作を、実装の呼び出しにする
    command(:cancel, method: :refund)
    observe(:sold) { |office| office.sold }                            # 実装の状態を、仕様の値にする
  end
end

result = Tickets.test(binding_for(Tickets, BoxOffice), cases: 50, steps: 10, seed: 1)
result.status          # => :passed
result.matched_steps   # => 500
```

`test` は、仕様から操作列を生成して、実装に適用し、各ステップのあとで、観測を仕様の状態と比べる。
`seed` を固定すると、同じ操作列で再現できる。

取り消しで、2枚を戻してしまう実装に変える。

```ruby
class ForgetfulBoxOffice < BoxOffice
  def refund
    @sold = [@sold - 2, 0].max
  end
end

result = Tickets.test(binding_for(Tickets, ForgetfulBoxOffice), cases: 50, steps: 10, seed: 1)
result.status # => :conformance_failure
puts result
# Conformance failure: tickets / sold
#   seed: 1
#   1. purchase(quantity: 2)
#   2. cancel()
#   expected sold: 1
#   observed sold: 0
#   ...
```

失敗の報告は、再現する最短の操作列と、仕様の期待する値、実装の観測した値を示す。
操作列は、縮小されている。

binding を一から書くのは手間なので、仕様から雛形を出せる。

```ruby
puts Tickets.binding_scaffold(const: "Tickets")
```

雛形は、すべての操作と状態変数を並べ、本体は `raise NotImplementedError` である。
書き忘れた箇所は、実行すると、その場で止まる。

照合の結果が通ることは、実装が正しい証明ではない。
試した操作列の範囲で、仕様と一致した、という意味である。
仕様に書いていない性質は、検査されない。

## 9. 次に読むもの

| 知りたいこと | 文書 |
|---|---|
| 状態、操作、式、型の書き方 | [dsl.md](dsl.md) |
| 2つの層（操作のブロックと式ブロック） | [dsl.md](dsl.md) の「仕様の定義」 |
| Rails のアプリケーションとの照合 | [rails.md](rails.md) |
| 実際のアプリケーション（Campfire）での例 | [examples/campfire/README.md](../examples/campfire/README.md) |
| クラッシュと再試行の例 | [examples/crash/README.md](../examples/crash/README.md) |
| 検査の保証の範囲 | [verification.md](verification.md) |
