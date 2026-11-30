# 既存の不変条件をAST版で書き直す机上の試行

[invariant_ast.md](invariant_ast.md) の v0 に語彙を足す前に、既存の不変条件をAST版で書き直し、書けるものと書けないものを分類した。
対象は、`examples/`、`fmspec-rails/`、`test/models.rb` にある `invariant` のブロック31件である。

書き直しは紙の上で行った。
機械で確かめた範囲は次のとおりである。

- 「v0 で書ける」とした8件と、含意を `||` に直した2件は、試行実装で変換し、トレーシング版のIRと比べた。8件の比較は `test/invariant_ast_test.rb` に入れてある。
- 31番は、8通りの式のうち含意を使わない6通りを、宣言ごとに書いて検査し、元のテストと同じ判定になることを確かめた。これも同じテストに入れてある。
- それ以外は、Prismで構文として読めることだけを確かめた。v0 にない語彙を使うので、変換はしていない。

## 書き直しに使う仮の書き方

v0 にない語彙は、次の書き方を仮に置いて書き直した。
どれも決定ではなく、分類のための仮定である。

| 語彙 | 仮の書き方 |
|---|---|
| 含意 | `implies(a, b)` |
| Map、List、Tuple の要素 | `m[k]`、`l[i]`、`t[0]` |
| Record のフィールド | `r[:name]` |
| Option、Set の述語 | `o.none?`、`x.include?(y)`、`x.empty?` |
| 複合型の値 | `some(x)`、Tuple の `[1, 3]` |
| 量化 | `forall(型) { \|x\| 式 }`、`exists(型) { \|x\| 式 }` |
| プロセスの状態 | `s.worker[0].pc`、`s.worker[0].done`。添字は整数リテラル |

量化の範囲には、外側のローカル変数が持つ型（`node` など）をそのまま書いた。
この参照をどう書くかは決まっていない（「量化の範囲にする型の参照」）。

## 分類の結果

| 分類 | 件数 | 番号 |
|---|---|---|
| A. v0 で書ける | 8 | 2、3、6、24、25、27、29、30 |
| B. 含意を足せば書ける | 2 | 26、28 |
| C. 複合型、量化、プロセスの状態を足せば書ける | 12 | 5、8、9、10、12、13、14、15、16、18、22、23 |
| D. ヘルパーを手で展開すれば、Cまでの語彙で書ける | 3 | 1、11、17 |
| E. インスタンスの数を固定して手で展開すれば書ける | 4 | 7、19、20、21 |
| F. 宣言を場合ごとに分ければ書ける | 2 | 4、31 |

AからDまでの25件は、語彙を足せば元と同じ意味で書ける。
Eの4件は書けるが、インスタンスの数を変えるたびに不変条件を書き直すことになる。
Fの2件は、1つの宣言では書けない。
4番はインスタンスの数ごとに、31番は式ごとに宣言を分ければ書ける。
したがって、書けない不変条件はない。
EとFで問われるのは、分けて書く手間をどこまで減らすかである。

## 書き直しから分かること

### 足す語彙の順序

元の31件が使う語彙を数えると、次のようになる。

| 語彙 | 使う件数 |
|---|---|
| 含意 | 15 |
| 複合型の添字、フィールド、述語、等価性 | 15 |
| 量化 | 9 |
| プロセスの状態 | 8 |

含意は半数が使い、追加も軽い。
複合型と量化は同じ不変条件に一緒に現れることが多い（9件の量化のすべてが、本体で添字を使う）。
したがって、含意の次は、添字と量化を1つのまとまりとして足すことになる。

[ast_unification.md](ast_unification.md) は量化を最後の段階に置いているが、31件のうち9件は量化がなければ書けない。
量化の変換そのものは軽く、重いのは束縛を含む対応の検証である。
変換と検証の順序を分けて、変換は早い段階で足すのがよい。

### 量化の範囲にする型の参照

量化の9件は、すべて型の全体をたどる（`forall(node)`）。
その型は、どれも外側のローカル変数が持つ型のオブジェクトである。
v0 はローカル変数の参照を受理しないので、型を指す書き方が要る。
候補は次の3つである。

- **名前で指す**：Enum はIRに名前を持つので、`forall(:node)` と書ける。有界Intには名前がないので、型に名前を付ける宣言が別に要る。
- **状態変数から得る**：9件とも、その型をキーにする Map の状態変数がある。`forall(s.cache.keys)` のように、Map のキーをたどる量化で書ける。型の参照は要らなくなるが、Map が全域でないモデルでは意味が変わる。
- **取り込む**：宣言の引数で、名前と型のオブジェクトを渡す。v0 で外した `capture:` を、型に限って戻すことになる。

### プロセスのインスタンスにわたる式

Rubyの繰り返しで式を組み立てている5件（4、7、19、20、21）は、すべてプロセスのインスタンスにわたる式である。
`s.worker[i]` の `i` はRubyの整数でなければならず、IRの上ではインスタンスごとに別の状態変数になる。
そのため、束縛変数を添字にした `forall(…) { |i| s.worker[i].done }` はIRで表せない。
Map を使う状態変数（`s.y[i]`）は、同じ5件の中でも量化で書けている。

生成の受け皿は、ヘルパー一般の問題としてではなく、この1点の問題として決められる。
候補は次の3つで、1つ目を勧める。

**インスタンスをたどる書き方を足し、変換時に展開する。**
`s.プロセス名` に、ブロック付きの `all?`、`any?`、`count` を受理する。
変換器は、プロセスの宣言からインスタンスの数を得て、ブロックの本体をその数だけ並べる。
4番は次の1つの宣言になり、インスタンスの数がいくつでも同じソースで済む。

```ruby
invariant_ast(:no_message_lost) do |s|
  s.queue + s.worker.count { |w| w.holding } + s.acked == s.messages
end
```

規則は次のようにする。

- 受け手は `s.プロセス名` に限る。Rubyの配列や範囲には使えない。
- ブロックの第1引数 `w` は、`w.pc`、`w.done`、`w.ローカル変数` の形でだけ使う。展開のたびに、そのインスタンスの状態変数に解決する。
- ブロックの第2引数を書くと、インスタンスの番号を受け取る。展開のたびに整数リテラルに置き換える。21番の `s.x[i]` や、19番と7番の「別のインスタンス」（入れ子にして `i != j` で書く）に使う。番号の計算はIRの式として残すので、変換器は計算しない。
- `all?` は `all` の並びに、`any?` は `any` の並びに、`count` は `ite(条件, 1, 0)` の和に展開する。
- 意味は、展開した式そのものとする。インスタンスの番号順に評価し、値が決まれば打ち切る。IRの `forall` は失敗を保留して最後までたどるので、それとは違う。

この展開は、トレーシング版がRubyの繰り返しで作っているIRと同じ形になる。
4番を3つのインスタンスで作ったトレーシング版のIRは、`ite` の和を左から足した形だった。

費用は2つある。
受理文法に束縛が入る。
ただしIRの束縛にはならず、変換時に消える。
もう1つは、対応を検査する側にインスタンスの数を渡す方法である。
IRではインスタンスは `worker[0].holding` という名前の普通の状態変数で、プロセスという単位がない。
名前から数を読むのか、宣言の記録に載せるのかを決める必要がある。

**インスタンスを添字で引けるIRにする。**
プロセスの状態を、インスタンスの番号をキーにする Map として持ち、数える演算をIRに足す。
量化も和もIRの演算になるが、プロセスの下ろし方と、中核の式と証明を変える大きな変更になる。

**モデルの側で数を持つ。**
処理中の数を状態変数として持てば、4番は v0 のままで書ける。
しかし、その変数が各インスタンスの状態と合っていることは別に確かめる必要があり、その条件は元の和そのものである。
問題が移るだけなので、採らない。

1つ目の書き方は、含意、添字、量化、プロセスの状態を足した後に入れる。
それまでは、EとFの4番は場合ごとに宣言を書くか、トレーシング版のままにする。

### ヘルパーとローカル変数

ヘルパーを使う不変条件は、プロセスにわたる5件と31番を除くと3件（1、11、17）で、どれも手で展開できた。
31番も、式ではなく宣言を渡す形にすれば、ヘルパーなしで書ける。
展開で増える重複は小さい。
1番は構築時の分岐を外側の `if` に出し、11番は1度しか使わないヘルパーを本体に戻し、17番は同じ式が2度ずつ現れるだけである。
名前を付けた述語を宣言して式から呼ぶ仕組みは、この31件からは必要にならない。

ブロックの中でローカル変数に式や lambda を置く書き方は、4件（4、8、17、19）にあった。
受理するなら、意味は「使った場所に式を置き換える」とするのがトレーシング版と合う。
`let` に変換すると、式を1度だけ先に評価するので、評価エラーの出方が変わる。

### 型に依存する変換

シンボルリテラルの役割は、受け手の型で決まる。

- `s.cache[i][:state]` の `:state` は、Record のフィールド名である。
- `s.who_is_on_bank[:e]` の `:e` は、Map のキーにする Enum のラベルである。
- `s.cache[i] == :e` の `:e` は、比較の相手から型が決まる Enum のラベルである。

Tuple の `[1, 3]` と `some(x)` も、比較の相手から型が決まる。
複合型を足すと、変換は構文だけでは決まらず、部分式の型を見て決めることになる。
[ast_unification.md](ast_unification.md) の対応の定義（`ast_rel`）も、型の環境を引数に取る必要がある。

### IRの形が変わる書き直し

意味は同じでも、IRの形がトレーシング版と変わる書き直しがある。

- 含意を `||` で書く（26、28）。`implies` が `any` と `ne` になる。
- 3つ以上の条件を `&&` でつなぐ（7、19、21）。n項の `all` が、2項の `all` の入れ子になる。
- Rubyの繰り返しを量化で書く（20、21の `s.y[i]`）。`any` の並びが `exists` になる。
- 定数を参照する（30）。リテラルが名前参照になる。

v0 の受入基準は「トレーシング版とIRが一致する」だが、これが成り立つのは分類Aに限られる。
語彙を足した後の比較は、IRの一致ではなく、判定とトレースの一致で行うことになる。

## 次に決めること

1. 含意の書き方。`implies(a, b)` か、`a.implies(b)` か、`||` で書かせるか。
2. 量化の範囲にする型の参照の書き方。
3. プロセスのインスタンスにわたる式の扱い。
4. ブロックの中のローカル変数を受理するか。

1と2が決まれば、分類Dまでの25件を書ける語彙が定まる。
3は、Eの4件とFの4番を1つの宣言で書けるようにするかを決める。
勧める案は「プロセスのインスタンスにわたる式」に書いた。

## 個別の書き直し

番号は、ファイル名の順、ファイルの中では行の順である。

### A. v0 で書ける

| 番号 | 場所 | AST版 |
|---|---|---|
| 2 | `examples/crash/double_charge.rb:39` | `s.charges <= 1` |
| 3 | `examples/crash/outbox.rb:53` | `s.mails <= 1` |
| 6 | `examples/tlaplus/models/die_hard.rb:24` | `s.big != 4` |
| 24 | `fmspec-rails/test/support/checkout_spec.rb:59` | `s.charges <= 1` |
| 25 | `fmspec-rails/test/support/checkout_spec.rb:60` | `s.fulfillments <= 1` |
| 27 | `fmspec-rails/test/support/checkout_spec.rb:62` | `(s.status == :paid) == (s.fulfillments == 1)` |
| 29 | `fmspec-rails/test/support/withdrawal_spec.rb:67` | `s.balance + s.withdrawn == 2` |
| 30 | `test/models.rb:26` | `s.sold <= s.capacity` |

30番以外は、トレーシング版とIRが一致した。
30番は、`capacity` がリテラルから名前参照に変わる。

### B. 含意を足せば書ける

| 番号 | 場所 | AST版 | v0 での書き方 |
|---|---|---|---|
| 26 | `fmspec-rails/test/support/checkout_spec.rb:61` | `implies(s.status == :paid, s.charges == 1)` | `s.status != :paid \|\| s.charges == 1` |
| 28 | `fmspec-rails/test/support/checkout_spec.rb:63` | `implies(s.status == :cancelled, s.charges == 0)` | `s.status != :cancelled \|\| s.charges == 0` |

### C. 複合型、量化、プロセスの状態を足せば書ける

5番（`examples/tlaplus/models/bakery.rb:88`）。プロセスの状態を使う。

```ruby
invariant_ast(:mutual_exclusion) { |s| !(s.p[0].pc == :cs && s.p[1].pc == :cs) }
```

8番（`examples/tlaplus/models/ewd840.rb:36`）。元はローカル変数 `detected` に前件を置いている。

```ruby
invariant_ast(:termination_detection) do |s|
  implies(s.tpos == 0 && s.tcolor == :white && s.color[0] == :white && !s.active[0],
          forall(node) { |i| !s.active[i] })
end
```

9番（`examples/tlaplus/models/ewd840.rb:41`）。

```ruby
invariant_ast(:inv) do |s|
  forall(node) { |i| implies(s.tpos < i, !s.active[i]) } ||
    exists(node) { |j| j <= s.tpos && s.color[j] == :black } ||
    s.tcolor == :black
end
```

10番（`examples/tlaplus/models/german_control.rb:64`）。

```ruby
invariant_ast(:coherence) do |s|
  forall(node) do |i|
    forall(node) do |j|
      implies(i != j,
              implies(s.cache[i] == :e, s.cache[j] == :i) &&
              implies(s.cache[i] == :s, s.cache[j] == :i || s.cache[j] == :s))
    end
  end
end
```

12番（`examples/tlaplus/models/german_data.rb:97`）。Option の値を作り、Option 同士を比べる。

```ruby
invariant_ast(:data_prop) do |s|
  implies(!s.ex_gntd, s.mem_data == s.aux_data) &&
    forall(node) { |i| implies(s.cache[i][:state] != :i, s.cache[i][:data] == some(s.aux_data)) }
end
```

13番（`examples/tlaplus/models/german_data.rb:102`）。

```ruby
invariant_ast(:transaction_consistency) { |s| (s.cur_cmd == :empty) == s.cur_ptr.none? }
```

14番（`examples/tlaplus/models/german_data.rb:104`）。

```ruby
invariant_ast(:directory_accurate) do |s|
  forall(node) do |i|
    implies(s.cache[i][:state] == :s || s.cache[i][:state] == :e, s.shr_set.include?(i))
  end
end
```

15番（`examples/tlaplus/models/german_data.rb:108`）。

```ruby
invariant_ast(:exclusive_isolation) do |s|
  forall(node) do |i|
    implies(s.cache[i][:state] == :e,
            s.ex_gntd && forall(node) { |j|
              i == j || (s.cache[j][:state] == :i && s.chan2[j][:cmd] != :gnt_s &&
                         s.chan2[j][:cmd] != :gnt_e && s.chan3[j][:cmd] != :inv_ack)
            })
  end
end
```

16番（`examples/tlaplus/models/german_data.rb:119`）。

```ruby
invariant_ast(:writeback_carries_latest) do |s|
  forall(node) do |i|
    implies(s.chan3[i][:cmd] == :inv_ack && s.cur_cmd != :empty && s.ex_gntd,
            s.chan3[i][:data] == some(s.aux_data) && forall(node) { |j|
              i == j || (s.cache[j][:state] != :e && s.chan2[j][:cmd] != :gnt_e &&
                         s.chan3[j][:cmd] != :inv_ack)
            })
  end
end
```

18番（`examples/tlaplus/models/missionaries_and_cannibals.rb:28`）。`:e` は Map のキーにする Enum のラベルである。

```ruby
invariant_ast(:solution) { |s| !s.who_is_on_bank[:e].empty? }
```

22番（`examples/tlaplus/models/sliding_puzzles.rb:72`）。Tuple の値を書き、Tuple 同士を比べる。

```ruby
invariant_ast(:klotski_goal) { |s| s.square != [1, 3] }
```

23番（`examples/tlaplus/models/t_commit.rb:27`）。

```ruby
invariant_ast(:consistent) do |s|
  forall(rm) { |a| forall(rm) { |b| !(s.rm_state[a] == :aborted && s.rm_state[b] == :committed) } }
end
```

### D. ヘルパーを手で展開すれば書ける

1番（`examples/crash/discarded_job.rb:36`）。
元は、構築時の値 `variant` で選んだ lambda を、ブロックから呼んでいる。

```ruby
ended = variant == :bounded_faults ? ->(s) { s.job[0].done } : ->(s) { s.job[0].done | s.job[0].crashed }
invariant(:settled) { |s| ended.call(s).implies(s.order.ne(:pending)) }
```

構築時の分岐を外側の `if` に出し、宣言を2つ書く。
後件が2か所に重複する。

```ruby
if variant == :bounded_faults
  invariant_ast(:settled) { |s| implies(s.job[0].done, s.order != :pending) }
else
  invariant_ast(:settled) { |s| implies(s.job[0].done || s.job[0].crashed, s.order != :pending) }
end
```

11番（`examples/tlaplus/models/german_data.rb:90`）。
元は、ブロックを受け取るヘルパー `pairs` で、異なる2つのノードにわたる量化を書いている。
`pairs` を使うのはこの1か所なので、本体に戻す。

```ruby
invariant_ast(:coherence) do |s|
  forall(node) do |i|
    forall(node) do |j|
      implies(i != j,
              implies(s.cache[i][:state] == :e, s.cache[j][:state] == :i) &&
              implies(s.cache[i][:state] == :s, s.cache[j][:state] == :i || s.cache[j][:state] == :s))
    end
  end
end
```

17番（`examples/tlaplus/models/lock.rb:22`）。
元は、ブロックの中で lambda `lockcs` を作り、インスタンス0と1に2度ずつ使っている。

```ruby
invariant(:lock_inv) do |s|
  lockcs = ->(i) { s.worker[i].pc.eq(:cs) | s.worker[i].pc.eq(:l2) }
  (lockcs.(0) & lockcs.(1)).not_ & (lockcs.(0) | lockcs.(1)).implies(s.lock.eq(0))
end
```

展開すると、同じ式が2度ずつ現れる。

```ruby
invariant_ast(:lock_inv) do |s|
  !((s.worker[0].pc == :cs || s.worker[0].pc == :l2) && (s.worker[1].pc == :cs || s.worker[1].pc == :l2)) &&
    implies((s.worker[0].pc == :cs || s.worker[0].pc == :l2) || (s.worker[1].pc == :cs || s.worker[1].pc == :l2),
            s.lock == 0)
end
```

### E. インスタンスの数を固定して手で展開すれば書ける

7番（`examples/tlaplus/models/dining_philosophers_pcal.rb:57`）。
元は、フォークを共有する哲学者の組 `sharing` をRubyで求め、組ごとの条件を並べている。

```ruby
sharing = (1..np).to_a.combination(2).select do |p, q|
  !([left_fork.(p), right_fork.(p)] & [left_fork.(q), right_fork.(q)]).empty?
end
invariant(:exclusive_access) do |s|
  all(*sharing.map { |p, q| (s.philosopher[p - 1].pc.eq(:eat) & s.philosopher[q - 1].pc.eq(:eat)).not_ })
end
```

`np = 5` のときの5組を手で書く。
組を求める計算が仕様から消え、`np` を変えると不変条件を書き直すことになる。

```ruby
invariant_ast(:exclusive_access) do |s|
  !(s.philosopher[0].pc == :eat && s.philosopher[1].pc == :eat) &&
    !(s.philosopher[0].pc == :eat && s.philosopher[4].pc == :eat) &&
    !(s.philosopher[1].pc == :eat && s.philosopher[2].pc == :eat) &&
    !(s.philosopher[2].pc == :eat && s.philosopher[3].pc == :eat) &&
    !(s.philosopher[3].pc == :eat && s.philosopher[4].pc == :eat)
end
```

19番（`examples/tlaplus/models/peterson.rb:25`）。
元は、ラベルの集合への所属を調べる lambda `at` と、インスタンス0と1にわたる `map` を使っている。
添字の `i + 1` と `1 - i` は、Rubyが構築時に計算する。

```ruby
invariant(:inv) do |s|
  at = ->(i, *labels) { any(*labels.map { |l| s.worker[i].pc.eq(l) }) }
  flags = all(*[0, 1].map { |i| s.c[i + 1].eq(at.(i, :a2, :a3, :cs, :a4)) })
  waiting = all(*[0, 1].map { |i| at.(i, :cs, :a4).implies(s.turn.eq(i + 1) | at.(1 - i, :a0, :a1, :a2)) })
  exclusive = (at.(0, :cs, :a4) & at.(1, :cs, :a4)).not_
  flags & waiting & exclusive
end
```

2つのインスタンスについて、すべて展開する。

```ruby
invariant_ast(:inv) do |s|
  s.c[1] == (s.worker[0].pc == :a2 || s.worker[0].pc == :a3 || s.worker[0].pc == :cs || s.worker[0].pc == :a4) &&
    s.c[2] == (s.worker[1].pc == :a2 || s.worker[1].pc == :a3 || s.worker[1].pc == :cs || s.worker[1].pc == :a4) &&
    implies(s.worker[0].pc == :cs || s.worker[0].pc == :a4,
            s.turn == 1 || s.worker[1].pc == :a0 || s.worker[1].pc == :a1 || s.worker[1].pc == :a2) &&
    implies(s.worker[1].pc == :cs || s.worker[1].pc == :a4,
            s.turn == 2 || s.worker[0].pc == :a0 || s.worker[0].pc == :a1 || s.worker[0].pc == :a2) &&
    !((s.worker[0].pc == :cs || s.worker[0].pc == :a4) && (s.worker[1].pc == :cs || s.worker[1].pc == :a4))
end
```

20番（`examples/tlaplus/models/simple.rb:21`）。
元は、`n = 5` 個のインスタンスにわたる条件を `map` で並べている。

```ruby
invariant(:p_correct) do |s|
  all(*(0...n).map { |i| s.worker[i].done }).implies(any(*(0...n).map { |i| s.y[i].eq(1) }))
end
```

インスタンスの側は手で展開する。
`s.y` は Map なので、量化で書ける。

```ruby
invariant_ast(:p_correct) do |s|
  implies(s.worker[0].done && s.worker[1].done && s.worker[2].done && s.worker[3].done && s.worker[4].done,
          exists(index) { |i| s.y[i] == 1 })
end
```

21番（`examples/tlaplus/models/simple.rb:25`）。
元は20番と同じ形である。

```ruby
invariant(:inv) do |s|
  all(*(0...n).map { |i| (s.worker[i].pc.eq(:b) | s.worker[i].done).implies(s.x[i].eq(1)) }) &
    (any(*(0...n).map { |i| s.worker[i].done.not_ }) | any(*(0...n).map { |i| s.y[i].eq(1) }))
end
```

```ruby
invariant_ast(:inv) do |s|
  implies(s.worker[0].pc == :b || s.worker[0].done, s.x[0] == 1) &&
    implies(s.worker[1].pc == :b || s.worker[1].done, s.x[1] == 1) &&
    implies(s.worker[2].pc == :b || s.worker[2].done, s.x[2] == 1) &&
    implies(s.worker[3].pc == :b || s.worker[3].done, s.x[3] == 1) &&
    implies(s.worker[4].pc == :b || s.worker[4].done, s.x[4] == 1) &&
    (!s.worker[0].done || !s.worker[1].done || !s.worker[2].done || !s.worker[3].done || !s.worker[4].done ||
     exists(index) { |i| s.y[i] == 1 })
end
```

### F. 宣言を場合ごとに分ければ書ける

4番（`examples/crash/queue_worker.rb:49`）。
ワーカーの数 `workers` はモデルを作る関数の引数で、処理中のワーカーの数をRubyの繰り返しで足し合わせている。
テストは、`workers` を2と3にして呼んでいる。

```ruby
invariant(:no_message_lost) do |s|
  holding = Array.new(workers) { |i| ite(s.worker[i].holding, 1, 0) }.reduce(:+)
  (s.queue + holding + s.acked).eq(MESSAGES)
end
```

足す項の数がモデルごとに変わるので、1つの宣言では書けない。
インスタンスの数ごとに宣言を書き、外側の `case` で選ぶ。
`MESSAGES` は `constant :messages, MESSAGES` と宣言して参照する。
元は任意の数で動くが、書き直すと用意した数だけになる。

```ruby
case workers
when 2
  invariant_ast(:no_message_lost) do |s|
    s.queue + (ite(s.worker[0].holding, 1, 0) + ite(s.worker[1].holding, 1, 0)) + s.acked == s.messages
  end
when 3
  invariant_ast(:no_message_lost) do |s|
    s.queue + (ite(s.worker[0].holding, 1, 0) + ite(s.worker[1].holding, 1, 0) +
               ite(s.worker[2].holding, 1, 0)) + s.acked == s.messages
  end
else
  raise ArgumentError, "workers は 2 か 3 にします"
end
```

31番（`test/models.rb:84`）。
テスト用のモデルを作る関数が、式を組み立てるブロックを呼び出し側から受け取る。
`test/check_test.rb` が、式を8通りに差し替えて、打ち切りの境界を調べるのに使っている。

```ruby
def big(&invariant)
  Fmspec.define(:big) do
    state :big, int(0..Fmspec::I64_MAX), initial: Fmspec::I64_MAX
    invariant(:p) { |s| invariant.call(s.big) }
  end
end
```

式が宣言の場所になく、呼び出しごとに違うので、この形のままでは書けない。
式ではなく宣言を渡す形にすれば書ける。
状態の宣言は関数に残り、重複するのは宣言の1行だけである。

```ruby
def big(&declare)
  Fmspec.define(:big) do
    state :big, int(0..Fmspec::I64_MAX), initial: Fmspec::I64_MAX
    instance_eval(&declare)
  end
end

big { invariant_ast(:p) { |s| ite(false, s.big + 1 > 0, true) } }
big { invariant_ast(:p) { |s| false && s.big + 1 > 0 } }
```

v0 は、宣言のブロックが `Fmspec.define` のブロックと同じファイルにあることを求める。
そのため、関数は呼び出すテストと同じファイルに置く。
