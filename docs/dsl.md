# 仕様記述DSL

Rubyで状態遷移の仕様を書き、モデル検査を行うためのAPIを説明する。
設計の背景は[設計仕様書](ruby_model_checker_spec.md)§4にある。
DSLが生成するIRの形式と、検査の意味は [ir.md](ir.md) にある。

## 仕様の定義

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
end

Tickets.check(max_states: 10_000).verified? # => true
```

`Fmspec.define` はブロックを一度だけ実行して型付きIRを組み立て、`Fmspec::Model` を返す。
検査のときにRubyのコードが呼ばれることはない。

`Fmspec.define` のブロックは普通のRubyとして実行するが、その中の `invariant`、`guard`、`update` などに渡すブロックは実行しない。
これらのブロックを**式ブロック**と呼ぶ。
`Fmspec.define` は、ブロックのあるソースファイルをPrismで解析し、式ブロックの構文木を仕様の式（IRの式）に変換する。
式ブロックの中のRubyの演算子とメソッドは、仕様の式の演算を表す。
`s.sold + quantity` は、状態変数 `sold` と公開引数 `quantity` の和の式になる。
組み立ての最後に、検証済みの中核が、構文木と作った式が対応することを確かめる（「構文木とIRの対応の検査」）。

`action` のブロックは、Rubyとして実行する。
ブロックが受け取る状態 `s` と公開引数（例の `quantity`）は値を持たない名前で、式ブロックの中でだけ式として参照できる。
式ブロックの外で式に使うと（`x = s.sold + 1` や `if quantity == 1`）、`Fmspec::BuildError` になる。
式に名前を付けて使い回したいときは、`x = s.sold + 1` と書かずに、操作の中では `x = expr { s.sold + 1 }`（「名前付きの式」）、仕様全体では `define`（「式の定義」）を使う。
エラーのメッセージも、この2つを案内する。

```ruby
action :purchase, quantity: 1..2 do |s, quantity|
  total = expr { s.sold + quantity }       # 名前を付けた式。guard と update の両方で使える
  guard { total <= const(:CAPACITY) }
  update(:sold) { total }
end
```

`require "fmspec/dsl"` だけなら、native extensionを読み込まずに、仕様の定義とIRの生成（`Model#to_ir`）までを行える。
ただし、式ブロックを含む仕様は、組み立てのときに中核で構文木との対応を確かめるので、そのときに native extension を読み込む。
拡張がなければ、組み立ては `LoadError` になる。

## 型

| 書き方 | 型 | Rubyの値 |
|---|---|---|
| `int(0..4)`、または整数の範囲 `0..4` | 有界の整数 | Integer |
| `bool` | 真偽値 | `true`、`false` |
| `enum(:result, :success, :forbidden)` | 列挙型。ラベルはSymbolで書く | Symbol |
| `tuple(int(0..2), bool)` | 組 | Array |
| `record(x: int(0..2), y: int(0..2))` | フィールド名の付いた組 | Hash（キーはSymbol） |
| `option(user)` | 値がないこと（`nil`）を含む型 | `nil`、または値 |
| `set_of(item)` | 有限集合 | Set、またはArray |
| `map_of(item, int(0..3))` | 有限写像 | Hash |
| `list_of(int(0..3), max: 4)` | 長さに上限のある列 | Array |

`enum` は列挙型を宣言して、その型を返す。
同じ名前とラベルで繰り返し呼ぶと、同じ型を返す。

`set_of` の要素と `map_of` のキーの型は、値の数が4096以下で、`set_of`、`map_of`、`list_of` を含まない型に限る。
型の意味、値の正規順、上限は [ir.md](ir.md) にある。

状態変数の初期値と定数の値は、表のRubyの値で書く。

```ruby
state :basket, set_of(item), initial: Set[]
state :holder, option(user), initial: nil
state :pos, record(x: int(0..2), y: int(0..2)), initial: { x: 0, y: 0 }
```

式ブロックの中の値の書き方は、「式」の「リテラル」にある。

## 状態変数と定数

```ruby
state :sold, int(0..4), initial: 0
constant :CAPACITY, 3
constant :MENU, set_of(item), Set[:apple, :bread]
```

定数は、式ブロックの中で `const(:名前)` で参照する。
定数の名前は、`:CAPACITY` のように大文字で書くことを勧める（小文字でも書ける）。
状態変数の名前（小文字）と見分けやすく、モデルの中で値が変わらないことも名前からわかる。
`s.名前` と、遷移契約の `t.名前` は状態変数だけを指し、定数の名前を書くと `Fmspec::BuildError` になる。
参照の書き方を1つにして、`s.` と書いた名前が状態を指すことを、宣言を見なくてもわかるようにするためである。
状態変数、定数、`ghost`、プロセスの `local` の名前は、式ブロックで `s.名前` と書けるもの（`s.名前` が引数のないメソッド呼び出し1つになるもの）にする。
`:"job[0].pc"` や `:"a.b"` のような名前は、宣言のときに `Fmspec::BuildError` になる（このような名前は、プロセスと移行の展開が作る状態変数に使う）。
複合型の定数は、型を添えて `constant(名前, 型, 値)` と書く。
IRでは、定数の参照は名前による参照（`{"const": "CAPACITY"}`）になる。

### 定数を変えた検査

`constant` は定数の値をRubyの値で返す。
状態の型やプロセスの数を、定数で決められる。

```ruby
Tickets = Fmspec.define(:tickets) do
  capacity = constant :CAPACITY, 3
  state :sold, int(0..capacity + 1), initial: 0
  # ...
end

Tickets.with(CAPACITY: 4).check.verified?
Tickets.sweep(CAPACITY: 2..4).each { |values, result| puts "#{values} #{result.status}" }
Tickets.sweep(CAPACITY: [2, 4]) { |model| model.check(deadlock: true) }
```

| メソッド | 内容 |
|---|---|
| `Model#with(名前: 値, ...)` | `Fmspec.define` のブロックを、定数の値を上書きして実行し直し、新しいモデルを返す。これまでの上書きに重ねる |
| `Model#overrides` | 上書きした定数の値（Symbol から値への Hash） |
| `Model#sweep(名前: 候補, ...)` | 候補（範囲か配列）の直積の組み合わせごとに `with` で作り直して検査し、組み合わせと結果の対の配列を返す。ブロックを渡すと、作り直したモデルを受け取り、その戻り値を結果にする。既定は `check` |

上書きの値は、宣言した定数の型に合わなければならない。
宣言していない定数の上書きは `Fmspec::BuildError` になる。
定数の参照は名前による参照なので、作り直したモデルの式は、そのモデルで宣言した値で評価される。
`Fmspec.compose` で合成した仕様は作り直せない。合成する前の仕様を `with` で作り直してから合成する。

組み合わせごとにIRが違うので、`model_digest` も違う。
ある値のモデルの証明書やトレースを別の値のモデルに渡すと、判定ゲートは拒否する。
各結果は、その値のモデルについての判定であり、定数のほかの値については何も主張しない。

初期値の候補を `initial_in:` に並べると、状態変数ごとの候補の組み合わせがすべて初期状態になる。
候補は値の配列か範囲で書く。
`bool`、`int`、`enum` の型を書くと、その型の値すべてが候補になる。
`initially` は、状態を受け取ってBoolの式を返す式ブロックを受け取る。
組み合わせのうち、この式が真になるものだけが初期状態として残る。
`initially` は1つだけ書ける。

```ruby
color = enum(:color, :red, :green)
state :a, color, initial_in: color
state :b, color, initial_in: color
state :n, int(0..2), initial_in: 0..1
initially { |s| s.a != s.b }
```

この例の初期状態は、`a` と `b` の色が異なり、`n` が 0 か 1 の4つである。
検査はすべての初期状態から探索し、トレースの `initial` に開始状態を記録する。

`ghost :charges, int(0..2), initial: 0` は、履歴を記録するための補助状態（Ghost State）を宣言する。
モデル検査では `state` と同じで、`Model#ghosts` で名前を取り出せる。
使い方は [rails.md](rails.md) にある。

## 操作

```ruby
action :purchase, quantity: 1..2 do |s, quantity|
  guard { s.sold + quantity <= const(:CAPACITY) }
  update(:sold) { s.sold + quantity }
end
```

キーワード引数は**公開引数**で、値はそのドメイン（型、または整数の範囲）である。
ブロックは、状態と各公開引数を、値を持たない名前として受け取る。
ブロックの中で、次のメソッドで操作を書く。

| メソッド | 意味 |
|---|---|
| `guard { 式 }` | 遷移の有効性。複数書くと、すべてが真のときに有効になる。省略すれば常に有効 |
| `update(:名前) { 式 }` | 状態更新。同時代入で、式は遷移前の状態で評価する。書かなかった変数は維持する。1つの状態変数には1つだけ書ける |
| `unchanged` | 状態を変えないことの明示 |
| `名前 = choose(型)` | 内部選択。型の代わりに `domain { 式 }` を渡すと、その式（SetかList）の要素から選ぶ |
| `returns(型) { 式 }` | 出力。型は省略でき、省略すると式から決まる（整数は範囲なし）。出力の型は bool、整数、列挙型に限る |
| `名前 = expr { 式 }` | 名前付きの式（「名前付きの式」） |
| `ensures(:名前) { \|t, out\| 式 }` | 遷移契約。この操作のすべての有効な遷移で成り立つべき事後条件 |
| `preserves :名前, ...` | 指定した状態変数がこの操作で変わらない、という遷移契約 |
| `modifies :名前, ...` | 次の値を式ではなく条件で決める状態変数（「次の値を条件で書く」） |
| `such_that { \|t\| 式 }` | `modifies` の状態変数の次の値が満たす条件（「次の値を条件で書く」） |

ブロックを受け取るメソッド（`guard`、`update`、`returns`、`expr`、`ensures`、`choose` の `domain`）のブロックは式ブロックで、本体は式1つである。
`ensures` 以外のブロックは引数を取らず、操作のブロックの引数（状態と公開引数）と、内部選択と expr の名前を、そのままの名前で参照する。

- 式ブロックを受け取るメソッドは、操作のブロックに直接書く。ほかのブロックの中や、別のメソッドからは呼べない（`update` と `returns` は、「受理と拒否」の `on_accept` と `on_reject` の中にも書ける）。
- 内部選択は、`allowed = choose(bool)` のように、操作のブロックの直下の文で局所変数に一度だけ代入して参照する。代入先の局所変数の名前が、内部選択の名前になる。
  `choose` は、呼び出しの位置の構文木の節点から代入の文を探す。そのため、Ruby を Prism のパーサーで動かしている必要がある（Ruby 3.4 以降の既定。`--parser=parse.y` では拒否する）。
- `update` の引数は、更新する状態変数の名前のシンボルリテラル1つである。
- 操作のブロックの中で、ブロックの引数に代入すると拒否する。

ドメインに `domain { |s, 前の引数...| 式 }` を書くと、引数は式（SetかList）の要素から選ばれる（**動的ドメイン**）。
`domain` のブロックは、状態と、それより前の公開引数を受け取る。
引数の型は、要素の型になる。

```ruby
action :seat, u: domain { |s| s.waiting } do |s, u|
  guard { s.seated.size < 2 }
  update(:waiting) { s.waiting.delete(u) }
  update(:seated) { s.seated.push(u) }
end

action :swap, out: domain { |s| s.seated }, inn: domain { |s, out| s.waiting.delete(out) } do |s, out, inn|
  # ...
end
```

内部選択は、同じ公開入力に対する複数の許容結果を表す。
次の操作は、同じ `id` に対して `success` と `forbidden` のどちらも返しうる。
出力の式が列挙型のラベルだけでできているときは、`returns` に型を書く（ラベルだけでは型が決まらない）。

```ruby
result = enum(:result, :success, :forbidden)

action :request, id: 7..7 do |_s, _id|
  allowed = choose(bool)
  returns(result) { allowed ? :success : :forbidden }
  ensures(:succeeds) { |_t, out| out == :success }
end
```

内部選択のドメインは、`i = choose(domain { s.unchecked })` のように `domain` のブロックで書ける。
このブロックは `guard` と同じく引数を取らず、それより前の内部選択も参照できる。

遷移契約のブロックは、遷移後の状態と、出力を宣言した操作なら出力を引数に取る。
遷移前の状態、公開引数、内部選択は、`guard` と同じく操作のブロックの名前で参照する。

```ruby
action :purchase, quantity: 1..2 do |s, quantity|
  guard { s.sold + quantity <= const(:CAPACITY) }
  update(:sold) { s.sold + quantity }
  returns { true }
  ensures(:sold_grows) { |t, ok| ok && t.sold == s.sold + quantity }
end
```

- 遷移後の状態は `t.名前` で状態変数を参照する。定数は `const(:名前)` で参照する。遷移後の状態から、プロセスの状態は参照できない。
- ブロックの引数の名前は、操作のブロックの引数や内部選択の局所変数と重ねられない。

### 名前付きの式

操作の中の式に名前を付けるには、`expr` を使う。
`名前 = expr { 式 }` を操作のブロックの文として書くと、後に書く式ブロックの中で、その名前を式として参照できる。
参照は、名前を expr の式に置き換えた式を表す。
expr の式は参照した位置で変換するので、型は参照した位置で決まる（`c ? :a : :b` のような、相手から型が決まる式も書ける）。

```ruby
action :purchase, quantity: 1..2 do |s, quantity|
  extra = choose(int(0..1))
  total = expr { s.sold + quantity }
  more = expr { total + extra }
  guard { more <= const(:CAPACITY) }
  update(:sold) { more }
end
```

- 操作のブロック（プロセスでは `step`、`on_crash`、移行では `advance` のブロック）に直接書く。`on_accept` と `on_reject` の中には書けない。
- expr の式は、操作のブロックの引数、内部選択の局所変数、構築時の値と、それより前の expr を参照できる。自分の名前は参照できない。
- expr の式には、ブロック（量化や繰り返し）を書けない。
- expr の名前には一度だけ代入する。式ブロックの中のブロックの引数は、expr の名前と重ねられない。
- `expr` は `nil` を返す。expr の名前は、式ブロックの中だけで参照できる。
- 以前の `let` は `expr` に改めた。`let` を書くと、`expr` で書くことを案内するエラーにする。

式ブロックの本体の中の `名前 = 式`（「本体の途中の値」）も、名前を式に置き換える。
違いは、名前を使える範囲と、式を `{ }` で包むかどうかである。
`名前 = expr { 式 }` は操作のブロックに書き、その操作のすべての式ブロックで使える。操作のブロックは Ruby として実行されるので、式は `{ }` で包んで、実行させずに渡す。
`名前 = 式` は式ブロックの本体に書き、その式ブロックの中だけで使える。

### 受理と拒否

無効なguardは「実装が拒否すること」の仕様にならない。
拒否を検査する場合は、拒否も有効な遷移として書く。
`accept_if` は業務上の受理条件を宣言し、`on_accept` と `on_reject` が受理と拒否それぞれの更新と出力を書く。

```ruby
result = enum(:result, :success, :forbidden)

action :cancel, user: 0..1 do |s, user|
  accept_if { s.owner == user && s.order == :open }
  on_accept do
    update(:order) { :cancelled }
    returns(result) { :success }
  end
  on_reject do
    unchanged
    returns(result) { :forbidden }
  end
end
```

この操作は1つの操作としてIRになる。
`order` の更新は `受理条件 ? :cancelled : order`、出力は `受理条件 ? :success : :forbidden` と同じ式である。
`guard` と違い、受理条件が偽でも遷移は有効で、状態と出力が検査の対象になる。

- `accept_if` は1つだけ書ける。`on_accept` と `on_reject` は、`accept_if` の後に書く。
- `on_accept` と `on_reject` の中に書けるのは、`update`、`returns`、`unchanged` である。
- 出力は、`on_accept` と `on_reject` の両方に書く。

### 次の値を条件で書く

`update` は次の値を計算する式で、操作を参照実装として書く。
`modifies` と `such_that` を使うと、次の値を式ではなく条件で書ける。
操作を、実装が満たすべき契約として書くための書き方である（設計は [action_contracts.md](plans/action_contracts.md)）。

```ruby
action :issue do |s|
  guard { s.last < 9 }
  modifies :last
  such_that { |t| t.last > s.last }
end
```

`modifies` に挙げた状態変数の次の値は、`such_that` を満たす型のどの値にもなりうる。
上の操作は、`last` を今より大きいどれかの値にする遷移の集まりである。
適合性検査では、実装は条件を満たすどの値を選んでもよく、満たさない値を選べば適合しない。

- `such_that` のブロックは、遷移後の状態だけを受け取る。遷移前の状態、公開引数、内部選択は、`guard` と同じく操作のブロックの名前で参照する。
- 遷移後の状態の、`update` で更新する状態変数の値は、その更新式の値である。更新式の評価が失敗すれば、guard の評価の失敗になる。
- `such_that` は、`guard` のブロックがすべて真のときだけ評価する。
- `modifies` に挙げた状態変数には、`update` と `preserves` を書けない。型は、値をたどれる型（Set、Map、List を含まず、値が4096個以下）に限る。
- `such_that` は1つだけ書け、`modifies` が必要である。`modifies` だけを書くと、次の値は型のどの値にもなりうる。
- `modifies` と `such_that` は、`action` の中でだけ使える（プロセスのステップと移行の `advance` では使えない）。`on_accept` と `on_reject` の中には書けない。

仕様は、基本のIRに次のように展開する。

- `modifies :last` は、型の値から選ぶ内部選択 `last'` と、その値への `last` の更新になる。
- `such_that` の式は、遷移契約 `操作_such_that`（上の例では `issue_such_that`）になる。中核は、構文木とIRの対応を確かめ、検査ではすべての遷移でこの遷移契約が成り立つことを確かめる。
- guard には、遷移後の状態の参照を更新式に置き換えた条件を加える。guard のブロックがあれば `all[implies(guard, 条件), guard]` の形にする。

`guard` と違い、条件を満たす値が1つもないことは仕様の誤りである。
到達できる状態で、`guard` のブロックを満たす引数と内部選択に対して、どの値も `such_that` を満たさなければ、その契約は**実現できない**。
`guard` に書いた条件なら、その遷移は何も言わずに探索から消える。
`Model#realizability` が、`such_that` のある操作ごとに、実現できるかを調べる。

```ruby
Ids.realizability[:issue].status # => :realizable
```

| 状態 | 意味 |
|---|---|
| `:realizable` | どの到達できる状態でも、条件を満たす値がある。判定ゲートが検査した結果である |
| `:unrealizable` | 条件を満たす値のない状況に到達できる。`trace` の最後のステップ `操作.unrealized` の引数と内部選択が、その入力である |
| `:unknown` | 上限で判定できなかった |
| `:error` | 調べる途中で評価が失敗した |

検査は `reachable` と同じく、別のモデルで行う。
そのモデルは、状態変数 `操作.unrealized` と、条件を満たす値がない状況でだけ有効になる操作 `操作.unrealized` を加えたもので、`操作.unrealized` に到達できるかを調べる。
`audit` は、実現できない契約を `:failure` として報告する。

仕様書§12.1の `requires` は未実装である。

## 不変条件と終端条件

```ruby
invariant(:capacity_respected) { |s| s.sold <= const(:CAPACITY) }
terminal { |s| s.sold == const(:CAPACITY) }
```

`invariant` と `terminal` のブロックは、状態を受け取ってBoolの式を返す式ブロックである。
`terminal` は1つだけ書ける。
`terminal` が真になる状態は、有効な遷移がなくてもデッドロックとみなさない。


## 到達できることの検査

`reachable` は、述語が真になる状態に到達できるかを検査する宣言である。
不変条件は「悪いことが起きない」という主張なので、guard が強すぎて操作や状態に一度も至らなくても `:verified` になる。
`reachable` は、検証が空虚になっていないかを確かめるのに使う。

```ruby
Shop = Fmspec.define(:shop) do
  # ...
  reachable(:stock_exhausted) { |s| s.stock == 0 }
  reachable(:paid_then_cancelled) { |s| s.paid && s.cancelled }
end

Shop.check.verified?                       # 安全性の判定。reachable には左右されない
Shop.reachability[:stock_exhausted].status # => :reached
```

ブロックは `invariant` と同じ、状態を受け取って Bool の式を返す式ブロックである。
`Model#reachability(names = nil, **オプション)` が、宣言の名前から `Fmspec::Reachability` への Hash を返す。
`names` で対象を選べ、オプションは `check` の `max_states:`、`max_depth:`、`max_time_ms:` などと同じである。

| 状態 | 意味 | 証拠 |
|---|---|---|
| `:reached` | 到達できる | `trace`：最短のトレース。判定ゲートが再生して確かめる |
| `:unreachable` | 到達できる状態のどれでも偽 | 探索が完走し、証明書を判定ゲートが検査した |
| `:unknown` | 上限で打ち切った（`reason` に理由） | なし |
| `:error` | 到達する途中で操作か述語の評価が失敗した | `trace` |

「p に到達できない」は「不変条件 ¬p が成り立つ」と同じなので、`reachable` は IR では不変条件 `reachable.名前`（式は `{"not": [p]}`）に還元する。
この不変条件は、`check`、`simulate`、適合性検査のモデルには入れず、`reachability` が使う別のモデルにだけ入れる。
構文木とIRの対応は、`invariant` と同じ検査で確かめる（記録の `kind` は `reachable`）。
`reachability` は述語ごとに探索するので、述語の数だけ探索の時間がかかる。

`Model#dead_actions(actions: nil, max_states: nil, max_time_ms: nil)` は、到達できるどの状態でも有効な遷移がない操作（一度も実行できない操作）の名前の配列を返す。
guard が強すぎて、その操作に関する不変条件が一度も試されないまま `:verified` になっていないかを確かめる。
到達可能な状態と遷移のグラフを数えた、探索器の報告であり、判定ゲートが検査した値ではない。
探索が上限で終わらなかったときは、`nil` を返す。
`process` のクラッシュの操作は、`max_crashes:` などの仮定によっては、実行できないことが正しい場合がある。

`Model#vacuity(**オプション)` は、含意の不変条件の前提に到達できるかを調べる。
`invariant(:refund_after_payment) { |s| implies(s.refunded, s.paid) }` は、`s.refunded` が真になる状態に到達しなければ、`s.paid` を一度も確かめずに成り立つ。
不変条件の式のいちばん外側が `implies` か、`implies` を `&&` でつないだものなら、その前提ごとに、`reachable` と同じ方法で到達できるかを調べる。
結果は、名前から `Fmspec::Reachability` への Hash である。
名前は、いちばん外側が `implies` なら不変条件の名前、`&&` でつないだものなら `不変条件の名前[位置]`（位置は1から数える）である。
量化や `||` の内側にある `implies` は対象にしない。
オプションは `reachability` と同じである。

### まとめて調べる（audit）

`Model#audit` は、`check`、`dead_actions`、`reachability`、`vacuity`、`realizability`、`liveness` を一度に実行し、所見を重さ別にまとめた `Audit` を返す。
モデルを書いた直後に、仕様が空洞になっていないかを確かめるのに使う。

```ruby
audit = Checkout.audit
puts audit
# audit: failures found
# failures (1)
#   - reachable paid cannot be reached
# suspicious (1)
#   - action refund is never enabled in any reachable state
# info (2)
#   - 4 reachable state(s) visited
#   - 1 initial state(s)
```

| 重さ | 内容 |
|---|---|
| `:failure` | 不変条件や遷移契約の違反、評価エラー、`reachable` に到達できない、実現できない契約（`such_that`）、`leads_to` の反例 |
| `:suspicious` | 実行できない操作、前提に到達できない含意の不変条件、上限で打ち切られた探索（`check` と `dead_actions`、`reachable`、`leads_to` の判定できなかったもの） |
| `:info` | 到達できる状態の数、初期状態の数 |

- `audit.ok?` は、`:failure` がないこと。`audit(strict: true)` なら、`:suspicious` もないこと。CI では `assert audit.ok?` と書ける。
- `audit.failures`、`audit.suspiciouss`、`audit.infos` で、重さごとの所見（`severity`、`kind`、`subject`、`message`）を読める。`to_h` は機械向けの形である。
- `max_states:`、`max_time_ms:`、`max_eval_depth:`、`max_eval_calls:` はすべての検査に渡す。`deadlock: true` のような `check` の条件は、そのまま書ける。
- `ok?` は仕様の正しさの保証ではない。空洞の兆候が見つからなかった、という報告である。`dead_actions`、`leads_to` は、探索器の報告であり、判定ゲートが検査した値ではない。

## 式

式ブロックは、次の宣言に渡すブロックである。
ブロックの本体は式1つで、その型は宣言で決まる。
式の前には、途中の値に名前を付ける代入を書ける（「本体の途中の値」）。

| 宣言 | ブロックの引数 | 式の型 |
|---|---|---|
| `invariant(:名前)`、`terminal`、`initially` | 状態 `\|s\|` | Bool |
| `define(:名前)` | 定義の引数 `\|a, b\|` | 呼び出した位置で決まる |
| `function(:名前, 引数: 型, ..., returns: 型)` | 関数の引数 `\|a, b\|` | `returns` の型。本体は `decreases(減少量) { 式 }`（自分自身を呼ばない関数では式だけ） |
| 公開引数の `domain` | 状態と、それより前の公開引数 `\|s, a\|` | SetかList |
| `guard`、`accept_if`、`goto(:行き先)` | なし | Bool |
| `update(:状態変数)` | なし | 状態変数の型 |
| `returns(型)` | なし | 型。省略すると式から決まる |
| `expr` | なし | 参照した位置で決まる |
| 内部選択の `domain` | なし | SetかList |
| `ensures(:名前)` | 遷移後の状態と出力 `\|t, out\|` | Bool |
| `holds`、`trigger`、`response` | 状態 `\|s\|` | Bool |
| `map(:状態変数)` | 具体モデルの状態 `\|s\|` | 抽象モデルの状態変数の型 |

引数のない式ブロックは操作のブロックの中に書き、操作のブロックの引数、内部選択、expr の名前を参照する（「操作」）。
状態を受け取るブロックの引数名は任意である。

### 本体の途中の値

式ブロックの本体には、最後の式の前に `名前 = 式` の代入を書ける。
後の文では、その名前を式として参照できる。
参照は、名前を右辺の式に置き換えた式を表す。

```ruby
invariant(:fits) do |s|
  total = s.queue.size + s.pending
  total <= const(:CAPACITY)
end

ensures(:grows) do |t|
  after = t.count
  after > s.count
end
```

- 書けるのは、式ブロックの本体の直下と、関数の本体（`decreases` のブロックの中か、減少量を省いた本体）の直下である。量化などの内側のブロックの中と、`define`（「式の定義」）と `expr` の本体には書けない。`expr` の途中の値は、別の `expr` に分けて名前を付ける。
- 右辺は、代入を書いた位置で見える名前（ブロックの引数、定義の引数、操作の外側の名前、定数、構築時の値、それより前の代入の名前）を参照できる。自分の名前と、後で代入する名前は参照できない。
- 右辺には、ブロック（量化や繰り返し）を書けない。
- 名前には一度だけ代入する。ブロックの引数、外側の名前、定義や関数の名前と同じ名前には代入できない。式ブロックの外側のローカル変数と同じ名前に代入すると、Ruby では外側の変数への代入になるので、拒否する。
- 最後の文は、代入ではなく式にする。

### 書ける式

| 書き方 | 意味 |
|---|---|
| 整数リテラル、`true`、`false` | 値。整数は符号付き64ビットの範囲内 |
| `s.名前` | 状態変数 |
| `const(:名前)` | 定数 |
| `(式)` | 内側の式 |
| `a + b`、`a - b`、`a * b`、`-a` | 整数の演算。64ビット整数に収まらなければ評価エラー |
| `a / b`、`a % b` | 切り下げ除算と、その剰余（Rubyの整数と同じ）。`b` が0なら評価エラー |
| `a < b`、`a <= b`、`a > b`、`a >= b` | 整数の比較 |
| `a == b`、`a != b` | 同じ型どうしの等価性 |
| `a && b`、`a \|\| b`、`!a` | 論理積、論理和、否定。左から評価し、結果が決まれば右を評価しない |
| `implies(a, b)` | 含意。`a` が偽なら `b` を評価しない |
| `all(a, b, c, ...)`、`any(a, b, c, ...)` | 3個以上の式の論理積と論理和。左から評価し、結果が決まれば残りを評価しない。2個は `&&` と `\|\|` で、1個は式そのもので書く |
| `if 条件 then x elsif 条件 then y else z end`、`条件 ? x : y` | 条件式。条件に続いて、選ばれた枝だけを評価する。`else` は必ず書き、枝は式1つにする |
| `min(a, b)`、`max(a, b)` | 整数の小さいほう、大きいほう。`min(s.n + 1, 2)` は2で飽和する増分になる |
| `some(x)` | 値 `x` を持つOption |
| `x[k]` など、複合型のメソッド | 「複合型の式」 |
| `forall(範囲) { \|x\| 式 }`、`exists(範囲) { \|x\| 式 }` | 量化（「量化」） |
| `名前(x, ...)` | `define` で定義した式（「式の定義」）か、関数の呼び出し（「関数」） |
| `s.プロセス[番号].名前`、`s.プロセス.all? { \|w, i\| 式 }`、`any?`、`count` | プロセスのインスタンスの状態（「並行するプロセス」） |
| `s.移行.phase`、`s.移行.during(:段階, ...)`、`s.移行.reached(:段階)` | 移行の段階（「移行」） |

次の不変条件は、状態変数をEnumのラベルや定数と比べる。

```ruby
invariant(:closed_is_empty) { |s| s.status != :closed || s.pending == s.empty }
```

### 複合型の式

複合型の値の式は、RubyのArray、Hash、Setに似たメソッドを持つ。
どのメソッドも新しい値の式を返し、元の値を変えない。
`s.queue.push(x)` は、`x` を末尾に加えた列の式であり、`update(:queue) { s.queue.push(x) }` で状態を更新する。

| 型 | 書き方 | 意味 |
|---|---|---|
| tuple | `t[0]` | 要素。位置は整数リテラル |
| record | `r[:x]` | フィールド。名前はシンボルリテラル |
| option | `o.some?`、`o.none?`、`o.unwrap` | 値の有無と、値。値がなければ `unwrap` は評価エラー |
| set_of | `c.include?(x)`、`c.add(x)`、`c.delete(x)` | 要素か、要素を加えたSet、除いたSet |
| set_of | `a.union(b)`、`a.intersection(b)`、`a.difference(b)`、`a.subset?(b)` | 和、共通部分、差、部分集合 |
| map_of | `m[k]`、`m.key?(k)`、`m.put(k, v)`、`m.delete(k)`、`m.keys` | キーの値、キーの有無、キーに値を置いたMap、キーを除いたMap、キーのSet。キーがなければ `m[k]` は評価エラー |
| list_of | `l[i]`、`l.first`、`l.last` | 要素。範囲外や空なら評価エラー |
| list_of | `l.include?(x)` | 要素か |
| list_of | `l.push(x)`、`l.pop`、`l.shift` | 末尾に加えたList、末尾、先頭を除いたList。満杯や空なら評価エラー |
| 共通 | `c.size`、`c.empty?` | 要素の数（map_of ではキーの数）と、空か |

Setの要素、Mapのキーと値、Listの要素に、型に属さない値を置くと評価エラーになる。
`include?` と `key?` は、型に属さない値には偽を返す。
集合の演算は、演算子（`+`、`|`、`&`、`-`、`<=`）ではなく、メソッドの名前で書く。
要素にわたる条件は、`c.all? { ... }` ではなく `forall(c) { ... }` と `exists(c) { ... }` で書く（「量化」）。

```ruby
item = enum(:item, :apple, :bread, :milk)
state :items, set_of(item), initial: Set[]

action :add, x: item do |s, x|
  guard { s.items.size < 2 && !s.items.include?(x) }
  update(:items) { s.items.add(x) }
end

invariant(:small) { |s| s.items.size <= 2 }
invariant(:no_milk_alone) { |s| implies(s.items.include?(:milk), s.items.size == 1 || exists(s.items) { |y| y != :milk }) }
```

### リテラル

整数、`true`、`false` のほかの値は、次のリテラルで書く。

- Enumのラベルは、シンボルリテラル（`:red`）で書く。
- TupleとListの値は、配列リテラル（`[1, true]`、`[s.n - 1, 0]`）で書く。Listの要素の数は、型の上限以下にする。
- Recordの値は、Hashリテラル（`{ x: 1, tag: :red }`）で書く。型のフィールドをすべて、1度ずつ書く（書く順は問わない）。
- Mapの値は、Hashリテラル（`{ red: 1, green: 2 }`、`{ 0 => true, s.c => false }`）で書く。同じキーを2度書くと、後に書いた値になる。
- Setの値は、`Set[a, ...]` で書く。
- 値のないOptionは `nil` で書き、値のあるOptionは `some(値)` で書く。`some(:alice)` や `some([1, :red])` のように、`some` の引数にもリテラルを書ける。

これらのリテラルは、それだけでは型が決まらないので、相手から型が決まる場所にだけ書ける。
配列リテラルがTupleとListのどちらの値か、HashリテラルがRecordとMapのどちらの値かも、相手の型で決まる。
相手から型が決まる場所は、`==` と `!=` のオペランド（もう一方が式のとき）、`update` の更新式、型を書いた `returns`、Mapの添字、`include?`、`add`、`push`、`put` などの引数、もう一方が式の条件式の枝である。
条件式の両方の枝がリテラルの場合は、その条件式全体の相手から型が決まる（`(c ? :red : :green) == s.light` など）。
型の決まらない場所に書くと、`Fmspec::BuildError` になる。
型をRubyの値で書く `型.value(値)` は使えない。

```ruby
status = enum(:status, :open, :closed)
state :status, status, initial: :open
state :pos, record(x: int(0..2), y: int(0..2)), initial: { x: 0, y: 0 }
state :pair, tuple(int(0..2), bool), initial: [0, false]

action :step_right do |s|
  guard { s.pos[:x] < 2 && s.status == :open }
  update(:pos) { { x: s.pos[:x] + 1, y: s.pos[:y] } }
end

action :flip do |s|
  update(:pair) { s.pair[1] ? [0, false] : [1, true] }
end
```

### 量化

`forall(範囲) { |x| 式 }` は、範囲のすべての値で式が真であること、`exists` は、どれかの値で真であることを表す。
範囲には、型か、Set、Map（キー）、Listの式を書く。
型は、Enumの名前のシンボル（`forall(:node)`）、`bool`、`int(下限..上限)`（`int(下限...終わり)`）、`option(型)` で書き、その型のすべての値をたどる。

- `int` の範囲は、両端を含む `..` か、終わりを含まない `...` で書く。両端には整数リテラル、プロセスのブロックの引数、整数の構築時の値を書ける。`forall(int(0..n - 1))` のような式は書けないので、`int(0...n)` と書く。
- 範囲は、書いた両端が64ビット整数に収まり、空でないものに限る。`...` は、終わりから1を引いた範囲になる。状態変数の型などの `int(...)` も同じ順に確かめるので、`int(0...(2**63))` は拒否する。
- `option` の中には、Enumの名前、`bool`、`int` を書ける。
- 型を入れたローカル変数（`color = enum(...)` の `color`）は範囲に書けない。Enumの名前のシンボルで書く。

```ruby
node = enum(:node, :n1, :n2)
state :cache, map_of(node, enum(:line, :invalid, :shared, :exclusive)), initial: { n1: :invalid, n2: :invalid }

invariant(:coherence) do |s|
  forall(:node) do |i|
    forall(:node) { |j| implies(i != j && s.cache[i] == :exclusive, s.cache[j] == :invalid) }
  end
end
```

量化の束縛変数の名前は、外側の名前（状態、引数、内部選択、expr、外側の束縛変数）と重ねられない。

### 構築時の値

外側のRubyの値を式に使うには、`constant` で宣言して `const(:名前)` で参照する。
定数はIRで名前の参照になるので、`Model#with` で作り直したモデルでは、そのモデルで宣言された値で評価される。

式ブロックの外のローカル変数とRubyの定数（`MESSAGES` のように名前だけで書いたもの）も、値が整数、シンボル、`true`、`false`、`nil` か、`nil` 以外のそれらを要素とするSetか、キーがシンボルで値がそれら（Setを除く）のHashなら参照できる。
`nil` は値のないOptionに、HashはRecordの値になる。
構築時の値のHashは、Mapの値には使えない。Mapの値は、式ブロックにHashリテラルで書く。
これを**構築時の値**と呼ぶ。
構築時の値は、ブロックを変換する時点の値を読み、リテラルとして埋め込む。
ループの変数（`[1, 2].each do |by| ... end` の `by`）のように、ブロックごとに違う値を書くのに使う。
値は宣言の記録に添えられ、中核は、IRがその値のリテラルであることを確かめる。

```ruby
limit = 3
[[:inc, 1], [:add2, 2]].each do |name, by|
  action name do |s|
    guard { s.n + by <= limit }
    update(:n) { s.n + by }
  end
end
```

- 参照できるローカル変数は、宣言したスコープ（ブロック、メソッド、ファイル）の文として `名前 = 値` の形で1回だけ代入したものか、ブロックやメソッドの引数で、ほかに代入していないものである。読んだ値が、名前を定義した1回の代入の値であるようにするためである。
  - 代入は、`Fmspec.define` のブロックの外のものも、内側のブロックの中のものも数える。2回以上代入した変数は参照できない。
  - `top = 3 if large` のような条件の中の代入や `top ||= 3` は、実行されたとは限らない。Rubyでは、実行されなかった代入の変数は `nil` になるので、参照できない。
- 文字列のローカル変数は参照できない。操作の中の中間の値には、`expr` で名前を付ける（「名前付きの式」）。
- 型を入れたローカル変数（`rm = enum(...)`）は参照できない。型は名前のシンボルで書き、値はリテラルで書く。
- `Fmspec::LIMIT` のような `A::B` の形の定数は参照できない。
- 整数の構築時の値は、量化の範囲の両端（「量化」）にも書ける。入力の長さの上限のように、型と式で同じ数を使うときは、`Fmspec.define` のブロックのローカル変数か Ruby の定数にまとめて書く（`n = 4` にして、型を `int(0..n)`、量化を `exists(int(0...n))` と書くなど）。
- 式の定義（「式の定義」）の本体と、関数（「関数」）の本体と減少量でも参照できる。値は、定義を書いた位置で読む。

### 式の定義

式の一部に名前を付けて使い回すには、`define` で**式の定義**を書く。
`define(:名前) { |引数, ...| 式 }` は `Fmspec.define` のブロックに書き、式ブロックの中で `名前(式, ...)` と呼ぶ。
呼び出しは、本体の引数の参照を、呼び出しの引数の式に置き換えた式を表す。
ブロックは実行せず、本体の構文木を呼び出しの位置で変換する。

```ruby
define(:ready) { |c| c[:rdy] == c[:ack] }
define(:sent) { |c, m| { val: m, rdy: 1 - c[:rdy], ack: c[:ack] } }

action :send, msg: int(0..2) do |s, msg|
  guard { ready(s.in) }
  update(:in) { sent(s.in, msg) }
end
```

- 本体は式1つで、閉じている。参照できるのは、定義の引数、本体の中のブロックの引数（量化の束縛変数など）、`const(:名前)` で書く定数と、構築時の値（「構築時の値」）だけである。状態は、`s.in` のような状態変数の値を引数で渡す。
- 本体の構築時の値は定義を書いた位置で読み、呼び出しの位置の同じ名前の値とは別である。`limit = 3` の後の `define(:below) { |x| x < limit }` を、`limit = 8` のブロックの中から `below(limit)` と呼ぶと、`8 < 3` の式になる（引数の `limit` は呼び出しの位置の値）。
- 本体からは、それより前に定義したものだけを呼べる。自分自身は呼べない。自分自身を呼ぶには、関数にする。
- 本体の中のブロックの引数は、定義の引数とも、定義の外側のローカル変数とも、呼び出しの引数の式に現れる名前とも重ならないようにする。重なると、展開で名前が捕まるので拒否する（`forall(:node) { |j| other(j) }` の `other` の本体が `|j|` を束縛する場合など）。
- 定義の名前は、`implies`、`forall`、`const`、`decreases` のような式の関数の名前と、`int`、`bool`、`option` のような型の名前にはできない。同じ名前を2度定義することもできない。
- 定義の引数の式や expr の本体の量化が、展開で定義の本体の量化の中に入るとき、両方の束縛変数の名前が同じなら拒否する（`f(f(true))` で、`f` の本体が `forall(:color) { |c| a }` の場合など）。

### 関数

引数の型をキーワード引数に、戻り値の型を `returns:` に書いて `function` で定義したものを、**関数**と呼ぶ。
本体は `decreases(減少量) { 式 }` の形にし、本体からは自分自身を呼べる。
自分自身を呼ばない定義は、減少量を省いて、本体に式だけを書ける。
型の書き方は、操作の公開引数と同じである。
ブロックの引数は、型を書いた引数と同じ名前を同じ順に書く。

```ruby
# List の i 番目以降の要素の和。
function(:sum_from, l: list_of(int(0..9), max: 4), i: int(0..4), returns: int(0..36)) do |l, i|
  decreases(l.size - i) { i >= l.size ? 0 : l[i] + sum_from(l, i + 1) }
end

invariant(:small_total) { |s| sum_from(s.queue, 0) <= 20 }

# 自分自身を呼ばないので、減少量を省く。
function(:total, l: list_of(int(0..9), max: 4), returns: int(0..36)) { |l| sum_from(l, 0) }
```

式の定義と違い、関数は展開しない。
IRの関数（[ir.md](ir.md) の「関数」）になり、呼び出しはIRの `call` になる。
呼び出しは、引数を1つ評価するたびに引数の型に属するかを確かめ、減少量を確かめてから本体を評価し、結果が戻り値の型に属するかを確かめる。
型に属さなければ評価エラー（`not_in_domain`）になる。
手順の詳細は [ir.md](ir.md) の「基本の式」にある。

- 本体と減少量は閉じている。参照できるのは、定義の引数、本体の中のブロックの引数、`const(:名前)` で書く定数と、構築時の値（「構築時の値」）だけである。状態は、引数で渡す。
- 本体からは、自分自身と、それより前の定義を呼べる。減少量からは、それより前の定義だけを呼べる。
- 減少量はIntの式である。本体から自分自身を呼ぶたびに、呼び出し先の減少量が0以上で、呼び出し元の減少量より小さいことを確かめる。満たさなければ評価エラー（`not_decreasing`）になる。他の定義を呼ぶときは確かめない。
- 減少量を省いた定義は、`decreases(0) { 式 }` と書いた定義と同じIRになる。本体から自分自身を呼ぶと、組み立てのときのエラーになる。
- 呼び出しの値は、引数の値と定数だけで決まる（構築時の値は、IRでは固定したリテラルである）。
- 引数の名前に、`_10` のような `_` と数字だけの名前は使えない（IRの量化の変数の名前と重なる）。

減少量の検査は、評価が止まることを、呼び出しの入れ子の深さの上限なしに保証する。
それでも、深い再帰や呼び出しの多い評価は時間がかかるので、1つの式の評価にかける量を、検査のオプション `max_eval_depth:`（呼び出しの入れ子の深さ、既定 256、4096 まで）と `max_eval_calls:`（本体を評価する回数、既定 1000万）で抑える。
超えると、結果は `:inconclusive`（理由は `:eval_budget`）になる（[ir.md](ir.md) の「式の評価の予算」）。
1つの式の評価の中では、同じ定義を同じ引数の値で2度目に呼んでも本体を評価しない（覚えた値を使う）ので、本体を評価する回数は、異なる引数の値の数で抑えられる（覚えた値が多すぎて表を空にしたときは、同じ引数の値でも本体をもう一度評価する）。

正規表現の言語のように、モデルを通して変わらない表を引く定義は、表を定数にして、本体から `const(:名前)` で参照する。

```ruby
kind = enum(:kind, :empty, :byte, :cat, :alt, :star)
node = record(kind: kind, c: int(0..255), a: int(0..7), b: int(0..7))
constant :RE, list_of(node, max: 8), RE_TABLE # 節点の表（Ruby の配列）。子の番号は親より小さい
bytes = list_of(int(0..255), max: 6)

# inp の区間 [i, j) が、表の r 番目の節点の言語に属するか。j <= inp.size で呼ぶ。
function(:matches, inp: bytes, r: int(0..7), i: int(0..6), j: int(0..6), returns: bool) do |inp, r, i, j|
  decreases(r * 7 + (j - i)) do
    if const(:RE)[r][:kind] == :empty
      i == j
    elsif const(:RE)[r][:kind] == :byte
      j == i + 1 && inp[i] == const(:RE)[r][:c]
    elsif const(:RE)[r][:kind] == :cat
      exists(int(0..6)) { |k| i <= k && k <= j && matches(inp, const(:RE)[r][:a], i, k) && matches(inp, const(:RE)[r][:b], k, j) }
    elsif const(:RE)[r][:kind] == :alt
      matches(inp, const(:RE)[r][:a], i, j) || matches(inp, const(:RE)[r][:b], i, j)
    else
      i == j || exists(int(0..6)) { |k| i < k && k <= j && matches(inp, const(:RE)[r][:a], i, k) && matches(inp, r, k, j) }
    end
  end
end
```

減少量 `r * 7 + (j - i)` は、子の節点への呼び出し（節点の番号が減る）でも、`star` の自分への呼び出し（区間が短くなる）でも減る。
表が「子の番号は親より小さい」を破れば、減少量の検査が評価エラーとして報告する。
この定義で字句解析の1歩（最長一致）を書いた例が、`examples/recursion/longest_match.rb` にある。
設計は [plans/recursive_define.md](plans/recursive_define.md) にある。

### 書けない構文

表にない構文は、組み立てのときの `Fmspec::BuildError` になる。
エラーには、宣言の説明と、ファイルの行と列が付く。
よく書きがちな構文と、代わりの書き方は次のとおりである。

| 構文 | 代わりの書き方 |
|---|---|
| `unless`、後置の `if`、`case` | `if 条件 then x else y end` か `条件 ? x : y` |
| `and`、`or`、`not` | `&&`、`\|\|`、`!` |
| `a.eq(b)`、`a.ne(b)`、`a.not_`、`a.implies(b)` | `a == b`、`a != b`、`!a`、`implies(a, b)` |
| SetやListの `c.all? { ... }`、`c.any? { ... }` | `forall(c) { ... }`、`exists(c) { ... }` |
| 集合の演算子 `a + b`、`a \| b`、`a & b`、`a - b`、`a <= b` | `union`、`intersection`、`difference`、`subset?` |
| 外側の変数への代入、lambdaとRubyのメソッドの呼び出し | 本体の途中の値（「本体の途中の値」）、操作の中では `expr`、ほかの式の使い回しには `define` |
| `型.value(値)` | リテラル（「リテラル」） |
| `A::B` の形の定数、`self` | `constant` で宣言して `const(:名前)` で参照する |

ブロックの本体に、代入でない文を最後の式の前に書くことも拒否する（ブロックの値は最後の式だけなので、条件を2行に分けて書いた誤りになる）。
条件を重ねるときは `&&` でつなぐ。

### 宣言の書き方の制限

- 名前はシンボルリテラルで書く。変数に入れた名前や、ループの中で作った名前は使えない（`action` の名前は式で作れる）。
- ブロックは宣言のメソッドに直接付ける。別に作った Proc を `&` で渡すことや、`send`、別名、ラッパーのメソッドを経由することはできない。
- ブロックは、`Fmspec.define` のブロックと同じファイルに書く。`eval` した文字列の中には書けない。

`Fmspec.define` は、呼ばれた時点でソースファイルを読み、その内容から式を作る。
`Model#with` と `Model#sweep` で作り直すときも、最初に読んだ内容を使う。
定義の後でファイルを書き換えても、作り直したモデルの式は変わらない。

仕様をプログラムで組み立てるときは、次の2つの書き方がある。

- 同じファイルの中のループで、操作の名前と構築時の値を変える。`directions.each { |tag, dx| action :"move_#{tag}" do ... end }` のように、操作の名前は式で作れ、式ブロックはループの変数 `dx` を構築時の値として読む。
- 式の形そのものをデータから作るなら、仕様のソースを文字列で組み立ててファイルに書き、そのファイルを `load` する。

```ruby
path = File.join(dir, "generated.rb")
File.write(path, source) # source は Fmspec.define(...) do ... end を含む Ruby のソース
load path
```

式の木を直接受け取る生成用の入口は用意していない。

### 構文木とIRの対応の検査

モデルを組み立てるたびに、構文木と作った式が対応することを、中核の検証済みの検査で確かめる。
式ブロックが受け付ける構文には、すべて対応を定めている。
対応しない宣言や、中核が対応を定めていない構文として扱った宣言があれば、変換器の誤りか、変換器と中核の受理文法のずれなので、モデルを組み立てずに `Fmspec::InternalError` にする。

中核は、宣言の記録に添えた情報を使って照らす。

- 構築時の値は、IRがその値のリテラルであることを確かめる。
- expr の式は、宣言の構文木の参照に代入してから（定義の展開より前に）IRと照らす。
- 式ブロックで使った定義は、その記録で宣言の構文木を展開し、展開した木とIRを照らす。
- 関数は、本体の記録をIRの同じ名前の関数の本体と減少量と照らす。呼び出しはIRの `call` と名前で照らし、IRのどの関数にも同じ名前の関数の記録があることを確かめる。
- プロセスの状態（`s.worker[0].pc`、`s.worker.all? { ... }` など）を含む宣言では、インスタンスの数がモデルの状態変数と合うことと、ステップの中のインスタンスの番号がIRの操作の名前（`worker[1].a1`）の番号と合うことを確かめる。
- 移行の段階を含む宣言では、段階の列をIRの段階の列挙型と照らしてから、`reached` の対応を確かめる。

宣言ごとの結果は `Model#ast_checks` で読める（値はどれも `"verified"`）。
キーは次のとおりである。

| 宣言 | キー |
|---|---|
| 不変条件、`holds` | 不変条件の名前 |
| 終端条件、初期条件 | `:terminal`、`:initial` |
| 有界応答性のトリガーと応答 | `[:trigger, "名前"]`、`[:response, "名前"]` |
| 公開引数と内部選択の動的ドメイン | `[:domain, "操作の名前", 引数の番号]`、`[:choice, "操作の名前", 内部選択の番号]` |
| guard、更新式、出力 | `[:guard, "操作の名前"]`、`[:update, "操作の名前", "状態変数の名前"]`、`[:output, "操作の名前"]` |
| ステップの条件のある `goto` | `[:goto, "操作の名前"]` |
| 遷移契約 | `[:contract, "遷移契約の名前"]` |
| 関数 | `[:function, "関数の名前"]` |

## モデル合成

`Fmspec.compose` は、複数の仕様を1つの仕様に合成する（仕様書 §12.5）。
キーワードの名前が、各仕様の**名前空間**の接頭辞になる。

```ruby
Shop = Fmspec.compose(:shop, stock: Stock, payment: Payment) do
  sync :checkout, stock: :reserve, payment: :charge
  sync :cancel, stock: :release, payment: :refund
  invariant(:charged_for_reserved) { |s| s.payment.charged == s.stock.reserved }
end

Shop.check(deadlock: true).verified?
```

合成した仕様は、単一のIRに展開した普通の `Fmspec::Model` である。
検査、シミュレーション、実装との適合性検査は、`Fmspec.define` で定義した仕様と同じように使える。

| 要素 | 合成した仕様での扱い |
|---|---|
| 状態変数、定数、操作、不変条件、遷移契約 | 名前に接頭辞を付ける（`stock.reserved`、`stock.release`）。Ghost Stateも同じ |
| 列挙型 | 名前とラベルが同じものは1つにまとめる。名前が同じでラベルが異なれば `Fmspec::BuildError` |
| 状態の更新 | 状態変数は、それを宣言した仕様の操作だけが更新する |
| 同期しない操作 | 他の仕様の状態を変えずに、単独で実行する（インターリーブ） |
| 初期状態 | 各状態変数の初期値の候補はそのまま使う。初期条件は、各仕様の初期条件と `initially` の連言 |
| 終端条件 | 既定では、すべての仕様が終端であること。終端条件のない仕様があれば、合成した仕様も終端条件を持たない |

ブロックの中では、次のメソッドを使える。

| メソッド | 内容 |
|---|---|
| `sync(名前, 接頭辞: 操作, ...)` | 各仕様の操作を、1つの操作に同期させる |
| `invariant(:名前) { \|s\| ... }` | 仕様をまたぐ状態不変条件 |
| `initially { \|s\| ... }` | 仕様をまたぐ初期条件 |
| `terminal { \|s\| ... }` | 終端条件の既定を置き換える |

`invariant`、`initially`、`terminal` のブロックは式ブロックで、`s.stock.reserved` のように接頭辞で各仕様の状態変数を参照する。
`s.stock.reserved` は合成したIRの状態変数 `stock.reserved` の参照になり、中核は構文木とIRの対応を確かめる。
接頭辞だけ（`s.stock`）や、引数を付けた参照（`s.stock.reserved(1)`）は `Fmspec::BuildError` になる。
各仕様の `define` の定義は使えない。
ブロックで定義する名前に `.` は使えない。

`sync` で同期した操作は、すべての仕様で同時に有効なときだけ有効になり、すべての仕様の状態を一度に更新する。
guardは各操作のguardの連言、更新は各操作の更新の連結である。
同じ名前の公開引数は1つの引数に揃え、すべての仕様で同じ値をとる。
型が異なれば `Fmspec::BuildError` になる。
内部選択は仕様の順に並べ、名前が他の引数と重なれば `Fmspec::BuildError` になる。
出力を持てるのは、同期する操作のうち1つまでである。
各操作の遷移契約は、同期した操作の遷移契約になる。
同期した各仕様の操作は単独では実行できず、1つの操作は1つの `sync` にだけ使える。

各仕様の検査が成功しても、合成した仕様の安全性は推論しない。
上の例から `sync :cancel` を除くと、`stock` と `payment` はそれぞれ検証できる。
しかし合成した仕様では、`release` と `refund` を片方だけ実行でき、不変条件 `charged_for_reserved` が破れる。
仕様をまたぐ性質は、合成した仕様で検査する。

## 並行するプロセス

`process` は、並行して動く有限のプロセスを宣言する（仕様書 §12.4）。
プロセスは**ステップ**の列で、各ステップは atomic である。
検査では、すべてのインスタンスのステップのインターリーブを列挙する。

```ruby
Counter = Fmspec.define(:counter) do
  state :count, int(0..2), initial: 0

  process :incr, count: 2 do
    local :seen, int(0..2), initial: 0
    step(:load) { |s| update(:seen) { s.count } }
    step(:store) { |s| update(:count) { s.seen + 1 } }
  end

  invariant(:no_lost_update) { |s| implies(s.incr[0].done && s.incr[1].done, s.count == 2) }
end

Counter.check.trace.steps.map(&:action)
# => [:"incr[0].load", :"incr[1].load", :"incr[0].store", :"incr[1].store"]
```

`process(名前, count: n)` のブロックは、インスタンスごとに、インスタンスの番号（0から）を受け取って実行する普通のRubyである。
番号でローカル変数の初期値やステップの中身を変えてよいが、ステップの名前と順序はインスタンスごとに同じにする。

| メソッド | 内容 |
|---|---|
| `local(名前, 型, initial: 値)` | ローカル変数。`initial_in:` も書ける。状態変数や定数と同じ名前は使えない |
| `step(名前) { \|s\| ... }` | ステップ。ブロックには `action` のブロックと同じメソッド（`guard`、`update`、`choose`、`returns`、`accept_if`、`ensures`、`expr` など）に加えて `goto` を書ける。公開引数は持たない |
| `goto :行き先` | 次に実行するステップを変える。`goto :done` でプロセスを終える |
| `goto(:行き先) { 条件 }` | 条件が真のときだけ、次に実行するステップを変える。ブロックの書き方は `guard` と同じ |

仕様は、基本のIRに次のように展開する（仕様書 §12.6）。

- インスタンスごとに、**プログラムカウンタ** `incr[0].pc` とローカル変数 `incr[0].seen` を状態変数として加える。プログラムカウンタは、ステップの名前と `:done` をラベルに持つ列挙型 `incr.pc` の値で、最初のステップから始まる。
- ステップを、インスタンスごとの操作 `incr[0].load` にする。操作は、プログラムカウンタがそのステップのときだけ有効である。実行すると、プログラムカウンタは `goto` の行き先、または次のステップ（最後のステップなら `:done`）になる。
- ステップの中では、ローカル変数を `s.名前` で参照し、`update(:名前)` で更新できる。プログラムカウンタは参照も更新もできない。
- `terminal` を書かなければ、終端条件は「すべてのインスタンスが `:done`」になる。

`goto` を複数書くと、書いた順に条件を調べ、最初に真になった `goto` の行き先に進む。
どの条件も偽なら、次のステップに進む。
条件のない `goto` は「それ以外」の行き先で、そのあとに `goto` を書くと `Fmspec::BuildError` になる（その `goto` には進まない）。
条件は、ほかの式と同じく遷移前の状態で評価する。
PlusCal と違い、同じステップの `update` の結果は条件に現れない。

```ruby
step(:loop) do |s|
  can_eat = choose(bool)
  goto(:eat) { s.hungry && can_eat }
  goto(:think) { !s.hungry }
  goto :loop
end
```

ステップの式ブロックからは、`process` のブロックの引数（インスタンスの番号）を整数として参照できる。
`process` のブロックの中で計算した値（`this = id + 1`）は、構築時の値として参照できる。
`process` のブロックの中で、そのブロックの引数に代入すると拒否する。

```ruby
process :worker, count: 2 do |id|
  this = id + 1
  step(:a1) { |s| update(:c) { s.c.put(this, true) } }
  step(:a3) { |s| guard { !s.c[3 - this] || s.turn == this } }
end
```

不変条件などの式ブロックでは、`s.incr[0].seen`、`s.incr[0].pc`、`s.incr[0].done`（`pc` が `:done`）で、各インスタンスの状態を参照する。
番号は、整数リテラル、プロセスのブロックの引数、整数の構築時の値で書く。
インスタンスにわたる条件は、`s.プロセス.all?`、`any?`、`count` で書く。
ブロックの第1引数はインスタンスで、`w.pc`、`w.done`、`w.ローカル変数` の形で使う。
第2引数は省略でき、書くとインスタンスの番号になる。
インスタンスの数だけ本体を並べた式になり、番号順に評価して、結果が決まれば残りを評価しない。

```ruby
invariant(:mutual_exclusion) { |s| s.worker.count { |w| w.pc == :cs } <= 1 }
invariant(:no_lost_update) { |s| implies(s.incr.all? { |w| w.done }, s.count == 2) }
```

read、write、commit などのどこでステップを区切るかは、仕様を書く人が決める。
DBの分離レベル、ロック、制約は、ステップのguardと更新で表す仕様の仮定であり、エンジンがDBの意味を保証するものではない。

### クラッシュ

`process` に `crash:` を書くと、ステップの境界でインスタンスがクラッシュする操作を自動で加える（設計は [crash_design.md](crash_design.md)）。
試験的な機能である。

```ruby
Checkout = Fmspec.define(:checkout) do
  state :charges, int(0..2), initial: 0 # 決済サービス側の決済の回数
  state :paid, bool, initial: false     # DBの注文の支払い済みフラグ

  process :job, crash: :restart do
    step(:charge) { |s| update(:charges) { min(s.charges + 1, 2) } }
    step(:save) { |_s| update(:paid) { true } }
  end

  invariant(:charged_at_most_once) { |s| s.charges <= 1 }
end

Checkout.check.trace.steps.map(&:action)
# => [:"job[0].charge", :"job[0].crash", :"job[0].charge"]
```

| オプション | 内容 |
|---|---|
| `crash: :abort` | クラッシュしたインスタンスは、そこで終わる。再試行のないWebリクエストにあたる |
| `crash: :restart` | クラッシュしたインスタンスは、最初のステップからやり直す。Active Jobの再試行にあたる |
| `crash_at: [ステップ, ...]` | クラッシュしうる位置。プログラムカウンタがそのステップのとき（そのステップを実行する前）に落ちうる。既定は、最初のステップを除くすべてのステップ |
| `max_crashes: n` | `:restart` のとき、インスタンスごとのクラッシュの回数の上限。既定は1。環境についての仮定で、上限を超えて落ちる実行は検査しない |
| `retries: n` | `:restart` のとき、実装が再試行する回数。尽きたあとに落ちると、インスタンスは `:crashed` で終わる（ジョブを捨てる）。`max_crashes:` とは一緒に書けない |

`process` のブロックでは、次のメソッドも使える。

| メソッド | 内容 |
|---|---|
| `local(名前, 型, initial: 値, durable: true)` | `:restart` のクラッシュで初期値に戻らないローカル変数。ジョブの引数のように、永続化された値にあたる |
| `on_crash { \|s\| ... }` | クラッシュで環境に起きること。`update`、`unchanged`、`choose`、`guard`、`expr`、`ensures`、`preserves` を使える。ブロックの書き方は `step` と同じ。`returns`、`accept_if`、`goto` は使えず、ローカル変数は更新できない |

```ruby
process :worker, count: 2, crash: :abort do |id|
  step(:lock) do |s|
    guard { s.holder == -1 }
    update(:holder) { id }
  end
  step(:work) { |s| update(:count) { s.count + 1 } }
  step(:unlock) { |_s| update(:holder) { -1 } }
  # 接続が切れると、DBはロックを解放する。
  on_crash { |s| update(:holder) { s.holder == id ? -1 : s.holder } }
end
```

仕様は、基本のIRに次のように展開する。

- インスタンスごとに、操作 `worker[0].crash` を加える。guard は「プログラムカウンタが `crash_at:` のどれか」と、`on_crash` のguardの連言である。
- `:abort` では、プログラムカウンタの列挙型にラベル `:crashed` を加え、クラッシュでプログラムカウンタを `:crashed` にする。`terminal` を書かなければ、終端条件は「すべてのインスタンスが `:done` か `:crashed`」になる。
- `:restart` では、状態変数 `job[0].crashes`（`int(0..max_crashes)`）を加え、guard に「回数が上限未満」を加える。クラッシュで、プログラムカウンタを最初のステップに、`durable: true` でないローカル変数を初期値に戻し、回数を1増やす。初期値の候補が複数あるローカル変数は、同じ名前の内部選択で選び直す。
- `retries: n` では、回数 `job[0].crashes`（`int(0..n)`）とラベル `:crashed` を加え、guard に回数を含めない。回数が `n` 未満なら `:restart` と同じく更新し、そうでなければプログラムカウンタを `:crashed` にする。
- `on_crash` の更新は、そのままクラッシュの操作の更新になる。`on_crash` を書かなければ、共有の状態変数は変わらない。

選び直した値が初期値の候補のどれかであるという条件は、クラッシュの操作の guard に、`on_crash` の guard より前に加える。

式ブロックからは、`s.worker[0].crashed`（`:abort` か `retries:` でクラッシュして終えた）と `s.job[0].crashes`（クラッシュ後に再起動した回数。`retries:` を使い、再試行が尽きて `:crashed` に移るときは増えない）を参照できる。
`s.worker[0].done` は、最後のステップまで実行して終えたときだけ真である。
`crash`、`crashed`、`crashes` は、ステップとローカル変数の名前に使えない。

`crash:` を使うべきなのは、トランザクションの外の副作用（外部APIの呼び出し、ジョブの投入、メールの送信）を持つプロセスである。
落ちたあとに再試行する（Active Job、キューのワーカー）なら `:restart` と `retries:`、再試行しない（Webリクエスト）なら `:abort` を使う。
全体のクラッシュの回数の上限（「どれか1つだけが1回落ちる」）は、共有の状態変数と `on_crash` の guard で書く。
例は `examples/crash/` にある。

クラッシュはステップの間でだけ起きる。
ステップはatomicなので、ステップの途中で落ちることは、そのステップが起きなかったことと同じとみなす。
トランザクションの外の副作用（外部APIの呼び出し、ジョブの投入）の前後で落ちる場合を見たければ、そこでステップを分ける。

クラッシュの操作は普通の操作なので、検査条件 `actions:` で検査の対象から外せる。
有界応答性と組み合わせると、`:abort` で義務を残したまま終わることを違反として見つけられる。
`Fmspec.compose` では接頭辞が付き、`sync` には使えない。
実装との適合性検査では、bindingの `process` の `crash` でクラッシュを結合する（「並行するプロセスの実装」）。

## 有界応答性

`responds` は、「トリガーが起きたら、数えるステップで `within` 以内に応答が起きる」という性質を書く（仕様書 §12.5）。

```ruby
Jobs = Fmspec.define(:jobs) do
  # ...
  responds(:processed, within: 3, counting: [:work]) do
    trigger :enqueue
    response { |s| s.done }
  end
end

Jobs.check.verified?
```

| 要素 | 書き方 |
|---|---|
| トリガー | `trigger` に、操作の名前を並べるか、状態を受け取ってBoolの式を返す式ブロックを渡す。両方を書くと、どちらか |
| 応答 | `response`。書き方は `trigger` と同じ |
| 数えるステップ | `counting:` に操作の名前の配列。省略時はすべての操作 |
| 期限 | `within:`。0以上の整数 |
| 終端での扱い | `on_terminal:`。`:violation`（既定）なら、果たされていない義務を残して終端状態に至ることも違反。`:allowed` なら違反にしない |

意味は次のとおりである。
実行の位置 j で、状態述語は j の状態で評価し、操作の名前は j に至る遷移の操作と比べる。

- 位置 i のトリガーは、**義務**を作る。
- 義務は、i から数えるステップが `within` 以下の位置（i 自身を含む）で応答が起きれば果たされる。
- 果たされないまま、数えるステップが `within` を超える位置に至れば違反である。その位置で応答が起きても遅い。
- 同時に存在する義務は、1つの応答ですべて果たされる。

検査は、性質を有限モニタに変換して行う（仕様書 §12.6）。
最も古い義務の経過（数えるステップの数、義務がなければ -1）を状態変数 `名前.elapsed` に持ち、各操作の最後にその更新を加え、不変条件 `名前` で違反を検出する。
同時に存在する義務は1つの応答ですべて果たされるので、最も古い義務だけを数えれば足りる。
元の操作の guard と更新は変えないので、元の状態変数の到達可能な値は変わらない。
`check(invariants: [...])` で、性質ごとに検査を選べる。

数えるステップが起きなければ、期限は来ない。
数えるステップが起き続けることや、環境が応答することは、モデルの仮定である。
仮定は `counting:` とモデルのguardで明示する。
`test/response_test.rb` の例では、ワーカーの失敗が2回までであることを、`work` のguardで仮定している。
これは有界の性質であり、一般的な非有界活性や公平性を保証するものではない。
有効な遷移がなくなる状態は、`deadlock: true` で検査する。


## 上限のない応答

`leads_to` は、トリガーが真になった状態から、公平な実行で、応答がいつか必ず真になるという性質を書く。
`responds` と違って期限を書かない。`leads_to` は反例を探す段階だけが実装済みで、検証済みの主張（`:verified`）は返さない。

```ruby
Jobs = Fmspec.define(:jobs) do
  # ...
  leads_to(:settled, fair: [:succeed]) do
    trigger { |s| s.queued }
    response { |s| s.done }
  end
end

Jobs.liveness[:settled].status # => :no_counterexample
```

- `trigger` と `response` は、状態を受け取って Bool の式を返す式ブロックである（今は操作の名前は書けない）。
- `fair:` は、弱公平性を仮定する操作の名前の配列である。公平な操作が、ある位置から先ずっと有効なら、その操作は無限回実行される。引数の組ごとではなく、操作単位の仮定である。公平性を仮定しない操作（クラッシュ、環境の入力など）は、いつまでも実行されなくてもよい。

`Model#liveness(names = nil, max_states: nil, max_time_ms: nil)` が、宣言の名前から `Fmspec::Liveness::Result` への Hash を返す。

| 状態 | 意味 |
|---|---|
| `:counterexample` | 公平な反例がある。`initial`、`steps`、`loop_start` に反例を持つ |
| `:no_counterexample` | グラフを集めきり、公平な反例がない。検証済みの主張ではない |
| `:unknown` | 状態数、時間の上限などで、グラフを集めきれなかった |

反例は次のどちらかである。

- 閉路を含む実行：`steps` の `loop_start` 番目から最後までが閉路で、最後の状態が閉路の始点に戻る。閉路の中で、`fair:` の各操作は実行されるか、閉路のどこかの状態で有効でない。
- 有限の実行：`loop_start` が `nil` で、最後の状態に有効な遷移がない。トリガーのあと、応答が真にならないまま終わる。終端条件（`terminal`）は考慮しない。

到達可能な状態と遷移のグラフを集めて探す、探索器の報告であり、判定ゲートが検査した値ではない。
述語は、`reachable` と同じく、安全性の検査に入れない別のモデルの不変条件にする。構文木とIRの対応は、不変条件と同じ検査で確かめる。

## 移行

`migration` は、スキーマや機能フラグを段階的に切り替える手順を、段階の列として書く（仕様書 §12.5）。

```ruby
Rename = Fmspec.define(:rename) do
  # 旧列、新列、新版のインスタンスの数、バックフィルの完了などの状態変数 ...
  migration :rename, phases: %i[initial expand dual_write backfilled contracted] do
    advance(:expand) { |_s| update(:new_name) { -1 } }
    advance(:dual_write) { |s| guard { s.new_instances == 2 } }
    advance(:backfilled) { |s| guard { s.backfilled } }
    holds(:copied, during: %i[backfilled contracted]) { |s| s.new_name == s.old_name }
  end
  # デプロイ、書き込み、バックフィルの操作 ...
end
```

| メソッド | 内容 |
|---|---|
| `migration(名前, phases: [段階, ...])` | 段階の列。最初の段階から始まる |
| `advance(段階) { \|s\| ... }` | その段階へ進む操作の中身。`action` のブロックと同じメソッド（`guard`、`update`、`expr` など）で書く。公開引数は持たない |
| `holds(名前, during: [段階, ...]) { \|s\| 式 }` | 指定した段階で成り立つべき不変条件。ブロックは `invariant` と同じ式ブロック |

仕様は、基本のIRに次のように展開する。

- 段階を、列挙型 `rename.phase` の状態変数 `rename.phase` にする。
- 2番目以降の段階ごとに、その段階へ進む操作（`rename.expand` など）を作る。操作は直前の段階にいるときだけ有効で、`advance` のguardと更新に、段階の更新を加える。`advance` を書かない段階へは、無条件に進める。
- `holds` を、不変条件 `rename.copied`（「段階が `during` のどれかなら、ブロックの式が真」）にする。

式ブロックからは、`s.rename.phase`、`s.rename.reached(:dual_write)`（その段階かそれより後）、`s.rename.during(:a, :b)` で段階を参照する（遷移前の状態だけ）。
混在するバージョン、バックフィル、再試行は、普通の状態変数と操作で書き、段階をguardで参照する。

```ruby
action :deploy do |s|
  guard { s.rename.reached(:expand) && s.new_instances < 2 }
  update(:new_instances) { s.new_instances + 1 }
end
```

`test/migration_test.rb` の例では、ローリングデプロイの途中で dual_write へ進む誤った手順を、旧版の書き込みが新列に届かない反例として検出する。

これは移行の手順のモデルであり、実DBの移行全体の正しさを証明するものではない。

## 詳細化の検査

`Fmspec.refinement` は、実装寄りの**具体モデル**が、抽象的な**抽象モデル**の正しい実装になっているかを検査する。
抽象モデルの状態変数ごとに、具体モデルの状態から値を求める式（写像）を書く。

```ruby
Atomic = Fmspec.define(:atomic) do
  state :count, int(0..2), initial: 0
  state :finished, int(0..2), initial: 0
  action :incr do |s|
    guard { s.finished < 2 }
    update(:count) { s.count + 1 }
    update(:finished) { s.finished + 1 }
  end
end

# Counter は、2つの作業者のプログラムカウンタを状態変数 pc_a と pc_b に持つ具体モデル（test/refinement_test.rb）。
R = Fmspec.refinement(:counter_refines_atomic, concrete: Counter, abstract: Atomic) do
  map(:count) { |s| s.count }
  map(:finished) { |s| (s.pc_a == :done ? 1 : 0) + (s.pc_b == :done ? 1 : 0) }
end

R.check.refines?
```

| メソッド | 内容 |
|---|---|
| `Fmspec.refinement(名前, concrete:, abstract:) { ... }` | 詳細化の検査を定義する。抽象モデルのすべての状態変数に写像が要る |
| `map(:状態変数) { \|s\| 式 }` | 抽象モデルの状態変数の写像。状態変数の名前はシンボルリテラルで書く。ブロックは式ブロックで、`s` は具体モデルの状態、式の型はその状態変数の型である |
| `#ast_checks` | `map` の写像の、構文木とIRの対応の検査の結果。抽象モデルの状態変数の名前から `"verified"` へ |
| `#check(max_states:, max_depth:, max_time_ms:, actions:, max_eval_depth:, max_eval_calls:)` | 検査する。上限と式の評価の予算は `Model#check` と同じ。`actions` は具体モデルの対象の操作 |
| `#to_ir` | 詳細化の文書（[ir.md](ir.md) の「詳細化」） |

検査は、次の3つを確かめる。

- 具体モデルの初期状態は、写像で抽象モデルの初期状態に写る。
- 具体モデルの到達可能な状態では、写像の評価が成功する（値が抽象モデルの状態の型に属する）。
- 具体モデルの到達可能な状態からの有効な遷移は、抽象モデルの遷移か、写した状態の変わらないステップ（stutter）に写る。

抽象モデルの操作は、すべてを照合に使う。
具体モデルの不変条件と遷移契約は、この検査では評価しない。それぞれ `check` で検査する。
活性と公平性の保存は扱わない。具体モデルが抽象モデルの操作をいつまでも先延ばしにしても、検出しない。
出力と操作名の対応も照合しない（状態だけを照合する）。

`map` の式では、`s.名前` は具体モデルの状態変数を指す。
具体モデルの定数、プロセスの状態（`s.incr[0].pc`）、`define` の定義は、まだ参照できない。
中核は、具体モデルのIRの不変条件を写像の式に置き換えたIRと、写像の構文木とを照らす。
写像の式は具体モデルの状態を参照する式なので、状態変数の添字は具体モデルのIRで決まる。

結果（`Fmspec::RefinementResult`）の `status` は次のどれかである。

| `status` | 意味 |
|---|---|
| `:refines` | 判定ゲートが、具体モデルの証明書と、各遷移の照合を受理した |
| `:not_refines` | 詳細化が破れるトレースを判定ゲートが受理した。`property["violation"]` は `"initial"`（初期状態）か `"step"`（最後の遷移） |
| `:error` | 写像の評価の失敗（`property["violation"]` が `"mapping"`）か、具体モデルの評価エラーに至るトレースを受理した |
| `:inconclusive` | 状態数、深さ、時間の上限（`:max_states`、`:max_depth`、`:max_time_ms`）、中断、または写した状態で抽象モデルの遷移列挙が評価エラーになった（`:abstract_failed`） |
| `:internal_error` | 探索器の証拠を判定ゲートが拒否した。fmspec の不具合である |

`trace` は具体モデルのトレースで、`abstract_states` は各状態を写した抽象モデルの状態（写像が失敗した状態は `nil`）である。
2つのモデルは列挙型を名前で共有する。同じ名前の列挙型は、ラベルも同じでなければならない。

## 対称性による削減

入れ替えても区別のない要素（プロセスのインスタンスなど）を宣言すると、検査は状態を入れ替えで代表元にまとめて探索する。
状態数は要素数の階乗で効くので、扱えるモデルの大きさが大きく変わる。

```ruby
Workers = Fmspec.define(:workers) do
  state :count, int(0..3), initial: 0
  state :lock, bool, initial: false
  process :w, count: 3, symmetric: true do
    local :seen, int(0..3), initial: 0
    step(:acquire) do |s|
      guard { !s.lock }
      update(:lock) { true }
    end
    # ...
  end
end

Workers.check.verified?            # 代表元だけを探索する
Workers.check(symmetry: false)     # 削減しない
```

| メソッド | 内容 |
|---|---|
| `process(名前, count: n, symmetric: true)` | インスタンスごとのプログラムカウンタとローカル変数を、1つのブロックにする |
| `symmetric([状態変数, ...], [状態変数, ...], ...)` | ブロックを明示して宣言する。同じ位置の状態変数は同じ型を持つ |
| `check(symmetry: false)` | 代表元への削減をせずに探索する |

判定ゲートは宣言を信用しない。隣り合うブロックを入れ替えても、lower したモデル（操作、不変条件、遷移契約、デッドロック検査をするときは終端条件）が変わらないことを確かめる。
成り立たなければ、検査は `ArgumentError`（宣言した対称性が成り立ちません）になる。インスタンスの番号で中身を変えるプロセスは、対称ではない。
判定の意味は削減しない検査と同じで、`Verified` はモデルが安全であることを述べる。
違反は、代表元の経路から作った具体的なトレースで報告する。トレースは `replay` で再生できる。

モデルの読み込み時に、不変条件を入れ替えて得た式を同じ名前の不変条件として加える。`symmetry: false` は探索の削減だけを無効にするので、追加された式も検査される。
違反した不変条件が像なら、トレースは入れ替えた要素について不変条件を破る。

制限：

- `certificate:` と `max_check_cost:` は、対称性を使う検査では指定できない。
- プロセスの既定の終端条件は対称でないので、`deadlock: true` と同時には使えない。
- `Fmspec.compose` で合成すると、対称性の宣言は引き継がれない（削減せずに検査する）。

## 検査

| メソッド | 内容 |
|---|---|
| `check(max_states: nil, max_depth: nil, max_time_ms: nil, max_check_cost: nil, certificate: false, symmetry: nil, **検査条件)` | 幅優先探索によるモデル検査。`symmetry: false` で、代表元への削減を無効にする |
| `simulate(traces: 100, max_steps: 100, seed: nil, max_time_ms: nil, **検査条件)` | ランダムシミュレーション |
| `verify_certificate(証明書, max_check_cost: nil, max_time_ms: nil, allow_other_model: false, **検査条件)` | 証明書の検査 |
| `replay(トレース, max_check_cost: nil, allow_other_model: false)` | トレースの再生 |
| `shrink(トレース, attempts: nil, max_time_ms: nil, max_check_cost: nil, allow_other_model: false)` | モデル違反のトレースの縮小 |

どのメソッドも、式の評価の予算 `max_eval_depth:` と `max_eval_calls:` を受け付ける（「関数」）。
証明書の検査とトレースの再生では、検査したときと同じか大きい予算を渡す。小さい予算では、同じ証拠の検査も `:inconclusive` になりうる。

`max_check_cost:` は、判定ゲートが証拠の検査にかける評価回数の上限である（[ir.md](ir.md) の「証拠の検査の資源上限と中断」）。
検査の見積もりが上限を超えると、結果は `:inconclusive`（理由は `:max_check_cost`）になる。

`max_depth:` は、幅優先探索の深さ（初期状態からの遷移数）の上限である（[ir.md](ir.md) の「探索順と結果」）。
上限より深い状態が残るか、上限の深さの状態からの遷移が遷移契約を満たさない（評価エラーを含む）なら、
結果は `:inconclusive`（理由は `:max_depth`）になり、`:verified` にはならない。どちらも、報告するとトレースが上限より長くなるからである。
トレースが上限以下のステップで済む違反と評価エラー（上限の深さの状態からの遷移の guard や更新式の評価エラーと、デッドロックを含む）は、
そのまま `:violated` と `:error` になる。

`max_time_ms:` は、検査の時間の上限（ミリ秒）である（[ir.md](ir.md) の「時間の上限」）。
過ぎると、結果は `:inconclusive`（理由は `:max_time_ms`）になる。
`Timeout` による割り込みと違い、例外にならず、結果として返る。

証明書とトレースは、それを作ったモデルの digest（`Model#digest`）を記録している。
digest が違う証拠は、既定では `:rejected`（`rejected["reason"]` は `"unreadable"`）になる。
`allow_other_model: true` を指定すると、digest が違う証拠も今のモデルの名前と型で読み、今のモデルを判定ゲートが検査する。
モデルを変えた後に、以前の反例が再現するか（`replay`）、以前の証明書が今も成り立つか（`verify_certificate`）を確かめるのに使う。
名前や値の形が合わない証拠は、指定があっても読めない。
結果の `evidence_model_digest` は証拠の digest で（digest が同じなら `nil`）、結果の `trace` には今のモデルの digest が入る（[ir.md](ir.md) の「別のモデルに対する証拠」）。

```ruby
old_trace = JSON.parse(File.read("counterexample.json"))
result = Tickets.replay(old_trace, allow_other_model: true)
result.status                # 今のモデルでも再現すれば :violated、しなければ :rejected
result.evidence_model_digest # 証拠を作ったモデルの digest
```

検査条件は、`deadlock:`（非終端のデッドロックを検査する）と、`actions:`、`invariants:`、`contracts:`（対象の名前の配列）である。
省略時は、すべての操作、不変条件、遷移契約が対象で、デッドロック検査は無効である。

検査の間はGVLを解放するので、他のRubyスレッドが動作できる。
`Timeout` や `Thread#kill` などの割り込みは、探索、証明書の検査、縮小、カバレッジとテスト経路の探索を打ち切って例外として伝わる。
Ruby は、例外を伴わない割り込み（子プロセスの終了による SIGCHLD、`Thread#wakeup`、例外を投げずに戻るシグナルのトラップなど）でも探索を止めさせる。
この場合、fmspec は打ち切った探索の結果を返さず、探索を最初からやり直す（GVL を解放したまま、割り込みが例外を伴うかを確かめる手段がないので、途中から続けることはできない）。
やり直した探索の時間の上限 `max_time_ms:` は、最初の呼び出しからの時間である。
`replay` と、縮小の前後で行うトレースの検査は、判定ゲートがトレースを区切らずに検査するので、検査を終えてから例外として伝わる（検査の量は `max_check_cost:` で抑えられる）。

結果は `Fmspec::Result` である。

| メソッド | 内容 |
|---|---|
| `status` | `:verified`、`:violated`、`:error`、`:inconclusive`、`:sampled`、`:rejected`、`:internal_error` |
| `verified?` など | `status` の判定 |
| `property` | 違反した性質、または評価エラーの箇所。定義のソース位置を含む |
| `trace` | 違反または評価エラーに至るトレース（`steps`、`states`、`initial`） |
| `certificate` | `check(certificate: true)` で受理された証明書 |
| `reason` | `:inconclusive` の理由。`:max_states`、`:max_depth`、`:max_time_ms`、`:max_check_cost`、`:eval_budget`。Ruby からの割り込みは例外として伝わり、例外を伴わない割り込みでは探索をやり直すので、エンジンの理由 `:interrupted` は Ruby からは返らない |
| `rejected` | 判定ゲートが証拠を拒否した理由（`:rejected` と、証拠を拒否した `:internal_error`） |
| `evidence_model_digest` | `allow_other_model: true` で別のモデルに対する証拠を扱ったときの、証拠の digest |
| `inconsistency` | 探索器の内部の不整合の内容（証拠を生成できなかった `:internal_error`） |
| `visited_states`、`seed`、`search`、`simulation`、`shrink` | 探索器の報告。検査済みの値ではない。`seed` はシミュレーションのseed。`shrink` は縮小器の報告（`Model#shrink`） |
| `to_s` | 人間向けの報告 |
| `to_h` | エンジンの結果（[ir.md](ir.md)の形式） |

`:verified`、`:violated`、`:error` は、エンジンの判定ゲートが証拠を検査してから返した判定である。
`:sampled` は指定したサンプルの検査を完了しただけで、網羅性の主張はない。

`Model#shrink(トレース)` は、モデル違反のトレースを、同じ違反を保ったまま短くし、引数と内部選択をドメインの正規順で小さくする。
シミュレーションで見つけたトレースに使う。
`attempts:` は、試す候補（ステップの削除と引数の変更）の数の上限である（既定 10000）。
`max_time_ms:` は縮小の時間の上限で、`max_check_cost:` は元のトレースの検査の上限である。
候補の数か時間の上限に達すると、縮小を打ち切る（`Timeout` などの割り込みは例外として伝わる）。上限で打ち切った結果は、それまでに判定ゲートが受理したトレースで、`status` は違反のままである。
`Result#shrink` は縮小器の報告で、`"complete"`（打ち切らずに終わったか）、`"limit"`（打ち切った理由。`"attempts"` か `"max_time_ms"`）、`"attempts"`（試した候補の数）からなる。打ち切った結果は局所最小とは限らない。
幅優先探索の反例は、不変条件の違反については最初から最短である（引数は小さくなることがある）。

`:internal_error` は fmspec の不具合を示す。
探索器が生成した証拠を判定ゲートが拒否した場合は `rejected` に理由があり、
探索器が内部の不整合で証拠を生成できなかった場合は `inconsistency` に内容がある（[ir.md](ir.md)）。

エンジン内部のpanicは `Fmspec::InternalError` になる。
これは `Exception` の子で、`rescue => e` では捕まらない。
カバレッジとテスト経路のグラフを集める途中で探索器の内部の不整合を見つけた場合も、`Fmspec::InternalError` になる。

## 実装との適合性検査

仕様から操作列を生成して実装に適用し、戻り値と観測値を仕様と照合する。
これは有限回のテストであり、成功しても実装の正しさの証明にはならない。
モデル検査の `:verified` とは別の結果である。

### Binding

```ruby
binding = Tickets.bind do
  setup { BoxOffice.new(capacity: 3) }

  command(:purchase) { |office, quantity:| office.sell(quantity) }
  command(:cancel, method: :refund)

  observe(:sold) { |office| office.sold }
end
```

| メソッド | 意味 |
|---|---|
| `setup { ... }` | 各テストケースで、新しい実装のコンテキストを返す。仕様の初期状態が複数あるときは、ケースの初期状態（状態変数名の Symbol から値への Hash）を第1引数で受け取れる（`setup { \|initial\| ... }`） |
| `teardown { \|context\| ... }` | 各テストケースの終わりに呼ばれる。失敗したケースでも呼ばれる |
| `command(:操作) { \|context, 引数:\| ... }` | 操作のハンドラ。操作の公開引数をキーワードで受け取る |
| `observe(:状態変数) { \|context\| ... }` | 実装の状態を、仕様上の値に射影する |

`command(:操作, inject: [:内部選択]) { ... }` は障害注入である。
名前を挙げた内部選択の値をテストが決め、ブロックにキーワードで渡す。
Railsアプリケーションとの結合と合わせて、[rails.md](rails.md) で説明する。

`command :cancel, method: :refund` と `observe :sold, method: :sold` は、コンテキストのメソッドを呼ぶ短縮形である。
メソッド名を暗黙に推測することはない。

`command` と `observe` のブロックは実装を操作する普通のRubyで、式ブロックではない。

`bind` は、登録を実行の前に仕様と照合する。
`command` のない操作、仕様にない操作や状態変数の登録、操作の引数と合わないキーワード引数は `Fmspec::BuildError` になる。

### binding の雛形

`Model#binding_scaffold` は、仕様から binding の雛形のソースを返す。
仕様の初期状態、プロセスのステップ、操作（引数と内部選択）、状態変数を、実装に結合する場所として並べる。

```ruby
puts Counter.binding_scaffold(const: "Counter")
# counter_binding = Counter.bind do
#   setup do
#     # TODO: 仕様の初期状態を作る。初期値: count = 0
#     raise NotImplementedError, "TODO: setup"
#   end
#   process :incr do
#     step(:load) { |i| raise NotImplementedError, "TODO: incr.load" }
#     ...
#   end
#   observe(:count) { |c| raise NotImplementedError, "TODO: count" }
# end
```

- 内部選択（`choose`）を持つ操作は、`command(:pay, inject: [:ok]) { |c, n:, ok:| ... }` の形で、内部選択を `inject:` に並べ、キーワード引数に受ける。実装が決める選択は、`inject:` から外す。
- 本体は `raise NotImplementedError` である。`NotImplementedError` は `StandardError` ではないので、検査は TODO の位置で止まり、成功として扱われない。
- 操作の結合し忘れは、これまでどおり `bind` が `BuildError` で指摘する。雛形は、すべての操作とプロセスのステップを含む。
- プロセスのプログラムカウンタとローカル変数、有界応答性のモニタは、観測の候補に含めない。`ghost` は注記する。
- `rails: true` なら、`Fmspec::Rails.bind`（[rails.md](rails.md)）の形にする。`const:` は、仕様を入れた定数の名前。
- 仕様のどの状態変数をどう観測するか、ステップが実装のどの呼び出しにあたるかは、人が決める。雛形が省くのは、場所を探す手間である。

値の対応は次のとおりである。
仕様の値にならない値（別の型の値、`option` でない型の `nil`、範囲外の整数、未定義のラベル）は、仕様のどの値とも一致しない。
`set_of` の値として返した Array は集合として扱い、重複した要素はまとめる（`[:apple, :apple]` は `Set[:apple]` と同じ値である）。

| 仕様の型 | 実装の値（`observe` と戻り値） | `command` に渡す値 |
|---|---|---|
| 整数 | Integer | Integer |
| bool | `true`、`false` | `true`、`false` |
| 列挙型 | ラベルと同じ名前のSymbolまたはString | Symbol |
| tuple | Array | Array |
| record | Hash（キーはSymbolかString）、または `to_h` で Hash になるもの | Hash（キーはSymbol） |
| option | `nil`、または値 | `nil`、または値 |
| set_of | Set、またはArray | Set |
| map_of | Hash | Hash |
| list_of | Array | Array |

### テストの実行

```ruby
result = Tickets.test(binding, cases: 100, steps: 20, seed: 42)
result.assert_passed!
```

各ケースで、`setup` のあとに初期状態を観測し、以後は1ステップずつ、入力の選択、`command` の実行、観測、照合を繰り返す。
入力は仕様から選ぶ。
仕様で無効な入力を実装に適用することはない。

照合するのは次の2つである。

- 操作が `returns` で出力を宣言していれば、`command` の戻り値と出力。宣言していなければ、戻り値は見ない。
- `observe` を登録した状態変数の値。登録していない状態変数は、観測できないものとして扱う。

`test` のオプションは次のとおりである。

| オプション | 内容 |
|---|---|
| `cases:`、`steps:` | テストケースの数と、1ケースの最大ステップ数 |
| `seed:` | 省略すると無作為に選び、結果に記録する |
| `actions:` | 対象の操作の名前の配列 |
| `shrink:`、`shrink_runs:` | 失敗した操作列を縮小するか、縮小で再実行する回数の上限 |
| `replay:` | 操作列（`TestResult#inputs`）か、モデル検査のトレース（`Result#trace`）。生成せずに、その操作列を1回だけ再実行する |
| `paths:` | 操作列の配列。生成せずに、各操作列を1ケースとして再実行する。`true` なら `test_paths` で作る（`steps:` が1経路の最大ステップ数）。探索を打ち切って作った経路では、全経路が成功しても `:inconclusive`（理由は `:incomplete_paths`）になる |
| `max_candidates:` | 候補状態の数の上限 |
| `invariants:`、`contracts:` | 検査する不変条件と遷移契約の名前の配列。省略すると、すべて検査する。`[]` なら仕様の違反を検査しないので、不変条件に違反するモデルでも、違反のあとの実装との照合を続けられる |
| `initial:` | `replay:` で使う初期状態（状態変数名の Symbol から値への Hash）。省略すると、トレースなら `trace` の初期状態、操作列なら最初の初期状態 |

### 非決定性と部分観測

内部選択のある仕様や、観測しない状態変数のある仕様では、実装がいまどの状態にあるかが一意に決まらない。
テストは、これまでの入力、戻り値、観測と矛盾しない仕様の状態を、**候補**としてすべて持つ。
応答を受け取るたびに、その応答を生じうる遷移の遷移先だけを残す。

- 初期状態が複数ある仕様では、最初の観測と一致する初期状態すべてが、最初の候補になる。一致する初期状態がなければ、不適合である。
- 候補が空になれば、不適合である。複数の候補が残ることは失敗ではない。
- 次の入力は、全候補で有効な入力から選ぶ。
- どの候補にも有効な入力がなければ、そのケースはそこで終わる。
- 候補が `max_candidates:` を超えた時点で、そのケースは未完了（`:inconclusive`、理由は `:max_candidates`）で終わる。最初の観測で一致する初期状態が上限を超えた場合も同じである。
- 有効な入力を持つ候補があるのに、全候補に共通する入力がなければ、そのケースは未完了（`:inconclusive`、理由は `:no_common_input`）で終わる。

### 並行するプロセスの実装

プロセスのステップは、`process` で実装に結合する。

```ruby
binding = Counter.bind do
  setup { Store.new }

  process :incr, timeout: 2 do
    setup { |store, id| store.client(id) }
    teardown { |client| client.close }
    step(:load) { |client| client.load }
    step(:store, method: :store)
  end

  observe(:count) { |store| store.count }
end
```

| メソッド | 意味 |
|---|---|
| `setup { \|context, id\| ... }` | インスタンスのコンテキスト（DBの接続など）を返す。省略すると、テストケースのコンテキストを使う |
| `teardown { \|instance\| ... }` | インスタンスの終わりに呼ばれる。失敗したケースでも呼ばれる |
| `step(:ステップ) { \|instance\| ... }` | ステップのハンドラ。`method:` と `inject:` は `command` と同じ |
| `crash { \|instance\| ... }` | クラッシュのハンドラ（仕様の `process` に `crash:` があるとき）。`method:` と `inject:` は `command` と同じ |

テストは、ケースごとにインスタンスごとの専用のスレッドを立て、そのスレッドで `setup`、各ステップ、`teardown` を実行する。
ステップは、テストが選んだ順に1つずつ実行する。
1つのステップの実行中、他のスレッドは次のステップを待って止まっている。
そのため、DBの接続のようにスレッドに結び付く資源も、インスタンスごとに分けて持てる。
これは、スケジュールを固定した検査である。
スレッドを自由に走らせるストレステストではない。

ステップが `timeout:` 秒（既定は5秒）以内に終わらなければ、テストはそのスケジュールを実装で再現できなかったとして、ケースを未完了（`:inconclusive`、理由は `:step_timeout`）で終える。
実装のロックで待たされたステップが典型である。
待たされているスレッドは、他のスレッドの `teardown` がロックを解放すれば終わることがあるので、最後に終える。
それでも終わらなければ、スレッドを止める。

クラッシュの操作を選ぶと、テストはインスタンスのスレッドで `crash` のハンドラを実行し、そのスレッドを終える。
落ちたインスタンスのコンテキストに `teardown` は呼ばないので、接続を閉じるなどの資源の解放はハンドラで行う。
仕様が `crash: :restart` で再試行が残っていれば、新しいスレッドで `setup` を同じ番号でもう一度呼び、以後のステップをそのスレッドで実行する。
`:abort` と、`retries:` が尽きたあとは、`setup` を呼ばない。
再起動の `setup` が例外を上げれば `:execution_error` になる。

```ruby
binding = Checkout.bind do
  setup { Store.new(FakeGateway.new) }

  process :job do
    setup { |store, id| CheckoutJob.new(store, id) }
    step(:charge, method: :charge)
    step(:save, method: :save)
    crash(method: :abandon!) # メモリ上の状態を捨て、接続を閉じる
  end

  observe(:charges) { |store| store.gateway.charges }
end
```

モデル検査の反例のトレースを `replay:` に渡すと、反例のスケジュールを実装で再現する。

```ruby
trace = Counter.check.trace
Counter.test(binding, replay: trace)
# 実装が反例のとおりに振る舞えば :model_violation（仕様の不変条件の違反に、実装も至った）
# 実装が反例のスケジュールをたどれなければ :inconclusive（:step_timeout）
```

トレースの内部選択のうち、入力に含めるのは binding が注入するものだけである。

### 結果

`test` は `Fmspec::TestResult` を返す。

| `status` | 意味 |
|---|---|
| `:passed` | すべてのケースで、戻り値と観測が仕様と一致した |
| `:conformance_failure` | 戻り値または観測が、仕様の許すどの結果とも一致しない |
| `:execution_error` | `command` または `observe` が例外を上げた |
| `:setup_error` | `setup` または `teardown`（プロセスのものを含む）が例外を上げた |
| `:model_error` | 仕様の評価エラーに行き当たった |
| `:model_violation` | 仕様の不変条件または遷移契約の違反に行き当たった |
| `:inconclusive` | 未完了のケースがあった |

`assert_passed!` は、`:passed` でなければ `Fmspec::TestFailed` を上げる。
未完了のケースを含む実行は成功として扱わない。

### 観測していない状態変数

`observe` を登録していない状態変数は、実装と照合しない。
したがって、その状態変数を読む不変条件は、仕様では検証されていても、実装について確かめたのは観測した部分だけである。
`TestResult#unobserved` は、この範囲を返す。

- `states`：観測していない状態変数の名前の配列。プロセスのプログラムカウンタとローカル変数、有界応答性のモニタは数えない（binding の雛形が観測の候補に含めないものと同じ）。`ghost` は数える。
- `invariants`：観測していない状態変数を読む不変条件の名前から、読んでいる観測していない状態変数の名前の配列への Hash。

`:passed` の報告は、観測していない状態変数があれば、その一覧を添える。

```text
Passed: partly_observed (3 cases, 6 steps checked, seed 1)
  not observed: audited, refunds
  invariant audit_after_sale reads unobserved audited; the implementation is checked only on the observed part
```

観測しないことは誤りとは限らない（実装に対応する状態がない場合など）ので、テストの成否は変えない。
`assert_passed!(strict: true)` は、観測していない状態変数があるときも `Fmspec::TestFailed` を上げる。

失敗した結果は、次の報告になる。

```text
Conformance failure: tickets / sold
  seed: 42
  1. purchase(quantity: 2)
  2. cancel()
  expected sold: 1
  observed sold: 0
  specification: spec/models/tickets.rb:12
  binding: spec/models/tickets_binding.rb:8
```

`result.to_s(states: true)` は、各操作の下に、そのステップで観測した状態の、前のステップからの変化を加える。
どの操作で実装の状態がずれ始めたかを、操作列を追って確かめるときに使う。

```text
  1. purchase(quantity: 2)
     state: sold: 0 -> 2
  2. cancel()
     state: sold: 2 -> 0
```

通常のテストと `paths:` では、既定で `:conformance_failure` と `:execution_error` の操作列を報告の前に縮小する。`replay:` は指定した操作列を1回だけ実行する。
縮小は、操作列からステップを削った候補を、新しいコンテキストで再実行し、同じ操作で同じ項目の不一致（または同じクラスの例外）が起きる候補を採用する。
削ったために後続の入力が仕様で無効になる候補は、実装に適用せずに捨てる。
1ステップずつの削除まで試し終えれば、同じ失敗を再現できる1ステップの削除は残らない。`shrink_runs:`（既定は200回）に達した場合は、その時点の操作列を返す。

`TestResult#inputs` は失敗に至る操作列で、`Tickets.test(binding, replay: result.inputs, initial: result.initial)` でそのまま再実行できる。
`TestResult#initial` は、そのケースの初期状態である。初期状態の候補が複数あるとき、ケースごとに seed で1つ選び、`setup` に渡す。
`matched_steps` は、`command` を実行して戻り値と状態の照合まで完了した回数である。

### 回帰テストの生成

`TestResult#to_regression_test` と `Trace#to_regression_test` は、失敗した操作列（と初期状態）を再実行する回帰テストのソースを返す。
不具合を直したあとも、同じ操作列が `:passed` になることを守る。

```ruby
puts result.to_regression_test(model: "Tickets", framework: :minitest) unless result.passed?
```

- 操作列は、seed ではなく、ソースに書き込む。`Trace` は JSON をそのまま埋め込む。
- `model:` は、テストの中で仕様を指す式、`binding:` は binding を作る式（既定は `"build_binding"`）。
- `framework:` は `:rspec`（既定）か `:minitest`。`expect:` を `:passed` 以外にすると、その状態を確かめる。
- ファイルは作らない。置く場所は利用者が決める。

### カバレッジ

`TestResult#coverage` は、テストが確実に通った仕様の状態と遷移を、到達可能な状態と遷移と比べる。
到達可能な状態と遷移は、`coverage` を呼んだときに探索する（`max_states:` と `max_time_ms:` で、その探索の状態数と時間の上限を指定できる。上限で打ち切ると `complete?` が偽になる）。
対象の操作は、`test` の `actions:` と同じである。

```ruby
result = Tickets.test(binding, cases: 10, steps: 2, seed: 42)
puts result.coverage
```

```text
Coverage:
  states: 4/4 (100.0%)
  transitions: 6/8 (75.0%)
  purchase: 14 steps, transitions 4/5 (80.0%)
  cancel: 6 steps, transitions 2/3 (66.7%)
  覆っていない遷移（2 件）:
    purchase(quantity: 1) from {"sold":1}
    cancel() from {"sold":3}
```

| メソッド | 内容 |
|---|---|
| `states`、`transitions` | 覆った数と到達可能な数（`covered`、`reachable`、`ratio`） |
| `actions` | 操作ごとの、実行したステップ数（`steps`）と、その操作の遷移のカバレッジ（`transitions`） |
| `uncovered`、`uncovered_count` | 覆っていない遷移（先頭20件）と、その数 |
| `ambiguous_steps` | 遷移が1つに定まらなかったステップの数 |
| `complete?` | 到達可能な状態と遷移をすべて数えたか |

数えるのは、確実に通ったと分かる状態と遷移だけである。
候補が複数ある状態や、応答を説明できる遷移が複数あるステップ（観測しない状態変数や、注入しない内部選択による）は数えない。
そのため、部分観測や非決定性のある仕様では、実装が実際に通った数より少なく数えることはあっても、多く数えることはない。
失敗した操作列の縮小で行う再実行は、カバレッジに数えない。

仕様の状態と遷移をすべて覆っても、実装の全経路を検査したことにはならない。
同じ仕様の状態に至る異なる操作列が、実装の内部状態に異なる影響を与えることがある（仕様書 §11.3）。

### テスト経路

`test_paths` は、到達可能な状態と入力の組を覆う操作列を、仕様から作る。

```ruby
paths = Tickets.test_paths(binding, max_steps: 20)
Tickets.test(binding, paths: paths).assert_passed!
# 同じこと
Tickets.test(binding, paths: true, steps: 20).assert_passed!
```

まだ覆っていない組を探索順に1つずつ取り、その状態への最短の操作列にその入力を続け、さらに遷移先から覆っていない組を貪欲にたどって延ばす。
初期状態から `max_steps:` 以内で届かない組は覆わない。
オプションは `max_steps:`、`max_states:`（探索の状態数の上限）、`max_time_ms:`（探索の時間の上限）、`actions:` である。

結果は操作列の配列（`Fmspec::TestPaths`、`Array` の子）で、経路を作った探索の報告が付く。
`complete?` は到達可能な状態をすべて探索したかで、状態数か時間の上限、評価エラーで探索を打ち切ると偽になる。
`targets` は覆う対象（状態と入力の組で、有効な遷移があるもの）の数、`covered` は経路が覆った数である。
`complete?` が偽の経路は、到達可能な状態と入力の組の一部しか覆わない。
`test(paths:)` にそのまま渡すと、全経路が成功しても `:passed` にせず、`:inconclusive`（理由は `:incomplete_paths`）にする（失敗はそのまま報告する）。

入力は、公開引数と、binding が注入する内部選択の値である。
注入しない内部選択がある操作では、仕様が最初に列挙した遷移をたどる前提で操作列を作る。
実装が別の遷移を選んで操作列をたどれなくなったケースは、実装に適用せずに未完了（`:inconclusive`、理由は `:invalid_input`）とし、残りの操作列の実行を続ける。

### 純粋な遷移関数の実装

実装が、状態と入力から次の状態を返す純粋な関数として書かれていれば、`bind_function` と `test_function` で、実装の到達可能な状態をすべてたどって照合できる。
`test` が操作列を無作為に選ぶのに対し、`test_function` は、実装の各状態で、仕様が全候補で有効とする入力をすべて試す。

```ruby
Reader = Data.define(:phase, :remaining, :body) do
  def feed(byte) = ...  # [次の状態, 出力] を返す
end

binding = Frame.bind_function do
  initial { Reader.new(phase: :length, remaining: 0, body: [].freeze) }
  command(:feed) { |reader, byte:| reader.feed(byte) }
  observe(:phase) { |reader| reader.phase }
  observe(:remaining) { |reader| reader.remaining }
end
Frame.test_function(binding).assert_passed!
```

`bind_function` のブロックで使えるメソッドは `bind` と同じで、`setup` の代わりに `initial` を書く。
`initial` は実装の初期状態を返す。
`command` は状態と操作の引数を受け取り、遷移後の状態を返す。
操作が出力を宣言していれば、`[遷移後の状態, 出力]` を返す。
`observe` は、状態から仕様上の値を返す。
`teardown` と `process` は書けない。

実装の状態は、変更できない値（`Data` や、freeze した Struct など）で、`==` と `hash` で比べられるものにする。
`command` は渡された状態を書き換えず、新しい状態を返す。
freeze されていない状態を返すと、実行の誤り（`:execution_error`）になる。
入れ子の配列などの中身まで freeze されているかは確かめない。

同じ実装の状態と同じ候補集合の組は、1度だけたどる。
実装の状態が仕様にない情報（読みかけのバイト列など）を持っていれば、その情報で分かれた状態をすべてたどる。
仕様の状態を覆う `test_paths` と違い、仕様からは見えない実装の状態の不具合も見つかる。

オプションは次のとおりである。

| オプション | 意味 |
|---|---|
| `max_states:` | たどる状態（実装の状態と候補集合の組）の数の上限。既定は10000。超えると `:inconclusive`（理由は `:max_states`） |
| `max_depth:` | 初期状態からの操作の数の上限。超えると `:inconclusive`（理由は `:max_depth`） |
| `actions:` | 対象の操作の名前の配列 |
| `max_candidates:` | 候補状態の数の上限 |

結果は `test` と同じ `Fmspec::TestResult` である。
`cases` はたどった状態の数、`matched_steps` は照合した遷移の数で、失敗したときの `inputs` は、初期状態から失敗に至る最短の操作列である。
部分観測で、候補ごとに有効な入力が違い、全候補に共通する入力がない状態があれば、その先はたどらず、`:inconclusive`（理由は `:no_common_input`）になる。
照合の判定は `test` と同じく検証済みの中核が下す。
各状態から試す入力の列挙は、列挙した入力が全候補で有効であることは証明済みだが、有効な入力をすべて列挙することは証明の対象外である。
