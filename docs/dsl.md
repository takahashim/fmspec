# 仕様記述DSL

Rubyで状態遷移の仕様を書き、モデル検査を行うためのAPIを説明する。
設計の背景は[設計仕様書](ruby_model_checker_spec.md)§4にある。
DSLが生成するIRの形式と、検査の意味は [ir.md](ir.md) にある。

## 仕様の定義

```ruby
require "fmspec"

Tickets = Fmspec.define(:tickets) do
  state :sold, int(0..4), initial: 0
  constant :capacity, 3

  action :purchase, quantity: 1..2 do |s, quantity|
    guard s.sold + quantity <= s.capacity
    update sold: s.sold + quantity
  end

  action :cancel do |s|
    guard s.sold > 0
    update sold: s.sold - 1
  end

  invariant(:capacity_respected) { |s| s.sold <= s.capacity }
end

Tickets.check(max_states: 10_000).verified? # => true
```

`Fmspec.define` はブロックを一度だけ実行して型付きIRを組み立て、`Fmspec::Model` を返す。
検査のときにRubyのコードが呼ばれることはない。

ブロックに渡る `s` は**記号的な状態**である。
状態変数や定数を名前で参照すると、値ではなく**記号式**が返る。
記号式どうしの演算は、計算をせずに式を組み立てる。

`require "fmspec/dsl"` だけなら、native extensionを読み込まずに、仕様の定義とIRの生成（`Model#to_ir`）までを行える。
ただし、AST版の宣言（`invariant_ast`、`guard_ast` など）を含む仕様は、組み立てのときに中核の検査で構文木との対応を確かめるので、そのときに native extension を読み込む。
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

列挙型の値と複合型の値は、型が文脈から決まる位置ではRubyの値で書ける。
状態変数の初期値と更新、`eq` と `ne` の右辺、`ite` のもう一方の枝が型の決まった式である場合、`include?` や `put` などの要素の位置がこれにあたる。

```ruby
state :basket, set_of(item), initial: Set[]
state :holder, option(user), initial: nil
state :pos, record(x: int(0..2), y: int(0..2)), initial: { x: 0, y: 0 }

update pos: { x: s.pos[:x] + 1, y: s.pos[:y] }
guard s.holder.eq(nil)
```

型が決まらない位置では、列挙型の値を `result[:success]`、Optionの値を `some(x)`、`none(user)`、そのほかの複合型の値を `型.value(値)` と書く。
`ite` の両方の枝がRubyの値の場合がこれにあたる。
複合型のリテラルを型の決まらない位置に書くと、`Fmspec::BuildError` になる。

```ruby
seats = list_of(user, max: 2)
update seated: ite(s.seated[0].eq(out), seats.value([inn, s.seated[1]]), [s.seated[0], inn])
```

## 状態変数と定数

```ruby
state :sold, int(0..4), initial: 0
constant :capacity, 3
constant :menu, set_of(item), Set[:apple, :bread]
```

定数は、記号的な状態から状態変数と同じように参照できる。
複合型の定数は、型を添えて `constant(名前, 型, 値)` と書く。
トレーシング版の `invariant` や `action` では、IR の参照した位置にリテラルとして埋め込まれる。
`invariant_ast` では、名前付き定数の参照として出力する。

### 定数を変えた検査

`constant` は定数の値をRubyの値で返す。
状態の型やプロセスの数を、定数で決められる。

```ruby
Tickets = Fmspec.define(:tickets) do
  capacity = constant :capacity, 3
  state :sold, int(0..capacity + 1), initial: 0
  # ...
end

Tickets.with(capacity: 4).check.verified?
Tickets.sweep(capacity: 2..4).each { |values, result| puts "#{values} #{result.status}" }
Tickets.sweep(capacity: [2, 4]) { |model| model.check(deadlock: true) }
```

| 語彙 | 内容 |
|---|---|
| `Model#with(名前: 値, ...)` | `Fmspec.define` のブロックを、定数の値を上書きして実行し直し、新しいモデルを返す。これまでの上書きに重ねる |
| `Model#overrides` | 上書きした定数の値（Symbol から値への Hash） |
| `Model#sweep(名前: 候補, ...)` | 候補（範囲か配列）の直積の組み合わせごとに `with` で作り直して検査し、組み合わせと結果の対の配列を返す。ブロックを渡すと、作り直したモデルを受け取り、その戻り値を結果にする。既定は `check` |

上書きの値は、宣言した定数の型に合わなければならない。
宣言していない定数の上書きは `Fmspec::BuildError` になる。
`Fmspec.compose` で合成した仕様は作り直せない。合成する前の仕様を `with` で作り直してから合成する。

組み合わせごとにIRが違うので、`model_digest` も違う。
ある値のモデルの証明書やトレースを別の値のモデルに渡すと、判定ゲートは拒否する。
各結果は、その値のモデルについての判定であり、定数のほかの値については何も主張しない。

初期値の候補を `initial_in:` に並べると、状態変数ごとの候補の組み合わせがすべて初期状態になる。
候補は値の配列か範囲で書く。
`bool`、`int`、`enum` の型を書くと、その型の値すべてが候補になる。
`initially` のブロックは記号的な状態を受け取り、Bool の式を返す。
組み合わせのうち、この式が真になるものだけが初期状態として残る。

```ruby
color = enum(:color, :red, :green)
state :a, color, initial_in: color
state :b, color, initial_in: color
state :n, int(0..2), initial_in: 0..1
initially { |s| s.a.ne(s.b) }
```

この例の初期状態は、`a` と `b` の色が異なり、`n` が 0 か 1 の4つである。
検査はすべての初期状態から探索し、トレースの `initial` に開始状態を記録する。

`ghost :charges, int(0..2), initial: 0` は、履歴を記録するための補助状態（Ghost State）を宣言する。
モデル検査では `state` と同じで、`Model#ghosts` で名前を取り出せる。
使い方は [rails.md](rails.md) にある。

## 操作

```ruby
action :purchase, quantity: 1..2 do |s, quantity|
  guard s.sold + quantity <= s.capacity
  update sold: s.sold + quantity
end
```

キーワード引数は**公開引数**で、値はそのドメイン（型、または整数の範囲）である。
ドメインに、記号的な状態（と、それより前の引数）を受け取ってSetかListの式を返すlambdaを書くと、引数はその要素から選ばれる（**動的ドメイン**）。
引数の型は、要素の型になる。

```ruby
action :seat, u: ->(s) { s.waiting } do |s, u|
  update waiting: s.waiting.delete(u), seated: s.seated.push(u)
end

action :swap, out: ->(s) { s.seated }, inn: ->(s, out) { s.waiting.delete(out) } do |s, out, inn|
  # ...
end
```
ブロックは、記号的な状態と、各引数の記号式を受け取る。

| 語彙 | 意味 |
|---|---|
| `guard 式` | 遷移の有効性。複数書くと、すべてが真のときに有効になる。省略すれば常に有効 |
| `update 名前: 式, ...` | 状態更新。同時代入で、式は遷移前の状態で評価する。書かなかった変数は維持する |
| `unchanged` | 状態を変えないことの明示 |
| `choose(:名前, 型)` | 内部選択を宣言し、その値の記号式を返す。型の代わりにSetかListの式を渡すと、その要素から選ぶ |
| `returns 式` | 出力。型は式から決まる。整数の出力に範囲を付けるときは `returns 式, int(0..3)` と書く。出力の型は bool、整数、列挙型に限る |
| `ensures(:名前) { \|after, result\| 式 }` | 遷移契約。この操作のすべての有効な遷移で成り立つべき事後条件 |
| `preserves :名前, ...` | 指定した状態変数がこの操作で変わらない、という遷移契約 |

`ensures` のブロックは、遷移後の記号的な状態と、出力の記号式を受け取る。
遷移前の状態と引数は、操作のブロックの変数をそのまま使う。

内部選択は、同じ公開入力に対する複数の許容結果を表す。
次の操作は、同じ `id` に対して `success` と `forbidden` のどちらも返しうる。

```ruby
action :request, id: 7..7 do |_s, _id|
  allowed = choose(:allowed, bool)
  returns ite(allowed, :success, :forbidden), result
  ensures(:succeeds) { |_after, out| out.eq(:success) }
end
```

### 受理と拒否

無効なguardは「実装が拒否すること」の仕様にならない。
拒否を検査する場合は、拒否も有効な遷移として書く。
`accept_if` は業務上の受理条件を宣言し、`on_accept` と `on_reject` が受理と拒否それぞれの更新と出力を書く。

```ruby
action :cancel, user: 0..1 do |s, user|
  accept_if s.owner.eq(user) & s.order.eq(:open)
  on_accept do
    update order: :cancelled
    returns :success
  end
  on_reject do
    unchanged
    returns :forbidden
  end
end
```

この操作は1つの操作としてIRになる。
`order` の更新は `ite(受理条件, :cancelled, order)`、出力は `ite(受理条件, :success, :forbidden)` である。
`guard` と違い、受理条件が偽でも遷移は有効で、状態と出力が検査の対象になる。

仕様書§12.1の `requires`、`modifies` は未実装である。

## 不変条件と終端条件

```ruby
invariant(:capacity_respected) { |s| s.sold <= s.capacity }
terminal { |s| s.sold.eq(s.capacity) }
```

`terminal` が真になる状態は、有効な遷移がなくてもデッドロックとみなさない。

### AST から作る不変条件（試行）

`invariant_ast` は、ブロックを実行せず、Prismが解析した構文木から不変条件の式を作る。
`invariant` のブロックは構築時に実行するので、ブロックから呼んだヘルパーの中で `if` や `&&` を記号式に使うと、Rubyが構築時の値で分岐して、書いたつもりの条件が式に残らないおそれがある。
`invariant_ast` はブロックを実行しないので、このおそれがない。
外側の `Fmspec.define` のブロックは、これまでどおりRubyとして実行する。
トレーシング版で書いた仕様をAST版に書き直す手順は、[ast_migration.md](ast_migration.md) にまとめた。

```ruby
Tickets = Fmspec.define(:tickets) do
  state :sold, int(0..4), initial: 0
  constant :capacity, 3

  invariant_ast(:within_capacity) do |s|
    s.sold >= 0 && s.sold <= s.capacity
  end
end
```

ブロックは通常の位置引数を1つ受け取り、本体は式1つで、Boolを返す。
引数名は任意である。
使える構文は次の表のものに限る。
複合型の演算の意味は、「複合型の式」の同じ名前のメソッドと同じである。

| 構文 | 意味 |
|---|---|
| 整数リテラル、`true`、`false` | 値。整数は符号付き64ビットの範囲内 |
| `s.name` | 状態変数か定数 |
| `(式)` | 内側の式 |
| `a + b`、`a - b`、`a * b`、`a / b`、`a % b` | 整数の演算 |
| `a < b`、`a <= b`、`a > b`、`a >= b` | 整数の比較 |
| `-a` | 整数の符号の反転。IRでは `0 - a` |
| `a == b`、`a != b` | 同じ型どうしの等価性 |
| `a && b`、`a \|\| b`、`!a` | 論理積、論理和、否定。左から評価し、結果が決まれば右を評価しない |
| `ite(条件, x, y)` | 条件式。選ばれた枝だけを評価する |
| `implies(a, b)` | 含意。`a` が偽なら `b` を評価しない |
| `all(a, b, c, ...)`、`any(a, b, c, ...)` | 3個以上の式の論理積と論理和。左から評価し、結果が決まれば残りを評価しない。2個は `&&` と `\|\|` で、1個は式そのもので書く |
| `x[k]` | Mapのキーの値、Listの要素、Recordのフィールド（`r[:name]`）、Tupleの要素（`t[0]`） |
| `o.some?`、`o.none?` | Optionの値の有無 |
| `c.include?(x)`、`c.empty?` | SetかListの要素か、Set、Map、Listが空か |
| `some(x)`、`[a, b]` | Optionの値と、Tupleの値 |
| `forall(範囲) { \|x\| 式 }`、`exists(範囲) { \|x\| 式 }` | 量化。範囲は型（`:color`、`bool`、`int(0..3)`、`option(型)`）か、Set、Map（キー）、Listの式 |
| `s.プロセス[番号].name` | プロセスのインスタンスの状態。番号は、整数リテラル、プロセスのブロックの引数（自分の番号）、整数の構築時の値で書く |
| `s.プロセス.all? { \|w, i\| 式 }`、`any?`、`count` | インスタンスのすべてで真、どれかで真、真になるインスタンスの数 |
| `名前(x, ...)` | `define_ast` で定義した式（下の「式の定義」） |

書き方は `invariant` のブロックと違う。
等価性は `==` と `!=` で、論理演算は `&&`、`||`、`!` で書く。
含意は `implies(a, b)` で、量化は `forall` と `exists` で書く。
`eq`、`ne`、`not_`、`&`、`|`、`a.implies(b)`、Setなどの `all?` と `any?` は使えない。

Enumのラベルは、シンボルリテラルで書く。
Tupleの値は配列リテラルで、Recordの値はHashリテラル（`{ x: 1, tag: :red }`）で、Setの値は `Set[a, ...]` で書く。
Recordの値には、型のフィールドをすべて、1度ずつ書く（書く順は問わない）。
値のないOptionは `nil` で書く。
Mapの値はまだリテラルで書けない。
どれも、相手から型が決まる場所（`==` と `!=` のオペランド、Mapの添字、`include?` の引数、もう一方が式の `ite` の枝）にだけ書ける。
`ite` の両方の枝がリテラルの場合は、その `ite` 全体の相手から型が決まる（`ite(c, :red, :green) == s.light` など）。

```ruby
status = enum(:status, :open, :closed)
state :status, status, initial: :open
state :pending, int(0..3), initial: 0
constant :empty, 0

invariant_ast(:closed_is_empty) { |s| s.status != :closed || s.pending == s.empty }
```

量化の範囲には、型か、Set、Map、Listの式を書く。
型は、Enumの名前のシンボル（`forall(:rm)`）、`bool`、`int(下限..上限)`、`option(型)` で書き、その型のすべての値をたどる。
`int` の範囲は両端を含む `..` で書き、両端には整数リテラル、プロセスのブロックの引数、整数の構築時の値を書ける（`forall(int(0..n - 1))` のような式は書けないので、`last = n - 1` を構築時に求めて `int(0..last)` と書く）。
`option` の中には、Enumの名前、`bool`、`int` を書ける。
`invariant` のように、型を入れたローカル変数は書けない。
同じ理由で、トレーシング版の `型[:ラベル]` と `none(型)` も書けず、ラベルはシンボルだけで、値のないOptionは `nil` で書く（型は相手から決まる）。
有界Intの型には名前がないので、その型をキーにするMapがあれば、Mapのキーをたどる。

```ruby
node = enum(:node, :n1, :n2)
state :cache, map_of(node, enum(:line, :invalid, :shared, :exclusive)), initial: { n1: :invalid, n2: :invalid }

invariant_ast(:coherence) do |s|
  forall(:node) do |i|
    forall(:node) { |j| implies(i != j && s.cache[i] == :exclusive, s.cache[j] == :invalid) }
  end
end
```

プロセスのインスタンスにわたる条件は、`s.プロセス.all?`、`any?`、`count` で書く。
ブロックの第1引数はインスタンスで、`w.pc`、`w.done`、`w.ローカル変数` の形で使う。
第2引数は省略でき、書くとインスタンスの番号になる。
インスタンスの数だけ本体を並べた式になり、番号順に評価して、結果が決まれば残りを評価しない。

```ruby
invariant_ast(:all_done_or_waiting) { |s| s.worker.all? { |w| w.done || w.pc == :wait } }
invariant_ast(:no_message_lost) { |s| s.queue + s.worker.count { |w| w.holding } + s.acked == s.messages }
```

外側のRubyの値は、`constant` で宣言して `s.名前` で参照する。
定数はIRで名前参照にするので、`Model#with` で作り直したモデルでは、そのモデルで宣言された値で評価される。

ブロックの外のローカル変数とRubyの定数（`MESSAGES` のように名前だけで書いたもの）は、値が整数、シンボル、`true`、`false`、`nil` か、`nil` 以外のそれらを要素とするSetか、キーがシンボルで値がそれら（Set を除く）の Hash なら参照できる。
`nil` は値のない Option に、Hash は Record の値になる。
これを**構築時の値**と呼ぶ。
構築時の値は、ブロックを変換する時点の値を読み、リテラルとして埋め込む。
ループの変数（`[1, 2].each do |by| ... end` の `by`）のように、ブロックごとに違う値を書くのに使う。
値は宣言の記録に添えられ、中核は、IRがその値のリテラルであることを確かめる。

```ruby
limit = 3
[[:inc, 1], [:add2, 2]].each do |name, by|
  action name do |s|
    guard_ast { s.n + by <= limit }
    update_ast(:n) { s.n + by }
  end
end
```

- `Fmspec.define` のブロックの中で2回以上代入するローカル変数は参照できない。読んだ値が、名前を定義した1回の代入の値であるようにするためである。
- 値が式（`poured = s.n + 1` のような、操作の中の中間の値）や文字列のローカル変数は参照できない。操作の中の中間の値には、`let_ast` で名前を付ける（下の `ensures_ast` の後の段落）。
- 型を入れたローカル変数（`rm = enum(...)`）は参照できない。型は名前のシンボルで書き、値はリテラルで書く（`型.value(値)` は使えない）。
- `Fmspec::LIMIT` のような `A::B` の形の定数は参照できない。

式の一部に名前を付けて使い回すには、`define_ast` で**式の定義**を書く。
`define_ast(:名前) { |引数, ...| 式 }` は `Fmspec.define` のブロックに書き、式ブロックの中で `名前(式, ...)` と呼ぶ。
呼び出しは、本体の引数の参照を、呼び出しの引数の式に置き換えた式を表す。
ブロックは実行せず、本体の構文木を呼び出しの位置で変換する。
トレーシング版で式に名前を付ける lambda（`ready = ->(c) { ... }` と `ready.(s.in)`）は、AST版では使えない。

```ruby
define_ast(:ready) { |c| c[:rdy] == c[:ack] }
define_ast(:sent) { |c, m| { val: m, rdy: 1 - c[:rdy], ack: c[:ack] } }

action :send, msg: int(0..2) do |s, msg|
  guard_ast { ready(s.in) }
  update_ast(:in) { sent(s.in, msg) }
end
```

- 本体は式1つで、閉じている。参照できるのは、定義の引数と、本体の中のブロックの引数（量化の束縛変数など）だけである。状態は、`s.in` のような状態変数の値を引数で渡す。Rubyの定数は、`Set[...]` の `Set` だけを書ける。
- 本体からは、それより前に定義したものだけを呼べる。自分自身は呼べない。
- 本体の中のブロックの引数は、定義の引数とも、呼び出しの引数の式に現れる名前とも重ならないようにする。重なると、展開で名前が捕まるので拒否する（`forall(:node) { |j| other(j) }` の `other` の本体が `|j|` を束縛する場合など）。
- 定義の名前は、`ite` や `forall` のような式の関数の名前と、`int`、`bool`、`option` のような型の名前にはできない。同じ名前を2度定義することもできない。
- 定義の引数の式や let の本体の量化が、展開で定義の本体の量化の中に入るとき、両方の束縛変数の名前が同じなら拒否する（`f(f(true))` で、`f` の本体が `forall(:color) { |c| a }` の場合など）。

中核は、式ブロックで使った定義の記録で宣言の構文木を展開し、展開した木と作った式が対応することを確かめる。

表にない構文は、構築時の `Fmspec::BuildError` になる。
Rubyのヘルパーや lambda の呼び出し、`if`、条件演算子、代入、`A::B` の形の定数の参照がこれにあたる。
エラーには、不変条件名と、ファイルの行と列が付く。

宣言の書き方には、次の制限がある。

- 名前はシンボルリテラルで書く。変数に入れた名前や、ループの中で作った名前は使えない。
- ブロックは `invariant_ast` に直接付ける。別に作った Proc を `&` で渡すことや、`send`、別名、ラッパーのメソッドを経由することはできない。
- ブロックは、`Fmspec.define` のブロックと同じファイルに書く。`eval` した文字列の中には書けない。

`Fmspec.define` は、呼ばれた時点でソースファイルを読み、その内容から式を作る。
`Model#with` と `Model#sweep` で作り直すときも、最初に読んだ内容を使う。
定義の後でファイルを書き換えても、作り直したモデルの式は変わらない。

仕様をプログラムで組み立てるときは、次の2つの書き方がある。

- 同じファイルの中のループで、操作の名前と構築時の値を変える。`directions.each { |dx, dy| action :"move_#{tag}" do ... end }` のように、操作の名前は式で作れ、式ブロックはループの変数 `dx` を構築時の値として読む。
- 式の形そのものをデータから作るなら、AST版のソースを文字列で組み立ててファイルに書き、そのファイルを `load` する。

```ruby
path = File.join(dir, "generated.rb")
File.write(path, source) # source は Fmspec.define(...) do ... end を含む Ruby のソース
load path
```

式の木を直接受け取る生成用の入口は用意していない。

モデルを組み立てるたびに、構文木と作った式が対応することを、中核の検証済みの検査で確かめる。
対応しなければ、変換器の誤りとして `Fmspec::InternalError` になる。
`invariant_ast` が受け付ける構文には、すべて対応を定めている。
プロセスの状態（`s.worker[0].pc`、`s.worker.all? { ... }` など）を含む宣言では、インスタンスの数がモデルの状態変数と合うことも確かめる。
宣言ごとの結果は `Model#ast_checks` で読める（値はどれも `"verified"`）。
変換器が受け付けた構文は、すべて中核が対応を定めている。
対応しない宣言や、中核が対応を定めていない構文として扱った宣言があれば、変換器の誤りか、変換器と中核の受理文法のずれなので、モデルを組み立てずに内部エラーにする。
キーは不変条件の名前で、終端条件はシンボル `:terminal`、初期条件は `:initial`、有界応答性のトリガーと応答は `[:trigger, "名前"]` と `[:response, "名前"]`、公開引数の動的ドメインは `[:domain, "操作の名前", 引数の番号]`、内部選択の動的ドメインは `[:choice, "操作の名前", 内部選択の番号]`、操作の guard は `[:guard, "操作の名前"]`、更新式は `[:update, "操作の名前", "状態変数の名前"]`、出力は `[:output, "操作の名前"]`、プロセスのステップの `goto_ast` は `[:goto, "操作の名前"]`、遷移契約は `[:contract, "遷移契約の名前"]` である。

終端条件も、同じ書き方の `terminal_ast` で書ける。
ブロックの書き方と受け付ける構文は `invariant_ast` と同じで、`terminal` と合わせて1つだけ書ける。

```ruby
terminal_ast { |s| s.sold == s.capacity }
```

初期条件も、同じ書き方の `initially_ast` で書ける。
`initially` と合わせて1つだけ書ける。

```ruby
initially_ast { |s| s.ack == s.rdy }
```

内部選択の動的ドメインは、`choose(:i, domain_ast { s.unchecked })` と書ける。
ブロックは `guard_ast` と同じく引数を取らず、それより前の内部選択を代入した局所変数も参照できる。

公開引数の動的ドメインは、lambda の代わりに `domain_ast` のブロックで書ける。
ブロックは状態と、それより前の公開引数を受け取り、Set か List の式を返す。

```ruby
action :swap, out: domain_ast { |s| s.seated }, inn: domain_ast { |s, out| s.waiting.delete(out) } do |s, out, inn|
  # ...
end
```

操作の guard は、`guard_ast` で書ける。
ブロックは引数を取らず、操作のブロックの引数（状態と公開引数）を、その名前のまま参照する。
内部選択は、選択と同じ名前の局所変数に代入して参照する。

```ruby
action :purchase, quantity: 1..2 do |s, quantity|
  allowed = choose(:allowed, bool)
  guard_ast { s.sold + quantity <= s.capacity && allowed }
  update sold: s.sold + quantity
end
```

`guard_ast` には、次の制限がある。

- 操作のブロックに直接書く。ほかのブロックの中や、別のメソッドからは呼べない。
- 同じ操作の中で `guard` と一緒には書けない。複数書くと、書いた順の論理積になる。
- 参照できる外側の名前は、操作のブロックの引数と、`名前 = choose(:名前, 型)` の形で一度だけ代入した局所変数と、構築時の値に限る。操作のブロックの中で引数に代入していると拒否する。

更新式、出力、受理条件も、同じ書き方の `update_ast`、`returns_ast`、`accept_if_ast` で書ける。
`update_ast(:sold) { 式 }` は `update sold: 式` と、`returns_ast(型) { 式 }` は `returns 式, 型` と同じである（型は省略できる）。

```ruby
action :purchase, quantity: 1..2 do |s, quantity|
  allowed = choose(:allowed, bool)
  accept_if_ast { s.sold + quantity <= s.capacity && allowed }
  on_accept do
    update_ast(:sold) { s.sold + quantity }
    returns_ast { true }
  end
  on_reject do
    returns_ast { false }
  end
end
```

- `update_ast` の引数は、更新する状態変数の名前のシンボルリテラル1つである。
- `update_ast` と `returns_ast` は、操作のブロックか、その中の `on_accept` と `on_reject` のブロックに直接書く。
- `on_accept` と `on_reject` の中に書くには、受理条件を `accept_if_ast` で書く。`accept_if_ast` を書いた操作の `on_accept` と `on_reject` では、`update` と `returns` は使えない。受理と拒否の枝は、受理条件と合わせて1つの条件式として確かめるからである。

遷移契約は、`ensures_ast` で書ける。
ブロックは、遷移後の状態と、出力を宣言した操作なら出力を引数に取る。
遷移前の状態、公開引数、内部選択は、`guard_ast` と同じく操作のブロックの名前で参照する。

```ruby
action :purchase, quantity: 1..2 do |s, quantity|
  update sold: s.sold + quantity
  returns true
  ensures_ast(:sold_grows) { |t, ok| ok && t.sold == s.sold + quantity }
end
```

- 遷移後の状態は `t.名前` で状態変数と定数を参照する。遷移後の状態から、プロセスの状態は参照できない。
- ブロックの引数の名前は、操作のブロックの引数や内部選択の局所変数と重ねられない。

操作の中の式に名前を付けるには、`let_ast` を使う。
`名前 = let_ast { 式 }` を操作のブロックの文として書くと、後に書く式ブロックの中で、その名前を式として参照できる。
参照は、名前を let の式に置き換えた式を表す。
let の式は、参照した位置で変換するので、型は参照した位置で決まる（`ite(c, :a, :b)` のような、相手から型が決まる式も書ける）。

```ruby
action :purchase, quantity: 1..2 do |s, quantity|
  extra = choose(:extra, int(0..1))
  total = let_ast { s.sold + quantity }
  more = let_ast { total + extra }
  guard_ast { more <= s.capacity }
  update_ast(:sold) { more }
end
```

- ブロックの書き方は `guard_ast` と同じで、操作のブロック（プロセスでは `step` のブロック）に直接書く。`on_accept` と `on_reject` の中には書けない。
- let の式は、操作のブロックの引数、内部選択の局所変数、構築時の値と、それより前の let を参照できる。自分の名前は参照できない。
- let の式には、ブロック（量化や繰り返し）を書けない。
- let の名前には一度だけ代入する。式ブロックの中のブロックの引数は、let の名前と重ねられない。
- `let_ast` は `nil` を返す。let の名前は、式ブロック（`guard_ast` など）の中だけで参照でき、トレーシング版の式（`guard` など）には使えない。

中核は、記録に添えた let の式を、宣言の構文木の参照に代入してから（定義の展開より前に）IRと照らす。

これは試験的なAPIである。
`invariant` と混在でき、重複した名前は従来どおり拒否される。
`min`、`max` と、複合型のメソッド（`size`、`first`、`last`、`pop`、`shift`、`unwrap`、`keys`、`add`、`push`、`delete`、`key?`、`put`、`union`、`intersection`、`difference`、`subset?`）は書ける。
集合の演算は、演算子（`|`、`&`、`-`、`<=`）ではなくメソッドの名前で書く。
不変条件の中の `let`、複合型の量化（`c.all? { |x| ... }` など）には、まだ対応していない。
合成のブロックの書き方は「モデル合成」の節にある。
設計は [plans/invariant_ast.md](plans/invariant_ast.md) にある。

## 式

| 書き方 | 意味 |
|---|---|
| `a + b`、`a - b`、`a * b`、`-a` | 整数の演算。64ビット整数に収まらなければ評価エラー |
| `a < b`、`a <= b`、`a > b`、`a >= b` | 整数の比較 |
| `a.eq(b)`、`a.ne(b)` | 同じ型どうしの等価性 |
| `a & b`、`a \| b` | 論理積、論理和。左から評価し、結果が決まれば右を評価しない |
| `a.not_` | 否定 |
| `a.implies(b)` | 含意。`a` が偽なら `b` を評価しない |
| `ite(条件, x, y)` | 条件式。選ばれた枝だけを評価する |
| `min(a, b)`、`max(a, b)` | 整数の小さいほう、大きいほう。`min(s.n + 1, 2)` は2で飽和する増分になる |
| `all(a, b, ...)`、`any(a, b, ...)` | 記述順に評価し、結果が決まれば打ち切る |
| `a / b`、`a % b` | 床除算と、その剰余（Rubyの整数と同じ）。`b` が0なら評価エラー |
| `let(式) { \|x\| 本体 }` | 式を一度だけ評価して、本体に渡す |
| `forall(集合か型) { \|x\| 式 }`、`exists(...)` | 量化。集合は `set_of`、`map_of`（キー）、`list_of` の式で、型ならそのすべての値をたどる |

`&` と `|` はRubyの比較演算子より優先順位が高いので、両辺を括弧で囲む。

```ruby
guard (s.sold > 0) & (s.sold < 3)
```

`ite`、`all`、`any`、`implies`、`not_` は、定義の外では `Fmspec.ite(...)` のように呼べる。

### 複合型の式

複合型の値の式は、RubyのArray、Hash、Setに似たメソッドを持つ。
どのメソッドも新しい値の式を返し、元の値を変えない。
`s.queue.push(x)` は、`x` を末尾に加えた列の式であり、`update queue: s.queue.push(x)` で状態を更新する。

| 型 | 書き方 | 意味 |
|---|---|---|
| tuple | `t[0]` | 要素。位置は整数のリテラル |
| record | `r[:x]` | フィールド |
| option | `o.some?`、`o.none?`、`o.unwrap` | 値の有無と、値。値がなければ `unwrap` は評価エラー |
| set_of | `s.include?(x)`、`s.add(x)`、`s.delete(x)` | 要素か、要素を加えたSet、除いたSet |
| set_of | `a \| b`（`a + b`）、`a & b`、`a - b`、`a <= b` | 和、共通部分、差、部分集合。`union`、`intersection`、`difference`、`subset?` とも書ける |
| map_of | `m[k]`、`m.key?(k)`、`m.put(k, v)`、`m.delete(k)`、`m.keys` | キーの値、キーの有無、キーに値を置いたMap、キーを除いたMap、キーのSet。キーがなければ `m[k]` は評価エラー |
| list_of | `l[i]`、`l.first`、`l.last`、`l.include?(x)` | 要素。範囲外や空なら評価エラー |
| list_of | `l.push(x)`、`l.pop`、`l.shift` | 末尾に加えたList、末尾、先頭を除いたList。満杯や空なら評価エラー |
| 共通 | `c.size`、`c.empty?`、`c.all? { \|x\| ... }`、`c.any? { \|x\| ... }` | 要素の数、空か、量化。map_of ではキーについて |

Setの要素、Mapのキーと値、Listの要素に、型に属さない値を置くと評価エラーになる。
`include?` と `key?` は、型に属さない値には偽を返す。

```ruby
item = enum(:item, :apple, :bread, :milk)
state :items, set_of(item), initial: Set[]

action :add, x: item do |s, x|
  guard s.items.include?(x).not_
  update items: s.items.add(x)
end

invariant(:small) { |s| s.items.size <= 2 }
invariant(:no_milk_alone) { |s| s.items.include?(:milk).implies(s.items.any? { |y| y.ne(:milk) }) }
```

## 記号ブロックで使えない構文

この節の制限は、ブロックを実行して式を作るトレーシング版の語彙に適用します。
`invariant_ast` はブロックを実行しないため、`==`、`!=`、`&&`、`||`、`!` を前節の表どおりに変換できます。

記号ブロック（`action`、`step`、`advance`、`invariant`、`holds`、`terminal`、`trigger`、`response`、`ensures`、`on_accept`、`on_reject` のブロック）の中で、次の構文は使えない。

| 構文 | 代わりに使うもの |
|---|---|
| `if`、`unless`、条件演算子、`case` | `ite` |
| `&&`、`and` | `&` |
| `\|\|`、`or` | `\|` |
| `!`、`not` | `not_` |
| `==`、`!=` | `eq`、`ne` |
| `while`、`until` | なし |
| Rubyの `Array` や `Range` の `all?`、`any?`（`(0..2).all? { ... }`、`[...].map { ... }.any?`） | `all(*...)`、`any(*...)`、`forall`、`exists` |
| `one?`、ブロック付きの `select`、`reject`、`find`、`count`、`partition`、`min_by` など | `forall`、`exists`。集合は記号ブロックの外で求める |
| Rubyの `Array`、`Hash`、`Set`、`Range` のリテラルの `include?`、`member?`、`key?` | `set_of(型).value(...)` の `include?`、`eq` |
| `nil?` | Optionの式の `none?` |
| `eql?`、`equal?` | `eq` |

記号式はRubyの値としては常に真である。
`s.sold > 2 ? 0 : 1` と書くと、Rubyは仕様の構築時に `0` を選び、条件は式に残らない。
`s.sold == 0` は、式ではなく `false` になる。
Rubyの `Enumerable` の `all?` や `select` も、ブロックが返す記号式を真と読むので、条件は式に残らない。
`Set[0, 1].include?(s.n)` は、記号式と要素を比べられないので、つねに偽になる。
こうした誤りを防ぐために、`Fmspec.define` は記号ブロックのソースをPrismで読み、上の構文があれば `Fmspec::BuildError` で拒否する。

この検査には次の性質がある。

- 記号ブロックの中の構文すべてが対象で、記号式に使っているかどうかは区別しない。静的な分岐や繰り返しは、記号ブロックの外に書く。
- ブロックから呼ぶメソッドの中は見ない。`==`、`!=`、`!` は記号式の演算子が実行時に拒否するが、メソッドの中の `if` や `&&` は検出できない。
- `all?`、`any?`、`include?` は、記号式にもある。Rubyのリテラルの `Array`、`Hash`、`Range`、`Set[...]` と、`map` や `select` などの結果に対する呼び出しだけを拒否する。変数に入れたRubyの配列の `all?` は、記号式と区別できないので検出できない。
- ソースを読めないブロック（`eval` した文字列の中など）は検査できないので拒否する。
- 同じ行で始まるブロックが複数あれば、すべて検査する。

式を書いても、その結果が使われなければ仕様に残らない。
記号ブロックの中で、記号式の演算やメソッドの呼び出し、`ite` や `all` などの関数の呼び出し、リテラル、変数の読み出しだけの文は、次の場合に `Fmspec::BuildError` で拒否する。

| ブロック | 拒否する文 | 典型的な誤り |
|---|---|---|
| `action`、`step`、`advance`、`on_accept`、`on_reject` | 式だけの文（最後の文を含む） | `guard` の書き忘れ（`s.n < 3` だけの行） |
| `invariant`、`terminal`、`initially`、`ensures`、`holds` など | 最後の文より前の、式だけの文 | 条件を2行に分けて書く（ブロックの値は最後の式だけ） |

```ruby
action :buy do |s|
  s.stock > 0              # 拒否する。guard s.stock > 0 と書く
  update stock: s.stock - 1
end

invariant(:bounded) do |s|
  s.n >= 0                 # 拒否する。(s.n >= 0) & (s.n <= 3) と書く
  s.n <= 3
end
```

代入（`x = s.n + 1`）と、ヘルパーの lambda やメソッドの呼び出しは、効果を持つかもしれないので拒否しない。
文の検査はブロックの最上位の文だけが対象で、中の Ruby のブロック（`map` など）の文は調べない。
同じ行で始まるブロックが複数あるときは、ブロックの引数の名前で対象のブロックを1つに決められる場合だけ、文を検査する。

Rubyの `true`、`false`、`nil` の `&`、`|`、`^` に記号式を渡すと（`true & s.on`、`(x ? false : true) & 記号式`）、
Rubyの真偽値の演算になり、記号式は式に残らない。
これは記号ブロックの外のヘルパー（lambda やメソッド）でも起きるので、構文検査ではなく、実行時に `Fmspec::BuildError` で拒否する。
記号式を左に書くか（`s.on & true`）、`all(...)` や `any(...)` を使う。

## モデル合成

`Fmspec.compose` は、複数の仕様を1つの仕様に合成する（仕様書 §12.5）。
キーワードの名前が、各仕様の**名前空間**の接頭辞になる。

```ruby
Shop = Fmspec.compose(:shop, stock: Stock, payment: Payment) do
  sync :checkout, stock: :reserve, payment: :charge
  sync :cancel, stock: :release, payment: :refund
  invariant_ast(:charged_for_reserved) { |s| s.payment.charged == s.stock.reserved }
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

ブロックの中では、次の語彙を使える。

| 語彙 | 内容 |
|---|---|
| `sync(名前, 接頭辞: 操作, ...)` | 各仕様の操作を、1つの操作に同期させる |
| `invariant(名前) { \|s\| ... }` | 仕様をまたぐ状態不変条件 |
| `initially { \|s\| ... }` | 仕様をまたぐ初期条件 |
| `terminal { \|s\| ... }` | 終端条件の既定を置き換える |
| `invariant_ast(名前) { \|s\| ... }`、`initially_ast { \|s\| ... }`、`terminal_ast { \|s\| ... }` | 上の3つのAST版 |

記号的な状態 `s` からは、`s.stock.reserved` のように接頭辞で各仕様の状態変数を参照する。
AST版では、`s.stock.reserved` は合成したIRの状態変数 `stock.reserved` の参照になり、中核は構文木とIRの対応を確かめる。
接頭辞だけ（`s.stock`）や、引数を付けた参照（`s.stock.reserved(1)`）は `Fmspec::BuildError` になる。
AST版のブロックでは、各仕様の `define_ast` の定義は使えない。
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
    step(:load) { |s| update seen: s.count }
    step(:store) { |s| update count: s.seen + 1 }
  end

  invariant(:no_lost_update) { |s| implies(s.incr[0].done & s.incr[1].done, s.count.eq(2)) }
end

Counter.check.trace.steps.map(&:action)
# => [:"incr[0].load", :"incr[1].load", :"incr[0].store", :"incr[1].store"]
```

`process(名前, count: n)` のブロックは、インスタンスごとに、インスタンスの番号（0から）を受け取って実行する普通のRubyである。
番号でローカル変数の初期値やステップの中身を変えてよいが、ステップの名前と順序はインスタンスごとに同じにする。

| 語彙 | 内容 |
|---|---|
| `local(名前, 型, initial: 値)` | ローカル変数。`initial_in:` も書ける。状態変数や定数と同じ名前は使えない |
| `step(名前) { \|s\| ... }` | ステップ。ブロックは記号ブロックで、`action` のブロックと同じ語彙（`guard`、`update`、`choose`、`returns`、`accept_if`、`ensures` など）に加えて `goto` を使える。公開引数は持たない |
| `goto(ステップ, 条件)` | 次に実行するステップを変える。条件を省略すると常に変える。`goto :done` でプロセスを終える。複数書くと、書いた順に条件を調べ、最初に真になった `goto` の行き先に進む |

仕様は、基本のIRに次のように展開する（仕様書 §12.6）。

- インスタンスごとに、**プログラムカウンタ** `incr[0].pc` とローカル変数 `incr[0].seen` を状態変数として加える。プログラムカウンタは、ステップの名前と `:done` をラベルに持つ列挙型 `incr.pc` の値で、最初のステップから始まる。
- ステップを、インスタンスごとの操作 `incr[0].load` にする。操作は、プログラムカウンタがそのステップのときだけ有効である。実行すると、プログラムカウンタは `goto` の行き先、または次のステップ（最後のステップなら `:done`）になる。
- ステップの中では、ローカル変数を名前で参照、更新できる。プログラムカウンタは `update` では変えられない。
- `terminal` を書かなければ、終端条件は「すべてのインスタンスが `:done`」になる。

`goto` を複数書くと、書いた順に条件を調べ、最初に真になった `goto` の行き先に進む。
どの条件も偽なら、次のステップに進む。
条件のない `goto` は「それ以外」の行き先で、そのあとに `goto` を書くと `Fmspec::BuildError` になる（その `goto` には進まない）。
条件は、ほかの式と同じく遷移前の状態で評価する。
PlusCal と違い、同じステップの `update` の結果は条件に現れない。

ステップの中でも、`guard_ast`、`update_ast`、`returns_ast`、`accept_if_ast`、`ensures_ast`、`let_ast` と、条件のある `goto` を書く `goto_ast` を使える（「AST から作る不変条件」の節）。
式ブロックは `step` のブロックに直接書く。
式ブロックからは、`process` のブロックの引数（インスタンスの番号）を整数として、ローカル変数を `s.名前` で参照できる。
`process` のブロックの中で計算した値（`this = id + 1`）は、構築時の値として参照できる。
プログラムカウンタ `s.pc` は参照できない。

```ruby
process :worker, count: 2 do |id|
  this = id + 1
  step(:a1) { |s| update_ast(:c) { s.c.put(this, true) } }
  step(:a3) { |s| guard_ast { !s.c[3 - this] || s.turn == this } }
end
```

- インスタンスの番号は、中核が、IRの操作の名前（`worker[1].a1`）の番号と照らして確かめる。
- `process` のブロックの中で、そのブロックの引数に代入すると拒否する。
- `on_crash` のブロックにも、`guard_ast` と `update_ast` を書ける。ブロックの書き方は `step` と同じである。

条件のある `goto` は、`goto_ast(:行き先) { 条件 }` で書ける。
`goto_ast(:eat) { s.hungry && can_eat }` は `goto :eat, s.hungry & can_eat` と同じで、ブロックの書き方は `guard_ast` と同じである。
条件のない `goto` は、これまでどおり `goto :行き先` と書き、`goto_ast` のあとに書ける。
同じステップの中で、条件のある `goto` と `goto_ast` は一緒に書けない。
中核は、`goto_ast` の条件と行き先が、プログラムカウンタの更新の、書いた順の条件の連なりに対応することを確かめる。
連なりの最後の行き先（次のステップか、条件のない `goto` の行き先）は、展開が作る部分として確かめない。

```ruby
step(:loop) do |s|
  can_eat = choose(:can_eat, bool)
  goto_ast(:eat) { s.hungry && can_eat }
  goto_ast(:think) { !s.hungry }
  goto :loop
end
```

不変条件などの記号ブロックでは、`s.incr[0].seen`、`s.incr[0].pc`、`s.incr[0].done`（`pc` が `:done`）で、各インスタンスの状態を参照する。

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
    step(:charge) { |s| update charges: min(s.charges + 1, 2) }
    step(:save) { |_s| update paid: true }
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

`process` のブロックでは、次の語彙も使える。

| 語彙 | 内容 |
|---|---|
| `local(名前, 型, initial: 値, durable: true)` | `:restart` のクラッシュで初期値に戻らないローカル変数。ジョブの引数のように、永続化された値にあたる |
| `on_crash { \|s\| ... }` | クラッシュで環境に起きること。`update`、`unchanged`、`choose`、`guard`、`ensures`、`preserves` を使える。`returns`、`accept_if`、`goto` は使えず、ローカル変数は更新できない |

```ruby
process :worker, count: 2, crash: :abort do |id|
  step(:lock) { |s| guard s.holder.eq(-1); update holder: id }
  step(:work) { |s| update count: s.count + 1 }
  step(:unlock) { |_s| update holder: -1 }
  # 接続が切れると、DBはロックを解放する。
  on_crash { |s| update holder: ite(s.holder.eq(id), -1, s.holder) }
end
```

仕様は、基本のIRに次のように展開する。

- インスタンスごとに、操作 `worker[0].crash` を加える。guard は「プログラムカウンタが `crash_at:` のどれか」と、`on_crash` のguardの連言である。
- `:abort` では、プログラムカウンタの列挙型にラベル `:crashed` を加え、クラッシュでプログラムカウンタを `:crashed` にする。`terminal` を書かなければ、終端条件は「すべてのインスタンスが `:done` か `:crashed`」になる。
- `:restart` では、状態変数 `job[0].crashes`（`int(0..max_crashes)`）を加え、guard に「回数が上限未満」を加える。クラッシュで、プログラムカウンタを最初のステップに、`durable: true` でないローカル変数を初期値に戻し、回数を1増やす。初期値の候補が複数あるローカル変数は、同じ名前の内部選択で選び直す。
- `retries: n` では、回数 `job[0].crashes`（`int(0..n)`）とラベル `:crashed` を加え、guard に回数を含めない。回数が `n` 未満なら `:restart` と同じく更新し、そうでなければプログラムカウンタを `:crashed` にする。
- `on_crash` の更新は、そのままクラッシュの操作の更新になる。`on_crash` を書かなければ、共有の状態変数は変わらない。

記号ブロックからは、`s.worker[0].crashed`（`:abort` か `retries:` でクラッシュして終えた）と `s.job[0].crashes`（クラッシュ後に再起動した回数。`retries:` を使い、再試行が尽きて `:crashed` に移るときは増えない）を参照できる。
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
| トリガー | `trigger` に、操作の名前を並べるか、状態述語のブロックを渡す。両方を書くと、どちらか |
| 応答 | `response`。書き方は `trigger` と同じ |
| 構文木から作る版 | `trigger_ast` と `response_ast`。書き方は `trigger` と同じで、ブロックは `invariant_ast` と同じ構文で書く |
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

## 移行

`migration` は、スキーマや機能フラグを段階的に切り替える手順を、段階の列として書く（仕様書 §12.5）。

```ruby
Rename = Fmspec.define(:rename) do
  # 旧列、新列、新版のインスタンスの数、バックフィルの完了などの状態変数 ...
  migration :rename, phases: %i[initial expand dual_write backfilled contracted] do
    advance(:expand) { |_s| update new_name: -1 }
    advance(:dual_write) { |s| guard s.new_instances.eq(2) }
    advance(:backfilled) { |s| guard s.backfilled }
    holds(:copied, during: %i[backfilled contracted]) { |s| s.new_name.eq(s.old_name) }
  end
  # デプロイ、書き込み、バックフィルの操作 ...
end
```

| 語彙 | 内容 |
|---|---|
| `migration(名前, phases: [段階, ...])` | 段階の列。最初の段階から始まる |
| `advance(段階) { \|s\| ... }` | その段階へ進む操作の中身。`action` のブロックと同じ語彙で、guardと更新を書く。公開引数は持たない |
| `holds(名前, during: [段階, ...]) { \|s\| ... }` | 指定した段階で成り立つべき不変条件 |
| `holds_ast(名前, during: [段階, ...]) { \|s\| ... }` | `holds` の、構文木から作る版。ブロックは `invariant_ast` と同じ構文で書く |

`advance` のブロックには、`guard_ast` と `update_ast` も書ける。
AST版の式ブロックでも、`s.rename.phase`、`s.rename.during(:a, :b)`、`s.rename.reached(:dual_write)` で段階を参照できる（遷移前の状態だけ）。
中核は、宣言の記録に添えた段階の列を、IRの状態変数 `rename.phase` の列挙型の値の列と照らしてから、`reached` の対応を確かめる。

仕様は、基本のIRに次のように展開する。

- 段階を、列挙型 `rename.phase` の状態変数 `rename.phase` にする。
- 2番目以降の段階ごとに、その段階へ進む操作（`rename.expand` など）を作る。操作は直前の段階にいるときだけ有効で、`advance` のguardと更新に、段階の更新を加える。`advance` を書かない段階へは、無条件に進める。
- `holds` を、不変条件 `rename.copied`（「段階が `during` のどれかなら、ブロックの式が真」）にする。

記号ブロックからは、`s.rename.phase`、`s.rename.reached(:dual_write)`（その段階かそれより後）、`s.rename.during(:a, :b)` で段階を参照する。
混在するバージョン、バックフィル、再試行は、普通の状態変数と操作で書き、段階をguardで参照する。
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
    guard s.finished < 2
    update count: s.count + 1, finished: s.finished + 1
  end
end

R = Fmspec.refinement(:counter_refines_atomic, concrete: Counter, abstract: Atomic) do
  map_ast(:count) { |s| s.count }
  map_ast(:finished) { |s| ite(s.pc_a == :done, 1, 0) + ite(s.pc_b == :done, 1, 0) }
end

R.check.refines?
```

| 語彙 | 内容 |
|---|---|
| `Fmspec.refinement(名前, concrete:, abstract:) { ... }` | 詳細化の検査を定義する。抽象モデルのすべての状態変数に写像が要る |
| `map(状態変数) { \|s\| 式 }` | 抽象モデルの状態変数の写像。`s` は具体モデルの記号的な状態で、式の型はその状態変数の型である |
| `map_ast(状態変数) { \|s\| 式 }` | `map` のAST版。状態変数の名前はシンボルリテラルで書く |
| `#ast_checks` | `map_ast` の写像の、構文木とIRの対応の検査の結果。抽象モデルの状態変数の名前から `"verified"` へ |
| `#check(max_states:, max_depth:, max_time_ms:, actions:)` | 検査する。上限は `Model#check` と同じ。`actions` は具体モデルの対象の操作 |
| `#to_ir` | 詳細化の文書（[ir.md](ir.md) の「詳細化」） |

検査は、次の3つを確かめる。

- 具体モデルの初期状態は、写像で抽象モデルの初期状態に写る。
- 具体モデルの到達可能な状態では、写像の評価が成功する（値が抽象モデルの状態の型に属する）。
- 具体モデルの到達可能な状態からの有効な遷移は、抽象モデルの遷移か、写した状態の変わらないステップ（stutter）に写る。

抽象モデルの操作は、すべてを照合に使う。
具体モデルの不変条件と遷移契約は、この検査では評価しない。それぞれ `check` で検査する。
活性と公平性の保存は扱わない。具体モデルが抽象モデルの操作をいつまでも先延ばしにしても、検出しない。
出力と操作名の対応も照合しない（状態だけを照合する）。

`map_ast` の式では、`s.名前` は具体モデルの状態変数を指す。
具体モデルの定数、プロセスの状態、`define_ast` の定義は参照できない（`map` と同じ）。
中核は、具体モデルのIRの不変条件を写像の式に置き換えたIRと、写像の構文木とを照らす。
写像の式は具体モデルの状態の上の式なので、状態変数の添字は具体モデルのIRで決まる。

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
記号ブロックから参照できるのは、具体モデルの状態変数だけである。プロセスの状態（`s.incr[0].pc`）と定数は、まだ参照できない。

## 対称性による削減

入れ替えても区別のない要素（プロセスのインスタンスなど）を宣言すると、検査は状態を入れ替えで代表元にまとめて探索する。
状態数は要素数の階乗で効くので、扱えるモデルの大きさが大きく変わる。

```ruby
Workers = Fmspec.define(:workers) do
  state :count, int(0..3), initial: 0
  state :lock, bool, initial: false
  process :w, count: 3, symmetric: true do
    local :seen, int(0..3), initial: 0
    step(:acquire) { |s| guard s.lock.not_; update lock: true }
    # ...
  end
end

Workers.check.verified?            # 代表元だけを探索する
Workers.check(symmetry: false)     # 削減しない
```

| 語彙 | 内容 |
|---|---|
| `process(名前, count: n, symmetric: true)` | インスタンスごとのプログラムカウンタとローカル変数を、1つのブロックにする |
| `symmetric([状態変数, ...], [状態変数, ...], ...)` | ブロックを明示して宣言する。同じ位置の状態変数は同じ型を持つ |
| `check(symmetry: false)` | 代表元への削減をせずに探索する |

判定ゲートは宣言を信用しない。隣り合うブロックを入れ替えても、下ろしたモデル（操作、不変条件、遷移契約、デッドロック検査をするときは終端条件）が変わらないことを確かめる。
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

証明書とトレースは、それを作ったモデルの digest（`Model#digest`）を持つ。
digest が違う証拠は、既定では `:rejected`（`rejected["reason"]` は `"unreadable"`）になる。
`allow_other_model: true` を指定すると、digest が違う証拠も今のモデルの名前と型で読み、今のモデルに対して判定ゲートが検査する。
モデルを変えた後に、以前の反例が再現するか（`replay`）、以前の証明書が今も成り立つか（`verify_certificate`）を確かめるのに使う。
名前や値の形が合わない証拠は、指定があっても読めない。
結果の `evidence_model_digest` は証拠の digest で（digest が同じなら `nil`）、結果の `trace` は今のモデルの digest を持つ（[ir.md](ir.md) の「別のモデルに対する証拠」）。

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
| `reason` | `:inconclusive` の理由。`:max_states`、`:max_depth`、`:max_time_ms`、`:max_check_cost`。Ruby からの割り込みは例外として伝わり、例外を伴わない割り込みでは探索をやり直すので、エンジンの理由 `:interrupted` は Ruby からは返らない |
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
`Result#shrink` は縮小器の報告で、`"complete"`（打ち切らずに終わったか）、`"limit"`（打ち切った理由。`"attempts"` か `"max_time_ms"`）、`"attempts"`（試した候補の数）を持つ。打ち切った結果は局所最小とは限らない。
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

| 語彙 | 意味 |
|---|---|
| `setup { ... }` | 各テストケースで、新しい実装のコンテキストを返す |
| `teardown { \|context\| ... }` | 各テストケースの終わりに呼ばれる。失敗したケースでも呼ばれる |
| `command(:操作) { \|context, 引数:\| ... }` | 操作のハンドラ。操作の公開引数をキーワードで受け取る |
| `observe(:状態変数) { \|context\| ... }` | 実装の状態を、仕様上の値に射影する |

`command(:操作, inject: [:内部選択]) { ... }` は障害注入である。
名前を挙げた内部選択の値をテストが決め、ブロックにキーワードで渡す。
Railsアプリケーションとの結合と合わせて、[rails.md](rails.md) で説明する。

`command :cancel, method: :refund` と `observe :sold, method: :sold` は、コンテキストのメソッドを呼ぶ短縮形である。
メソッド名を暗黙に推測することはない。

`command` と `observe` のブロックは実装を操作する普通のRubyで、記号ブロックではない。

`bind` は、登録を実行の前に仕様と照合する。
`command` のない操作、仕様にない操作や状態変数の登録、操作の引数と合わないキーワード引数は `Fmspec::BuildError` になる。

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

| 語彙 | 意味 |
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

通常のテストと `paths:` では、既定で `:conformance_failure` と `:execution_error` の操作列を報告の前に縮小する。`replay:` は指定した操作列を1回だけ実行する。
縮小は、操作列からステップを削った候補を、新しいコンテキストで再実行し、同じ操作で同じ項目の不一致（または同じクラスの例外）が起きる候補を採用する。
削ったために後続の入力が仕様で無効になる候補は、実装に適用せずに捨てる。
1ステップずつの削除まで試し終えれば、同じ失敗を再現できる1ステップの削除は残らない。`shrink_runs:`（既定は200回）に達した場合は、その時点の操作列を返す。

`TestResult#inputs` は失敗に至る操作列で、`Tickets.test(binding, replay: result.inputs)` でそのまま再実行できる。
`matched_steps` は、`command` を実行して戻り値と状態の照合まで完了した回数である。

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

結果は操作列の配列（`Fmspec::TestPaths`、`Array` の子）で、経路を作った探索の報告を持つ。
`complete?` は到達可能な状態をすべて探索したかで、状態数か時間の上限、評価エラーで探索を打ち切ると偽になる。
`targets` は覆う対象（状態と入力の組で、有効な遷移があるもの）の数、`covered` は経路が覆った数である。
`complete?` が偽の経路は、到達可能な状態と入力の組の一部しか覆わない。
`test(paths:)` にそのまま渡すと、全経路が成功しても `:passed` にせず、`:inconclusive`（理由は `:incomplete_paths`）にする（失敗はそのまま報告する）。

入力は、公開引数と、binding が注入する内部選択の値である。
注入しない内部選択がある操作では、仕様が最初に列挙した遷移をたどる前提で操作列を作る。
実装が別の遷移を選んで操作列をたどれなくなったケースは、実装に適用せずに未完了（`:inconclusive`、理由は `:invalid_input`）とし、残りの操作列の実行を続ける。
