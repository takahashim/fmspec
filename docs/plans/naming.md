# 名前の見直し

DSL の名前を、似た言語と機能の名前と比べて見直す案である。
きっかけは、拒否の宣言（[rejection_check.md](rejection_check.md)）の名前を決めることにある。
後方互換性は保たない。
変える名前は、[notation_revision.md](notation_revision.md) と同じく、リポジトリのテストと例と文書をまとめて書き直す。

## 比べた言語

- **TLA+ と PlusCal**：fmspec の意味の元になった言語。状態機械を、遷移の述語で書く。
- **Quint**：TLA+ の論理を、プログラミング言語に近い構文で書く言語。[quint_comparison.md](quint_comparison.md) で比べた。
- **Event-B と B**：遷移（イベント）に guard と代入を書き、詳細化で開発する方法。
- **Dafny、JML、Eiffel、SPARK**：プログラムに契約（事前条件、事後条件、変えてよい範囲）を書く言語。
- **性質ベースの状態機械テスト**（Hypothesis の `RuleBasedStateMachine`、QuickCheck と PropEr の `statem`）：モデルから操作の列を作って実装を試す。fmspec の適合性テストにあたる。

## 対応表

fmspec の名前ごとに、似た言語での名前を並べる。
空欄は、対応する機能がないか、構文で表すものである。

| fmspec | TLA+ / PlusCal | Quint | Event-B / B | Dafny / JML ほか | 状態機械テスト |
|---|---|---|---|---|---|
| `state` | `VARIABLE` | `var` | `VARIABLES` | フィールド | モデルの状態 |
| `ghost` | | | | `ghost`（Dafny、JML） | |
| `constant`、`const(:名前)` | `CONSTANT` | `const` | `CONSTANTS` | | |
| `action` | 操作の述語 | `action` | `EVENT` | メソッド | `rule`（Hypothesis）、`command`（QuickCheck） |
| `guard` | 有効性の条件、`await`（PlusCal） | `all { }` の中の条件 | `WHEN`、`WHERE`（Event-B）、`SELECT`（B） | | `precondition` |
| `update(:x) { 式 }` | `x' = 式` | `x' = 式` | `x := 式` | | `next_state` |
| `unchanged` | `UNCHANGED x`（変数を挙げる） | `x' = x` | `skip` | `unchanged(x)`（Dafny。変数を挙げる式） | |
| `x = choose(型)` | `\E x \in S :`、`with (x \in S)`（PlusCal） | `nondet x = S.oneOf()` | `ANY x WHERE` | `var x :\| x in S`（Dafny） | 引数の生成 |
| `returns` | | | | `returns`（Dafny） | |
| `ensures` | | | | `ensures`（Dafny、JML）、`ensure`（Eiffel）、`Post`（SPARK） | `postcondition` |
| `preserves :x` | | | | `ensures unchanged(x)`（Dafny） | |
| `modifies :x` | | | （代入しない変数は変わらない） | `modifies`（Dafny、JML）、`assignable`（JML）、`ext wr`（VDM） | |
| `such_that { \|t\| 式 }` | `x' \in S` | `nondet` と条件 | `x :\| P`（becomes such that。Event-B）、`x :( P )`（B） | `x :\| P`（assign such that。Dafny） | |
| `requires`（未実装） | | | `PRE`（B） | `requires`（Dafny、JML）、`require`（Eiffel）、`Pre`（SPARK） | |
| `accept_if`、`on_accept`、`on_reject` | 2つの操作の選言 | `any { }` | 2つのイベント | 成功と失敗の場合分け（JML の `normal_behavior` と `exceptional_behavior`） | |
| 拒否の宣言（案） | | | | `exceptional_behavior` と `signals_only`（JML）、`Exceptional_Cases`（SPARK）、`errs`（VDM） | 負のテスト |
| `invariant` | `INVARIANT` | `val` と `--invariant` | `INVARIANTS` | `invariant` | `@invariant`（Hypothesis） |
| `initially` | `Init` | `action init` | `INITIALISATION` | | `initial_state` |
| `terminal` | 終了の状態（PlusCal の `Done`） | | | | |
| `reachable` | 否定を不変条件にする | 否定を不変条件にする | | | |
| `leads_to`、`fair:` | `~>`、`WF`、`SF`、`fair process` | `weakFair`、`strongFair` | | | |
| `process`、`step`、`goto` | `process`、ラベル、`goto`（PlusCal） | | | | |
| `define`、`function` | 演算子の定義、`RECURSIVE` | `def`、`pure def` | | `function` | |
| `vacuity` | | | | | |
| `realizability` | | | 実行可能性（feasibility）の証明責務 `FIS`（Event-B） | 満たせることの証明責務（VDM の implicit operation） | |

## 変える名前

### 1. `realizability` を `feasibility` にする

`such_that` を満たす値があることは、Event-B では、`x :| P` の **feasibility**（証明責務 `FIS`）と呼ぶ。
Dafny の `:|` にも、満たす値があることを示す証明責務がある。
fmspec の検査は、これを到達できる状態で確かめるもので、意味は同じである。

`realizability` は、反応系の合成では「環境がどう振る舞っても仕様を満たす戦略がある」ことを指す。
同じ語を別の意味で使うと、合成を知る読者が誤読するので、Event-B の語にそろえる。

- `Model#realizability` を `Model#feasibility` にする。
- 状態を `:realizable`、`:unrealizable` から `:feasible`、`:infeasible` にする。
- `audit` の所見を `:unrealizable_contract` から `:infeasible_contract` にする。
- 検査用のモデルの操作と状態変数 `操作.unrealized` を `操作.infeasible` にする。
- 評価エラーの所見を `:realizability_error` から `:feasibility_error` にする。
- 文書と報告の「実現できない契約」を「満たせない契約」にする。

### 2. `choose` を `one_of` にする

TLA+ の `CHOOSE x \in S : P` は、決定的な選択である。
同じ集合と条件からは、いつも同じ値を返す。
fmspec の `choose` は、非決定的な選択で、選べる値ごとに遷移が分かれる。
TLA+ を知る読者は、`choose` を決定的な選択と読むおそれがある。

Quint は、非決定的な選択を `nondet x = S.oneOf()` と書く。
fmspec でも、名前を `one_of` にする。

```ruby
allowed = one_of(bool)
victim = one_of(domain { s.users })
```

- 宣言を書いた局所変数の名前が内部選択の名前になる規則（notation_revision.md の5）は、変えない。
- 文書の「内部選択」という語と、IR の `choices` は変えない。
- binding の `inject:` は変えない。
- `choose` を書けば、`one_of` に改めたことを `BuildError` で案内する。
- Verus の `choose|x|`（Rust の中核の証明）は、fmspec の DSL と関係がないので変えない。

### 3. 引数のない `unchanged` をなくす

TLA+ の `UNCHANGED x` と Dafny の `unchanged(x)` は、変えない変数を挙げる。
fmspec の `unchanged` は引数を取らず、何もしない（状態を変えないことの明示）。
同じ名前で、変数を挙げない書き方は、TLA+ と Dafny を知る読者に、何かを検査していると読まれる。
fmspec では、`update` を書かない状態変数は変わらないので、明示の書き方は要らない。

- `unchanged` をなくし、書けば `BuildError` で「何も書かなくてよい」と案内する。
- 今の主な使い道は、拒否の枝で状態を変えないことを示す `on_reject { unchanged }` である。これは `on_reject {}` と書く。
- 変えないことを検査したいなら、今と同じく `preserves :x` を書く。Dafny の `ensures unchanged(x)` にあたる。
- fmspec-rails のテストと例も書き直す。

`preserves` を `unchanged :x` に改める案もある。
`unchanged` は、TLA+ では遷移を定める述語の一部で、検査ではない。
fmspec の `preserves` は、`ensures` と同じく検査する遷移契約なので、`ensures`、`modifies` と同じ三人称の動詞の `preserves` のままにする。

## 変えない名前

似た言語と同じ意味で、同じか近い名前を使っているので、変えない。

- `guard`：Event-B の guard と同じ意味である。状態機械テストの `precondition` や Dafny の `requires` とは意味が違う（それらは呼び出し側の義務である）。
- `update`、`returns`、`invariant`、`initially`、`process`、`goto`、`leads_to`、`fair:`。
- `ensures`、`modifies`：Dafny と JML と同じ意味である。`modifies` は、挙げた状態変数だけが変わりうるという点で、Dafny の `modifies` と同じである。
- `such_that`：Dafny の `:|`（assign such that）と、Event-B の `:|`（becomes such that）と同じ意味である。
- `requires`（未実装）：Dafny、JML、Eiffel と同じく、呼び出し側の義務の意味で入れる（[action_contracts.md](action_contracts.md) の案2）。
- `define`、`function`、`expr`：notation_revision.md で決めた。
- `vacuity`：モデル検査で、性質が空虚に成り立つことを調べる検査の名前（vacuity detection）と同じである。
- `reachable`、`terminal`、`responds`、`migration`、`sync`：似た言語に対応する名前がない。意味は名前から読める。

## 拒否の宣言の名前

拒否の宣言（rejection_check.md の `rejects_unless`）は、似た言語に同じものがない。
近いのは、例外で終わる場合の契約である。

- JML の `exceptional_behavior`：`requires` で例外になる入力を、`signals_only` で例外の種類を、`assignable \nothing` で状態を変えないことを書く。
- SPARK の `Exceptional_Cases`：例外ごとに、その例外で終わりうる条件を書く。
- VDM の `errs`：エラーの条件と、そのときの事後条件を書く。

どれも例外を前提にした名前である。
fmspec の拒否は、例外だけでなく戻り値でも合図でき、合図の形は binding に書く。
そのため、例外の語（`signals`、`raises`）は使わず、`rejects_unless` にする。
`ensures`、`modifies`、`preserves` と同じく、操作が満たす契約を三人称の動詞で書く形である。

`accept_if` とは、名前が似るが意味が違う。

- `accept_if`：拒否も遷移で、拒否の枝の状態と出力を仕様に書く。モデル検査でも拒否の遷移を調べる。
- `rejects_unless`：拒否は遷移ではない（guard と同じ）。適合性テストで、実装が拒否を合図し、状態を変えないことを確かめる。

`accept_if` を変える案は採らない。
`on_accept` と `on_reject` の枝を書く構文と一体で、似た言語にも、これより読みやすい名前がないからである。
2つの違いは、docs/dsl.md の「受理と拒否」に並べて書く。

## 順序

1、3、2の順に、1つずつコミットして変えた。
2は、テストと例と文書の書き直しが最も多いので、最後にした。
拒否の宣言は、rejection_check.md の段階1から `rejects_unless` の名前で実装する。
