# モデルの監査（Model#audit）

`check` が `:verified` でも、仕様が空洞のことがある。
ガードが厳しすぎて一度も実行できない操作、上限で打ち切られた探索、到達できないと分かった `reachable` などである。
今は、`check`、`dead_actions`、`reachability`、`liveness` を別々に呼んで確かめるので、何を確かめるかを利用者が覚えている必要がある。
`Model#audit` は、これらを一度に実行して、所見を重さ別に報告する。

## 書き方

```ruby
audit = Checkout.audit(max_states: 100_000)
puts audit
assert audit.ok?
```

## 所見

| 重さ | 所見 |
|---|---|
| `:failure` | `check` の違反と評価エラー（`:violation`、`:evaluation_error`）、`check` のその他の失敗（`:check_failed`）、到達できない `reachable`（`:goal_unreachable`）、`reachable` の評価エラー、実現できない契約（`:unrealizable_contract`。[action_contracts.md](action_contracts.md)）と、それを調べる途中の評価エラー、`leads_to` の反例 |
| `:suspicious` | 上限で打ち切られた `check`（`:check_incomplete`）、実行できない操作（`:dead_action`）、前提に到達できない含意の不変条件（`:vacuous_invariant`。[verification_improvements.md](verification_improvements.md) の項目13）、判定できなかった `reachable`、`leads_to`、`dead_actions` |
| `:info` | 到達できる状態の数、初期状態の数 |

- `ok?` は `:failure` がないこと。`strict: true` なら `:suspicious` もないこと。
- `check` が上限で打ち切られたときは、`dead_actions` の判定不能を重ねて報告しない。理由が同じだからである。
- 実行できない操作は、`process` のクラッシュの操作のように、仮定によっては正しい場合がある。そのため `:suspicious` にとどめる。
- 報告は、読むときの言語でメッセージを作る（`Fmspec::Messages.locale`）。

## 作らないもの

- 新しい探索はしない。既存の `check`、`dead_actions`、`reachability`、`liveness` を呼び、結果を整形するだけである。中核の検証済みの部分には触れない。
- 「仕様が正しい」という保証は出さない。`ok?` は、空洞の兆候が見つからなかったことを表す。
- `dead_actions` と `liveness` の結果は、探索器の報告であり、判定ゲートが検査した値ではない。`audit` もこの扱いを変えない。

## まだ決めていないこと

- 上限の既定値を、`audit` 専用に持つか。今は、利用者が渡さなければ、各検査の既定値になる。
- `check` の `certificate`、`symmetry` のような、`audit` ごとに意味が変わりうる条件の扱い。今は、`check` にだけ渡す。
