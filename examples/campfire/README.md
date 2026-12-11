# Campfire の例

公開されている Rails アプリケーション Campfire（[basecamp/once-campfire](https://github.com/basecamp/once-campfire)、MIT ライセンス、`8a58768`）の一部を、fmspec で書いた例。
計画は [docs/plans/campfire_example.md](../../docs/plans/campfire_example.md)、Campfire のコードとの対応は [docs/plans/campfire_mapping.md](../../docs/plans/campfire_mapping.md) にある。

| ファイル | 内容 | 変種と結果 |
|---|---|---|
| `room_destroy.rb` | ルームの破棄（`Room#destroy_later`）と、ユーザーの参加、ルームの公開の競合 | `:stale_open_check` と `:in_txn_read` は、破棄を要求したルームにメンバーが現れる。`:fixed` は通る |

```ruby
require "fmspec"
require_relative "examples/campfire/room_destroy"

CampfireExamples::RoomDestroy.define(:stale_open_check).check.trace.steps.map(&:action)
# => [:"destroy[0].read", :"open_room[0].load", :"destroy[0].txn", :"open_room[0].set_kind", :"open_room[0].grant_all"]
```

期待する結果は `test/campfire_example_test.rb` にある。

## 注意

- 反例は、コードを読んで書いた仕様に対する結果であり、Campfire で再現できた不具合ではない。再現は、計画の段階3で行う。
- 仕様は、SQLite の書き込みがトランザクションごとに直列化されることと、ユーザーの追加が1つの SQL 文であることを仮定する。
- `:fixed` は、仕様の側の修正案である。Campfire の実装には存在しない。
- `reachable` で、検証が空虚になっていないこと（ルームが破棄されること、あとから加わったユーザーがメンバーになること、閉じたルームが開くこと）を確かめている。
