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

## Campfire での再現

`reproduction/room_destroy_race_test.rb` は、`:stale_open_check` と `:in_txn_read` の反例の順序を、Campfire のコードで1つずつ実行する Minitest である。
Campfire の `test/` の下に置いて、`bin/rails test` で動かす。
2件とも、`8a58768` では失敗する（反例の順序を、実装が許している）。

- 順序を1つのスレッドで再現するだけで、本当の並行実行ではない。
- 1件目の「古いルーム」は、`Room.find` で読んだオブジェクトで表す。実際のリクエストでも起きることは、`room_destroy_request_test.rb` で確かめた（下）。
- 2件目は、`after_save_commit` のコールバックの直前に `destroy_later` を差し込んで、間に破棄が入ることを表す。

動かすには、Rails のコミット（`Gemfile.lock` の `439aad5`）と、Ruby 4.0.10、libvips が要る。

`reproduction/room_destroy_request_test.rb` は、`:stale_open_check` を `DELETE /rooms/:id` の実際のリクエストの中で再現する。
別のリクエストのコミット（ルームを開いたルームにする）を、`set_room` のあと、`destroy` の前（`ensure_can_administer` の直前）に差し込む。
リクエストのあと、DB のルームは開いたルームのまま、メンバーシップは消えていて、そのあとに作ったユーザーがメンバーになる。
`RecordCache` は関係しない。古さは、リクエストの始めに読んだルームのオブジェクトを、`destroy` まで使うことから生じる。
窓は、1つのリクエストの中の短い間だけで、実際に起きるには、別のリクエストのコミットがその間に入る必要がある。
