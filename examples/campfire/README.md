# Campfire の例

公開されている Rails アプリケーション Campfire（[basecamp/once-campfire](https://github.com/basecamp/once-campfire)、MIT ライセンス、`8a58768`）の一部を、fmspec で書いた例。
計画は [docs/plans/campfire_example.md](../../docs/plans/campfire_example.md)、Campfire のコードとの対応は [docs/plans/campfire_mapping.md](../../docs/plans/campfire_mapping.md) にある。

| ファイル | 内容 | 変種と結果 |
|---|---|---|
| `notify.rb` | メッセージの通知（`Room#unread_memberships` と `Room::MessagePusher`）。未読は作成時、Web Push はジョブの時点で、別の状態を見る | 作成時に接続していた（その場で見た）受け手に、あとから通知が届く反例 |
| `room_destroy.rb` | ルームの破棄（`Room#destroy_later`）と、ユーザーの参加、ルームの公開の競合 | `:campfire`（Campfire の現在の実装）、`:stale_open_check`、`:in_txn_read` は、破棄を要求したルームにメンバーが現れる。`:fixed` は通る |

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

## `fmspec-rails` による適合性検査

`reproduction/room_destroy_conformance_test.rb` は、変種 `:campfire` の仕様を、`Fmspec::Rails.bind` で Campfire の実装に結合する。

同じ検査の RSpec 版が `reproduction/room_destroy_conformance_spec.rb` である。`fmspec/rails/rspec` の `conform_to` を使い、Campfire の Gemfile に `rspec-core` と `rspec-expectations`（3.13 以降）を足して `rspec` で実行する。Campfire は Minitest なので、足すのはこの検査のためだけである。
仕様の4つのプロセス（破棄の要求、ルームを開く要求、ユーザーの参加、破棄のジョブ）のステップを、Campfire のコードの呼び出しに対応づける。
モデル検査の反例のトレースを `replay:` に渡すと、5ステップとも実装の観測が仕様と一致し、結果は `:model_violation` になる。
つまり、実装も仕様と同じ違反に至る。ランダムな順序（20回 × 20ケース × 12ステップ、6回繰り返し）でも、仕様と実装が食い違う観測は出なかった。

照合の感度は、スクラッチパッドのコピーで、`destroy_later` からメンバーシップの削除を取り除いて確かめた。反例の3ステップ目で、`members` の観測が食い違い、`:conformance_failure` になる。

結合のための工夫が3つある。

- ステップの境界は、コールバックの本体を差し替えて作る。`after_save_commit` の `grant_access_to_all_users` と、`after_create_commit` の `grant_membership_to_open_rooms` を、元のステップでは空にし、次のステップで `instance_method(...).bind_call` で元の本体を呼ぶ。
- テストのスレッドは、Rails のテストのクエリキャッシュで、別の接続の変更を見られない。観測は `ActiveRecord::Base.uncached` の中で行う。
- プロセスは別のスレッドと接続で動くので、`isolation: :deletion` を使い、トランザクションを使うテスト（`use_transactional_tests`）とフィクスチャは使わない。

## 修正案の確認

`fix/room_destroy.patch` は、2つの反例を防ぐ修正案で、Campfire（`8a58768`）に `git apply` で当たる。

- `Room#destroy_later`：種類を、トランザクションの中で読み直す（古いルームのオブジェクトを使っても、閉じる）。
- `Rooms::Open`：`after_save_commit` を `after_save` にし、種類の書き換えと全員の追加を1つのトランザクションにする。
- `Room#open_by(user, attributes)`：同じトランザクションの中で、依頼者がまだメンバーであることを確かめてから変更する。`Rooms::OpensController#update` が使う。

`reproduction/room_destroy_fixed_test.rb` は、仕様の変種 `:fixed` と、修正を当てた実装との適合性検査である。
修正を当てると、ランダムな順序（20回 × 20ケース × 12ステップ）で、すべて `:passed` になる。
修正前の実装では、同じテストが、`open_room[0].convert` のあと `destroy[0].txn` の観測（`kind`）で、すべて `:conformance_failure` になる。仕様は、破棄がルームを閉じると言い、実装は開いたままにする。

注意点が2つある。

- 修正案を当てたコピーで、Campfire の `test/models` と `test/controllers`（678件）は、すべて通った。`test/integration`、`test/channels`、システムテストは動かしていない。
- `after_save` にすると、全員の追加の失敗がルームの変更を戻す（以前は、コミットのあとなので、失敗してもルームの変更は残った）。この変更が意図に合うかは、Campfire の保守者が判断することである。

## ランダムな順序での照合と、孤児のメンバーシップ（訂正あり）

`:campfire` の仕様を、ランダムな順序で実装と照合したとき、ルームが消えたあとの挙動で、仕様との食い違いが出た。

- `set_kind`：消えたルームへの更新は、何も変えず、`after_save_commit` のコールバックも呼ばれない（削除済みの行への `save!` は、コールバックを呼ばないことを実験で確認した）。仕様の書き漏れだったので、仕様を直した。
- `grant_all`：コールバックの本体は、更新のコミットの直後に走る。その間に、破棄のジョブがルームを消すと、`memberships` に `rooms` への外部キーがないので、**消えたルームに、孤児のメンバーシップが挿入される**。窓は、更新のコミットから、コールバックの本体までの短い間だけである。仕様に、コールバックの本体が未実行であること（`grant_pending`）を持たせて書いた。

この報告には、訂正の経緯がある。最初は「消えたあとに更新しても、孤児が挿入される」と報告したが、これは `defer_callback` が、コールバックが呼ばれていなくても本体を実行していたことによる見かけで、誤りだった。`defer_callback` を、呼ばれた分だけ実行する意味に直し、その上で、コールバックが呼ばれたあとにルームが消えた場合の孤児を、改めて確かめた。照合で出た食い違いは、補助の実装も疑う。

## 通知の適合性検査

`reproduction/notify_conformance_test.rb` は、`notify.rb` の仕様を、Campfire の通知の実装（`Room#unread_memberships` と `Room::MessagePusher`）に結合する。

- 反例（接続、作成、切断、ジョブを積む、ジョブの実行）を再生すると、各ステップの観測が仕様と一致し、`:model_violation` になる。実装も、作成時に接続していた受け手に、ジョブの時点で通知を送る。
- 受け手の関与（4通り）と、メンションの有無（2通り）の8通りの初期状態のすべてで、ランダムな順序（20ケース × 10ステップ）の照合が、仕様と食い違わなかった。
- 結合の工夫：`Room#push_later` を、作成のステップでは記録だけにして、次のステップで元のメソッドを呼ぶ（`defer_callback` を使う）。Web Push のプールは、`queue` の呼び出しを記録する fake に差し替えて、通知の数を観測する。

この挙動は、不具合かどうかが人の判断になる。その場で見たメッセージの通知が、あとから届くのは、無駄な通知だが、通知の取りこぼしよりは害が小さい。窓は、メッセージの作成から、ジョブの実行までの間である。
