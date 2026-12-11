# Campfire の状態と操作の対応表（段階1）

[campfire_example.md](campfire_example.md) の段階1の結果である。
A（ルームの破棄と、ユーザーの参加の競合）を仕様に書くために、Campfire（`basecamp/once-campfire`、`8a58768`）のコードとテストを読んで、状態と操作を対応づけた。
行番号は付けず、ファイルとメソッドで示す。

## 状態

| 仕様の状態 | Campfire の実体 | 備考 |
|---|---|---|
| ルームの種類 | `rooms.type`（`Rooms::Open`、`Rooms::Closed`、`Rooms::Direct`） | 仕様では列挙型 `open`、`closed`、`direct`、`gone`（破棄済み）にする |
| ルームのメンバー | `memberships`（`room_id`、`user_id`）。`(room_id, user_id)` は一意 | ルーム数とユーザー数が小さいので、組の集合か、ユーザーごとの真偽値にする |
| ユーザーの有無 | `users`（`status`：`active`、`deactivated`、`banned`） | 参加の対象になるのは `active` だけ。仕様では「アカウントに加わった」ユーザーの集合 |
| ルームのメッセージ | `messages`（`room_id`） | 仕様では数（0〜2）で足りる。破棄のジョブが1件ずつ減らす |
| 破棄のジョブ | Resque の `Room::DestroyJob`（`room`、`former_member_ids`） | 再試行がある。引数に、破棄を要求した時点のメンバーの識別子を持つ |
| メンバーの接続 | `memberships.connected_at`、`connections`、ActionCable の接続 | 最初は仕様に含めない（「まだ決めていないこと」） |

## 操作

| 仕様の操作 | Campfire の呼び出し | 要点 |
|---|---|---|
| ルームの破棄を要求する | `RoomsController#destroy` から `Room#destroy_later` | `open?` を判定し、開いたルームなら `becomes!(Rooms::Closed)` にする。判定はトランザクションの外。トランザクションの中で `save!`、メンバーシップの識別子の取得、全メンバーシップの削除をし、そのあとジョブを積む |
| ユーザーを加える | `UsersController#create` などの `User.create!` の `after_create_commit :grant_membership_to_open_rooms` | 開いたルーム（DB の `type = 'Rooms::Open'`）すべてに、1つの SQL 文でメンバーシップを足す。`on conflict do nothing` |
| ルームを開いたルームにする | `Rooms::OpensController#update`（`becomes!(Rooms::Open)`）から `Rooms::Open#grant_access_to_all_users` | `after_save_commit` で、`type` が `Rooms::Open` に変わったときだけ、有効なユーザー全員にメンバーシップを足す |
| ルームを閉じたルームにする | `Rooms::ClosedsController#update`（`becomes!(Rooms::Closed)`）、続けて `memberships.revise` | メンバーシップの足し引きは、`revise` が1つのトランザクションで行う |
| ダイレクトルームを探すか作る | `Rooms::Direct.find_or_create_for` | トランザクションの中で探して、なければ作る。SQLite のトランザクションは開始時に書き込みの鎖を取る（`default_transaction_mode: immediate`） |
| 破棄のジョブを実行する | `Room::DestroyJob#perform` | 元のメンバーの接続を切り、メッセージを1件ずつ（1件ごとに1つのトランザクションで）消し、最後にルームを消す |

## 原子性の仮定

実装が頼っている仮定を、仕様に仮定として書く。

1. **SQLite の書き込みは、トランザクションごとに直列化される。** `default_transaction_mode: immediate` で、トランザクションは開始時に書き込みの鎖を取る。1つの SQL 文は、鎖を持ったまま実行される。
2. **`grant_membership_to_open_rooms` は、1つの SQL 文なので、ほかの書き込みの途中に割り込まれない。** コメントは「ルームは、その前に閉じられて飛ばされるか、あとで閉じられて、このメンバーシップごと消される」と言う。
3. **`destroy_later` の中の、閉じる、メンバーシップを消す、は1つのトランザクションである。** ただし、`open?` の判定はその外にある。

## 読んで気付いたこと（要確認）

仕様を書く前に、実装に対する仮説として記録する。まだ実装で再現していない。

- **`destroy_later` の `open?` は古い値かもしれない。** `RoomsController#set_room` は、ルームを `RecordCache` から取る。`open?` は、読み込んだオブジェクトの `type` で判定する。ほかのリクエストが、そのルームを閉じたルームから開いたルームに変えて（`Rooms::OpensController#update`）、全ユーザーにメンバーシップを足したあとで、古いオブジェクトに対する `destroy_later` が走ると、`open?` が偽になる。このとき `becomes!(Rooms::Closed)` は行われず、`save!` は何も書かず、メンバーシップだけが消える。DB の `type` は `Rooms::Open` のままなので、ジョブが動く前に加わったユーザーが、メンバーシップを得る。コメントが避けようとしている状況（ジョブが動くまでに加わった人が入る）に、このとき至る。
  - 確かめ方：仕様の変種として、`open?` の判定を、トランザクションの外の読みにしたものと、中の読みにしたものを書き、反例が出るかを見る。実装での再現は、段階3で行う。
- **既存のテストは、順序の競合を試していない。** `an open room destroyed later lets no one in who joins the account before the job runs`（`test/models/room_test.rb`）は、`destroy_later`、ユーザーの追加、ジョブの順に、順に実行するだけである。

## 仕様に含めないもの

- ActionCable、Redis、接続の切断（`reset_remote_connections`）。外部の処理として省く。切断の完了は、破棄のジョブの1つのステップとして書くだけにする。
- メッセージの中身、添付、検索の索引、`boosts`。メッセージは数だけにする。
- 通知と未読（B）。段階4で扱う。
- ユーザーの停止（C）。

## 仕様の大きさの見積もり

- ルーム：1つ（種類は `open`、`closed`、`gone`。ダイレクトは別に検査する）。
- ユーザー：既存の2人と、あとから加わる1人。
- メッセージ：0〜2件。
- 並行する処理：破棄の要求（1つ、`crash: :abort`）、ユーザーの追加（1つ）、ルームを開く操作（1つ）、破棄のジョブ（1つ、`crash: :restart`）。
- 状態数は、10^3〜10^4 程度に収まる見込みである。

## 次の段階

段階2（A の仕様、モデル検査だけ）で、上の仮定と変種を書く。
変種は次の4つにする。

| 変種 | 内容 | 期待する結果 |
|---|---|---|
| `:correct` | トランザクションの中で種類を読み、閉じてから消す | 検証される |
| `:stale_open_check` | `open?` の判定を、トランザクションの外の古い読みにする | 破棄を要求したルームに、あとからメンバーが加わる反例 |
| `:no_close` | ルームを閉じずに、メンバーシップだけを消す | 同じ反例 |
| `:split_grant` | ユーザーの追加を、読む、書く、の2つの操作に分ける | 同じ反例 |
