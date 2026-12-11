# frozen_string_literal: true

# Campfire（basecamp/once-campfire、8a58768）の、ルームの破棄と、ユーザーの参加・ルームの公開の競合。
# 対応表は docs/plans/campfire_mapping.md にある。
#
# 破棄の要求（Room#destroy_later）は、開いたルームを先に閉じてから、メンバーシップを消し、ジョブを積む。
# ジョブが動くまでの間に加わったユーザーを、そのルームに入れないためである。
# 性質：破棄を要求したルームに、ジョブが終わるまで、メンバーは現れない（no_one_let_in）。
#
#   :campfire          Campfire の現在の実装：`open?` の判定は古い読み、ルームを開く要求は種類の書き換えと全員の追加が別のステップ。
#                      2つの反例のどちらも許す（実装との照合は、この変種で行う）
#   :stale_open_check  `open?` の判定を、トランザクションの外で読んだ種類で行う（RecordCache から取ったルーム）。
#                      破棄の要求が読んだあとで、別のリクエストがルームを開いたルームにすると、閉じずにメンバーシップだけを消す。
#                      ルームを開く要求は、種類の書き換えと全員の追加を1つのまとまりで行うものとして、古い読みだけを試す
#   :in_txn_read       種類をトランザクションの中で読む。それでも、ルームを開く要求が、種類を書き換えたあとで、
#                      別のトランザクションで全員を加える（after_save_commit）ので、その間の破棄のあとにメンバーが現れる
#   :fixed             種類をトランザクションの中で読み、ルームを開く要求が、種類の書き換えと全員の追加を1つの
#                      トランザクションで行い、その中で、依頼者がまだメンバーであることを確かめる
#                      （仕様の側の修正案で、実装には存在しない）
#
# どの変種も、SQLite の書き込みの直列化と、ユーザーの追加が1つの SQL 文であることを仮定する。
# 実装での再現は、まだ確かめていない（docs/plans/campfire_example.md の段階3）。
module CampfireExamples
  module RoomDestroy
    VARIANTS = %i[campfire stale_open_check in_txn_read fixed].freeze

    # 既存のユーザーは 0 と 1、あとからアカウントに加わるユーザーは 2。ルームのメンバーはユーザーの番号の集合。
    def self.define(variant)
      raise ArgumentError, "unknown variant: #{variant}" unless VARIANTS.include?(variant)

      Fmspec.define(:"campfire_room_destroy_#{variant}") do
        kinds = enum(:room_kind, :open, :closed)
        state :kind, kinds, initial_in: kinds
        state :members, set_of(int(0..2)), initial: Set[0, 1]
        # ユーザー 2 が、アカウントに加わったか。
        state :joined, bool, initial: false
        # 破棄の要求のトランザクションが終わったか（メンバーシップを消した）。
        state :emptied, bool, initial: false
        state :job_queued, bool, initial: false
        state :messages, int(0..1), initial: 1
        state :exists, bool, initial: true
        # ルームを開く要求の、コールバックの本体が、まだ実行されていない（コミットのあと、本体の前）。
        state :grant_pending, bool, initial: false

        # ルームを破棄する要求（RoomsController#destroy）。リクエストは再試行しない。
        process :destroy, crash: :abort do
          if %i[campfire stale_open_check].include?(variant)
            local :was_open, bool, initial: false
            step(:read) { |s| update(:was_open) { s.kind == :open } }
            step(:txn) do |s|
              update(:kind) { s.was_open ? :closed : s.kind }
              update(:members) { Set[] }
              update(:emptied) { true }
            end
          else
            step(:txn) do |_s|
              update(:kind) { :closed }
              update(:members) { Set[] }
              update(:emptied) { true }
            end
          end
          step(:enqueue) { |_s| update(:job_queued) { true } }
        end

        # 閉じたルームを開いたルームにする要求（Rooms::OpensController#update）。
        # 要求を受けたとき、依頼者（ユーザー 0）はメンバーである。
        process :open_room do
          if %i[campfire in_txn_read].include?(variant)
            step(:load) { |s| guard { s.kind == :closed && s.members.include?(0) } }
            # ルームがジョブで消えたあとは、行がないので、更新は何も変えず、コールバックも呼ばれない（UPDATE は0行）。
            step(:set_kind) do |s|
              update(:kind) { s.exists ? :open : s.kind }
              update(:grant_pending) { s.exists }
            end
            # after_save_commit の grant_access_to_all_users の本体。コールバックは、更新のコミットの直後に呼ばれるが、
            # その間にジョブがルームを消すこともありうる。そのときは、memberships に rooms への外部キーがないので、
            # 消えたルームに、孤児のメンバーシップが挿入される。
            step(:grant_all) do |s|
              update(:members) { s.grant_pending ? (s.joined ? Set[0, 1, 2] : Set[0, 1]) : s.members }
              update(:grant_pending) { false }
            end
          elsif variant == :fixed
            # 種類の書き換えと全員の追加を1つのトランザクションで行い、依頼者がまだメンバーであることを確かめる。
            step(:convert) do |s|
              guard { s.kind == :closed && s.members.include?(0) }
              update(:kind) { :open }
              update(:members) { s.joined ? Set[0, 1, 2] : Set[0, 1] }
            end
          else
            # 種類の書き換えと全員の追加は、1つのまとまりとして起きる。依頼者のメンバーシップは確かめない。
            step(:convert) do |s|
              guard { s.kind == :closed && s.members.include?(0) }
              update(:kind) { :open }
              update(:members) { s.joined ? Set[0, 1, 2] : Set[0, 1] }
            end
          end
        end

        # アカウントにユーザー 2 が加わる（User.create! と after_create_commit の grant_membership_to_open_rooms）。
        process :join do
          step(:create) { |_s| update(:joined) { true } }
          # 開いたルームすべてに、1つの SQL 文でメンバーシップを足す。
          # 消えたルームは、SQL 文の対象にならない（rooms から選ぶ）。
          step(:grant) { |s| update(:members) { s.kind == :open && s.exists ? s.members.add(2) : s.members } }
        end

        # 破棄のジョブ（Room::DestroyJob）。再試行する。
        process :job, crash: :restart do
          step(:wait) { |s| guard { s.job_queued } }
          step(:delete_messages) { |_s| update(:messages) { 0 } }
          step(:delete_room) do |_s|
            update(:exists) { false }
            update(:members) { Set[] }
          end
        end

        invariant(:no_one_let_in) { |s| implies(s.emptied && s.exists, s.members.empty?) }

        # 検証が空虚にならないための、到達できることの確認。
        reachable(:room_destroyed) { |s| !s.exists }
        reachable(:opened_while_closed) { |s| s.kind == :open && s.members.include?(1) && !s.joined }
        reachable(:newcomer_member) { |s| s.members.include?(2) }
        reachable(:destroyed_after_open) { |s| s.emptied && s.kind == :open }
      end
    end
  end
end
