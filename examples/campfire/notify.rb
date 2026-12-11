# frozen_string_literal: true

# Campfire（basecamp/once-campfire、8a58768）のメッセージ通知。受け手1人に絞る。作者は別のユーザーで、
# 受け手のメンバーシップだけを調べる。
#
# 未読は、メッセージの作成のトランザクションの中で決める（Room#unread_memberships）。
# Web Push は、コミットのあとで積むジョブが、実行時の状態で宛先を決める（Room::MessagePusher）。
# 2つの判定は、別の時刻に、別の状態を見る。
#
# 性質：メッセージの作成時に接続していた（その場で見た）受け手に、通知は届かない（no_push_to_who_saw_it）。
module CampfireExamples
  module Notify
    def self.define
      Fmspec.define(:campfire_notify) do
        involvements = enum(:involvement, :invisible, :nothing, :mentions, :everything)
        state :involvement, involvements, initial_in: involvements
        state :mentioned, bool, initial_in: bool
        state :connected, bool, initial: false
        state :subscribed, bool, initial: true
        state :active, bool, initial: true
        state :unread, bool, initial: false
        state :pushes, int(0..2), initial: 0
        state :posted, bool, initial: false
        state :connected_at_post, bool, initial: false
        state :job_queued, bool, initial: false

        # 環境：受け手の接続と、ユーザーの停止。
        action :connect do |s|
          guard { !s.connected }
          update(:connected) { true }
          update(:unread) { false }
        end

        action :disconnect do |s|
          guard { s.connected }
          update(:connected) { false }
        end

        action :toggle_ban do |s|
          update(:active) { !s.active }
        end

        # メッセージの作成。リクエストは、コミットのあとで落ちうる（落ちたら再試行しない）。
        process :post, crash: :abort do
          step(:create) do |s|
            update(:posted) { true }
            update(:connected_at_post) { s.connected }
            update(:unread) { s.involvement != :invisible && !s.connected ? true : s.unread }
          end
          step(:enqueue) { |_s| update(:job_queued) { true } }
        end

        # 通知のジョブ。実行時の状態で、宛先を決める。
        process :job do
          step(:run) do |s|
            guard { s.job_queued }
            eligible = expr do
              s.active && s.subscribed && !s.connected &&
                (s.involvement == :everything || (s.involvement == :mentions && s.mentioned))
            end
            update(:pushes) { eligible ? min(s.pushes + 1, 2) : s.pushes }
          end
        end

        # 作成の時点で接続していた人（メッセージを見た人）に、通知は届かない。
        invariant(:no_push_to_who_saw_it) { |s| implies(s.pushes > 0, !s.connected_at_post) }

        reachable(:pushed) { |s| s.pushes > 0 }
        reachable(:unread_without_push) { |s| s.unread && s.post[0].done && s.job[0].done && s.pushes == 0 }
      end
    end
  end
end
