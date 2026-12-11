// Campfire のメッセージ通知（Room#unread_memberships と Room::MessagePusher）。
// 受け手1人に絞る。作者は別のユーザーで、受け手のメンバーシップだけを調べる。
module notify {
  type Involvement = Invisible | Nothing | Mentions | Everything

  var involvement: Involvement
  var connected: bool
  var mentioned: bool
  var subscribed: bool
  var active: bool
  var unread: bool
  var pushes: int
  var posted: bool
  var connectedAtPost: bool
  var jobQueued: bool
  var postPc: str   // create, enqueue, done, crashed
  var jobPc: str    // wait, push, done

  action init = {
    nondet inv = Set(Invisible, Nothing, Mentions, Everything).oneOf()
    nondet m = Set(true, false).oneOf()
    all {
      involvement' = inv,
      connected' = false,
      mentioned' = m,
      subscribed' = true,
      active' = true,
      unread' = false,
      pushes' = 0,
      posted' = false,
      connectedAtPost' = false,
      jobQueued' = false,
      postPc' = "create",
      jobPc' = "wait",
    }
  }

  // 受け手が通知の対象か（MessagePusher の条件）。
  def eligible(inv: Involvement, conn: bool, ment: bool, sub: bool, act: bool): bool =
    act and sub and not(conn) and (inv == Everything or (inv == Mentions and ment))

  // 環境：受け手の接続、通知の購読は変わらない、ユーザーの停止。
  action connect = all {
    not(connected),
    connected' = true,
    unread' = false,
    involvement' = involvement, mentioned' = mentioned, subscribed' = subscribed, active' = active,
    pushes' = pushes, posted' = posted, connectedAtPost' = connectedAtPost, jobQueued' = jobQueued,
    postPc' = postPc, jobPc' = jobPc,
  }

  action disconnect = all {
    connected,
    connected' = false,
    involvement' = involvement, mentioned' = mentioned, subscribed' = subscribed, active' = active,
    unread' = unread, pushes' = pushes, posted' = posted, connectedAtPost' = connectedAtPost,
    jobQueued' = jobQueued, postPc' = postPc, jobPc' = jobPc,
  }

  action toggleBan = all {
    active' = not(active),
    involvement' = involvement, connected' = connected, mentioned' = mentioned, subscribed' = subscribed,
    unread' = unread, pushes' = pushes, posted' = posted, connectedAtPost' = connectedAtPost,
    jobQueued' = jobQueued, postPc' = postPc, jobPc' = jobPc,
  }

  // メッセージの作成（トランザクションの中）：不可視でなく、接続していなければ、未読にする。
  action postCreate = all {
    postPc == "create",
    posted' = true,
    connectedAtPost' = connected,
    unread' = if (involvement != Invisible and not(connected)) true else unread,
    postPc' = "enqueue",
    involvement' = involvement, connected' = connected, mentioned' = mentioned, subscribed' = subscribed,
    active' = active, pushes' = pushes, jobQueued' = jobQueued, jobPc' = jobPc,
  }

  // コミットのあとで、通知のジョブを積む。
  action postEnqueue = all {
    postPc == "enqueue",
    jobQueued' = true,
    postPc' = "done",
    involvement' = involvement, connected' = connected, mentioned' = mentioned, subscribed' = subscribed,
    active' = active, unread' = unread, pushes' = pushes, posted' = posted, connectedAtPost' = connectedAtPost,
    jobPc' = jobPc,
  }

  // リクエストが、コミットのあとで落ちる。ジョブは積まれない。
  action postCrash = all {
    postPc == "enqueue",
    postPc' = "crashed",
    involvement' = involvement, connected' = connected, mentioned' = mentioned, subscribed' = subscribed,
    active' = active, unread' = unread, pushes' = pushes, posted' = posted, connectedAtPost' = connectedAtPost,
    jobQueued' = jobQueued, jobPc' = jobPc,
  }

  // 通知のジョブ：実行時の状態で、宛先を決める。
  action jobRun = all {
    jobPc == "wait",
    jobQueued,
    pushes' = if (eligible(involvement, connected, mentioned, subscribed, active)) pushes + 1 else pushes,
    jobPc' = "done",
    involvement' = involvement, connected' = connected, mentioned' = mentioned, subscribed' = subscribed,
    active' = active, unread' = unread, posted' = posted, connectedAtPost' = connectedAtPost,
    jobQueued' = jobQueued, postPc' = postPc,
  }

  action step = any { connect, disconnect, toggleBan, postCreate, postEnqueue, postCrash, jobRun }

  // 作成の時点で接続していた人（メッセージを見た人）に、通知は届かない。
  val noPushToWhoSawIt = pushes > 0 implies not(connectedAtPost)
}
