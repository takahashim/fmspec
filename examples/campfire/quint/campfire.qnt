// Campfire のルームの破棄と、ユーザーの参加・ルームの公開の競合（変種 campfire）。
// 対応表（docs/plans/campfire_mapping.md）だけを元に書いた。
module campfire {
  type Kind = Open | Closed

  // ユーザー 0 と 1 は既存、2 はあとからアカウントに加わる。
  var kind: Kind
  var members: Set[int]
  var joined: bool
  var emptied: bool
  var jobQueued: bool
  var messages: int
  var roomExists: bool
  // プロセスのプログラムカウンタ。
  var dPc: str      // 破棄の要求: read, txn, enqueue, done, crashed
  var wasOpen: bool
  var oPc: str      // ルームを開く要求: load, set_kind, grant_all, done
  var uPc: str      // ユーザーの参加: create, grant, done
  var jPc: str      // 破棄のジョブ: wait, delete_messages, delete_room, done
  var jCrashes: int

  val allUsers = Set(0, 1)

  action init = {
    nondet k = Set(Open, Closed).oneOf()
    all {
      kind' = k,
      members' = Set(0, 1),
      joined' = false,
      emptied' = false,
      jobQueued' = false,
      messages' = 1,
      roomExists' = true,
      dPc' = "read",
      wasOpen' = false,
      oPc' = "load",
      uPc' = "create",
      jPc' = "wait",
      jCrashes' = 0,
    }
  }

  // 破棄の要求。open? の判定は、読んだ種類で行う（古い読み）。
  action dRead = all {
    dPc == "read",
    wasOpen' = (kind == Open),
    dPc' = "txn",
    kind' = kind, members' = members, joined' = joined, emptied' = emptied, jobQueued' = jobQueued,
    messages' = messages, roomExists' = roomExists, oPc' = oPc, uPc' = uPc, jPc' = jPc, jCrashes' = jCrashes,
  }

  action dTxn = all {
    dPc == "txn",
    kind' = if (wasOpen) Closed else kind,
    members' = Set(),
    emptied' = true,
    dPc' = "enqueue",
    wasOpen' = wasOpen, joined' = joined, jobQueued' = jobQueued, messages' = messages, roomExists' = roomExists,
    oPc' = oPc, uPc' = uPc, jPc' = jPc, jCrashes' = jCrashes,
  }

  action dEnqueue = all {
    dPc == "enqueue",
    jobQueued' = true,
    dPc' = "done",
    kind' = kind, members' = members, joined' = joined, emptied' = emptied, wasOpen' = wasOpen,
    messages' = messages, roomExists' = roomExists, oPc' = oPc, uPc' = uPc, jPc' = jPc, jCrashes' = jCrashes,
  }

  // リクエストは落ちたら再試行しない。
  action dCrash = all {
    dPc != "done",
    dPc != "crashed",
    dPc' = "crashed",
    kind' = kind, members' = members, joined' = joined, emptied' = emptied, jobQueued' = jobQueued,
    wasOpen' = wasOpen, messages' = messages, roomExists' = roomExists, oPc' = oPc, uPc' = uPc, jPc' = jPc,
    jCrashes' = jCrashes,
  }

  // ルームを開く要求。依頼者（ユーザー 0）がメンバーのときだけ始まる。種類の書き換えと全員の追加は別のステップ。
  action oLoad = all {
    oPc == "load",
    kind == Closed,
    members.contains(0),
    oPc' = "set_kind",
    kind' = kind, members' = members, joined' = joined, emptied' = emptied, jobQueued' = jobQueued,
    wasOpen' = wasOpen, messages' = messages, roomExists' = roomExists, dPc' = dPc, uPc' = uPc, jPc' = jPc,
    jCrashes' = jCrashes,
  }

  action oSetKind = all {
    oPc == "set_kind",
    kind' = Open,
    oPc' = "grant_all",
    members' = members, joined' = joined, emptied' = emptied, jobQueued' = jobQueued,
    wasOpen' = wasOpen, messages' = messages, roomExists' = roomExists, dPc' = dPc, uPc' = uPc, jPc' = jPc,
    jCrashes' = jCrashes,
  }

  action oGrantAll = all {
    oPc == "grant_all",
    members' = if (joined) Set(0, 1, 2) else Set(0, 1),
    oPc' = "done",
    kind' = kind, joined' = joined, emptied' = emptied, jobQueued' = jobQueued,
    wasOpen' = wasOpen, messages' = messages, roomExists' = roomExists, dPc' = dPc, uPc' = uPc, jPc' = jPc,
    jCrashes' = jCrashes,
  }

  // ユーザーの参加。
  action uCreate = all {
    uPc == "create",
    joined' = true,
    uPc' = "grant",
    kind' = kind, members' = members, emptied' = emptied, jobQueued' = jobQueued,
    wasOpen' = wasOpen, messages' = messages, roomExists' = roomExists, dPc' = dPc, oPc' = oPc, jPc' = jPc,
    jCrashes' = jCrashes,
  }

  action uGrant = all {
    uPc == "grant",
    members' = if (kind == Open) members.union(Set(2)) else members,
    uPc' = "done",
    kind' = kind, joined' = joined, emptied' = emptied, jobQueued' = jobQueued,
    wasOpen' = wasOpen, messages' = messages, roomExists' = roomExists, dPc' = dPc, oPc' = oPc, jPc' = jPc,
    jCrashes' = jCrashes,
  }

  // 破棄のジョブ。落ちたら最初からやり直す（1回まで）。
  action jWait = all {
    jPc == "wait",
    jobQueued,
    jPc' = "delete_messages",
    kind' = kind, members' = members, joined' = joined, emptied' = emptied, jobQueued' = jobQueued,
    wasOpen' = wasOpen, messages' = messages, roomExists' = roomExists, dPc' = dPc, oPc' = oPc, uPc' = uPc,
    jCrashes' = jCrashes,
  }

  action jDeleteMessages = all {
    jPc == "delete_messages",
    messages' = 0,
    jPc' = "delete_room",
    kind' = kind, members' = members, joined' = joined, emptied' = emptied, jobQueued' = jobQueued,
    wasOpen' = wasOpen, roomExists' = roomExists, dPc' = dPc, oPc' = oPc, uPc' = uPc, jCrashes' = jCrashes,
  }

  action jDeleteRoom = all {
    jPc == "delete_room",
    roomExists' = false,
    members' = Set(),
    jPc' = "done",
    kind' = kind, joined' = joined, emptied' = emptied, jobQueued' = jobQueued,
    wasOpen' = wasOpen, messages' = messages, dPc' = dPc, oPc' = oPc, uPc' = uPc, jCrashes' = jCrashes,
  }

  action jCrash = all {
    jPc != "done",
    jCrashes < 1,
    jPc' = "wait",
    jCrashes' = jCrashes + 1,
    kind' = kind, members' = members, joined' = joined, emptied' = emptied, jobQueued' = jobQueued,
    wasOpen' = wasOpen, messages' = messages, roomExists' = roomExists, dPc' = dPc, oPc' = oPc, uPc' = uPc,
  }

  action step = any {
    dRead, dTxn, dEnqueue, dCrash,
    oLoad, oSetKind, oGrantAll,
    uCreate, uGrant,
    jWait, jDeleteMessages, jDeleteRoom, jCrash,
  }

  val noOneLetIn = (emptied and roomExists).implies(members == Set())
}
