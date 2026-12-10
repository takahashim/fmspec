//! 上限のない応答（`leads_to`）の反例探索（docs/plans/liveness.md の段階1）。
//!
//! 到達可能な状態と遷移のグラフ（[`crate::graph::explore`]）の上で、「トリガーが真になった状態から、応答が真にならないまま
//! 続く公平な実行」を探す。実行は、無限の遷移の列（lasso：接頭辞と、同じ状態に戻る閉路）か、有効な遷移のない状態で終わる
//! 有限の列である。トリガーと応答は状態述語である。
//!
//! 公平性は弱公平性で、操作単位に仮定する。閉路の上で、公平な操作が「閉路の中で実行される」か「閉路のどこかの状態で
//! 有効でない」ならば、その閉路は公平である。
//!
//! 探索器の報告であり、判定ゲートの検査を受けない。完走したグラフで反例がなくても、検証済みとは主張しない。

use crate::budget::EvalBudget;
use crate::graph::Graph;
use fmspec_core::kernel::checked::CheckedModel;
use fmspec_core::kernel::semantics::Conditions;
use std::collections::VecDeque;

/// 反例。`prefix` は初期状態からトリガーの状態をへて閉路の始点までの遷移（`Graph::edges` の添字）、
/// `cycle` は始点に戻る閉路の遷移である。有限の実行の反例では `cycle` は空で、`prefix` の末尾の状態に有効な遷移がない。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counterexample {
    pub initial: usize,
    pub prefix: Vec<usize>,
    pub cycle: Vec<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LeadsTo {
    /// グラフを集めきり、公平な反例がない。
    NoCounterexample,
    Counterexample(Counterexample),
    /// グラフを集めきれなかったか、述語の評価が失敗した。何も主張しない。
    Unknown,
}

fn holds(model: &CheckedModel, c: &Conditions, s: &Vec<i64>, budget: &EvalBudget) -> Option<bool> {
    let r = budget.run(|st| model.invariants(c, s, st)).ok()?;
    match r {
        None => Some(true),
        Some((_, Ok(false))) => Some(false),
        Some(_) => None,
    }
}

/// 弱公平な操作 `fair`（操作の添字）の下で、`trigger` のあとに `response` が真にならない実行を探す。
pub fn leads_to(
    model: &CheckedModel,
    g: &Graph,
    trigger: &Conditions,
    response: &Conditions,
    fair: &[usize],
    budget: &EvalBudget,
) -> LeadsTo {
    if !g.complete {
        return LeadsTo::Unknown;
    }
    let n = g.states.len();
    let mut p = vec![false; n];
    let mut q = vec![false; n];
    for i in 0..n {
        match (
            holds(model, trigger, &g.states[i], budget),
            holds(model, response, &g.states[i], budget),
        ) {
            (Some(a), Some(b)) => {
                p[i] = a;
                q[i] = b;
            }
            _ => return LeadsTo::Unknown,
        }
    }
    // 各状態から出る遷移（添字）。応答が真にならない状態だけの部分グラフ H の辺は、行き先も ¬q の遷移。
    let mut out: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (k, e) in g.edges.iter().enumerate() {
        out[e.from].push(k);
    }
    let in_h = |e: usize| -> Option<usize> {
        let to = g.edges[e].to?;
        (!q[to]).then_some(to)
    };
    // 1つ以上の遷移がある状態で、公平な操作が有効かどうか。
    let enabled = |s: usize, a: usize| out[s].iter().any(|&k| g.edges[k].action == a);

    // ¬q の状態のうち、トリガーから H でたどれる状態の集合 R と、トリガーまでの H の経路（幅優先）。
    let mut dist: Vec<Option<usize>> = vec![None; n];
    let mut via: Vec<Option<usize>> = vec![None; n];
    let mut queue = VecDeque::new();
    for s in 0..n {
        if p[s] && !q[s] {
            dist[s] = Some(0);
            queue.push_back(s);
        }
    }
    let mut order = Vec::new();
    while let Some(s) = queue.pop_front() {
        order.push(s);
        for &k in &out[s] {
            if let Some(t) = in_h(k) {
                if dist[t].is_none() {
                    dist[t] = Some(dist[s].unwrap_or(0) + 1);
                    via[t] = Some(k);
                    queue.push_back(t);
                }
            }
        }
    }

    // 有限の実行：R の状態で、有効な遷移が1つもない。
    for &s in &order {
        if out[s].is_empty() {
            return LeadsTo::Counterexample(finite(g, &dist, &via, s));
        }
    }

    // 公平な閉路を持つ強連結成分（R の中、H の辺）。
    for scc in sccs(&order, n, &out, &in_h) {
        let inside = |s: usize| scc.contains(&s);
        let cyclic = scc.len() > 1 || out[scc[0]].iter().any(|&k| in_h(k) == Some(scc[0]));
        if !cyclic {
            continue;
        }
        // 閉路が通るべき辺（公平な操作を実行する辺）か状態（その操作が有効でない状態）。
        let mut must_edges = Vec::new();
        let mut must_states = Vec::new();
        let mut unfair = false;
        for &a in fair {
            let edge = scc
                .iter()
                .flat_map(|&s| out[s].iter().copied())
                .find(|&k| g.edges[k].action == a && in_h(k).is_some_and(inside));
            if let Some(k) = edge {
                must_edges.push(k);
            } else if let Some(&s) = scc.iter().find(|&&s| !enabled(s, a)) {
                must_states.push(s);
            } else {
                unfair = true;
                break;
            }
        }
        if unfair {
            continue;
        }
        let start = scc[0];
        let mut cycle = Vec::new();
        let mut at = start;
        for k in &must_edges {
            let from = g.edges[*k].from;
            cycle.extend(path(g, &out, &in_h, &inside, at, from));
            cycle.push(*k);
            at = in_h(*k).unwrap_or(start);
        }
        for &s in &must_states {
            cycle.extend(path(g, &out, &in_h, &inside, at, s));
            at = s;
        }
        cycle.extend(path(g, &out, &in_h, &inside, at, start));
        if cycle.is_empty() {
            // 自己ループなど、必要な点がないとき。成分の中の閉路を1つ作る。
            let k = out[start].iter().copied().find(|&k| in_h(k).is_some_and(inside));
            match k {
                Some(k) => {
                    cycle.push(k);
                    cycle.extend(path(g, &out, &in_h, &inside, in_h(k).unwrap_or(start), start));
                }
                None => continue,
            }
        }
        let mut c = finite(g, &dist, &via, start);
        c.cycle = cycle;
        return LeadsTo::Counterexample(c);
    }
    LeadsTo::NoCounterexample
}

/// 初期状態から、トリガーの状態をへて `s` に至る遷移の列。
fn finite(g: &Graph, dist: &[Option<usize>], via: &[Option<usize>], s: usize) -> Counterexample {
    // H の経路をトリガーの状態までさかのぼる。
    let mut tail = Vec::new();
    let mut at = s;
    while dist[at] != Some(0) {
        let Some(k) = via[at] else { break };
        tail.push(k);
        at = g.edges[k].from;
    }
    tail.reverse();
    // トリガーの状態までの、グラフ全体での最短の経路（最初に到達した遷移の連鎖）。
    let mut head = Vec::new();
    let mut cur = at;
    while let Some(k) = g.parent[cur] {
        head.push(k);
        cur = g.edges[k].from;
    }
    head.reverse();
    head.extend(tail);
    Counterexample {
        initial: cur,
        prefix: head,
        cycle: Vec::new(),
    }
}

/// `from` から `to` への、成分の中の最短の遷移の列。
fn path(
    g: &Graph,
    out: &[Vec<usize>],
    in_h: &dyn Fn(usize) -> Option<usize>,
    inside: &dyn Fn(usize) -> bool,
    from: usize,
    to: usize,
) -> Vec<usize> {
    if from == to {
        return Vec::new();
    }
    let mut prev: Vec<Option<usize>> = vec![None; g.states.len()];
    let mut seen = vec![false; g.states.len()];
    seen[from] = true;
    let mut queue = VecDeque::from([from]);
    while let Some(s) = queue.pop_front() {
        for &k in &out[s] {
            if let Some(t) = in_h(k).filter(|&t| inside(t)) {
                if !seen[t] {
                    seen[t] = true;
                    prev[t] = Some(k);
                    if t == to {
                        let mut ks = Vec::new();
                        let mut at = to;
                        while at != from {
                            let Some(k) = prev[at] else { break };
                            ks.push(k);
                            at = g.edges[k].from;
                        }
                        ks.reverse();
                        return ks;
                    }
                    queue.push_back(t);
                }
            }
        }
    }
    Vec::new()
}

/// `order` の状態からなる、辺 `in_h` の強連結成分（Tarjan。再帰を使わない）。
fn sccs(order: &[usize], n: usize, out: &[Vec<usize>], in_h: &dyn Fn(usize) -> Option<usize>) -> Vec<Vec<usize>> {
    let mut index = vec![usize::MAX; n];
    let mut low = vec![0usize; n];
    let mut on = vec![false; n];
    let mut stack = Vec::new();
    let mut result = Vec::new();
    let mut counter = 0;
    for &root in order {
        if index[root] != usize::MAX {
            continue;
        }
        let mut work = vec![(root, 0usize)];
        index[root] = counter;
        low[root] = counter;
        counter += 1;
        stack.push(root);
        on[root] = true;
        while let Some(&(s, i)) = work.last() {
            if i < out[s].len() {
                if let Some(frame) = work.last_mut() {
                    frame.1 += 1;
                }
                if let Some(t) = in_h(out[s][i]) {
                    if index[t] == usize::MAX {
                        index[t] = counter;
                        low[t] = counter;
                        counter += 1;
                        stack.push(t);
                        on[t] = true;
                        work.push((t, 0));
                    } else if on[t] {
                        low[s] = low[s].min(index[t]);
                    }
                }
            } else {
                work.pop();
                if let Some(&(parent, _)) = work.last() {
                    low[parent] = low[parent].min(low[s]);
                }
                if low[s] == index[s] {
                    let mut comp = Vec::new();
                    while let Some(t) = stack.pop() {
                        on[t] = false;
                        comp.push(t);
                        if t == s {
                            break;
                        }
                    }
                    comp.sort_unstable();
                    result.push(comp);
                }
            }
        }
    }
    result
}
