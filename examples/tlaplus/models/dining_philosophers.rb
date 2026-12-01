# frozen_string_literal: true

# vendor/tlaplus-examples/DiningPhilosophers.tla を DSL で書いたもの。N = 5。
# 偶数番の哲学者は右のフォークから、奇数番は左のフォークから取る。
# TLA+ の不変条件 NoDeadlock（ENABLED Next）は、fmspec のデッドロック検査にあたる。
Fmspec.define(:dining_philosophers) do
  n = 5
  phil = int(1..n)
  state :philosophers, map_of(phil, set_of(phil)), initial: (1..n).to_h { |p| [p, Set[]] }
  state :forks, set_of(phil), initial: Set[*1..n]

  action :take_left, p: phil do |s, p|
    guard_ast { implies(p % 2 == 0, s.philosophers[p] == Set[p % n + 1]) }
    guard_ast { s.forks.include?(p) }
    update_ast(:forks) { s.forks.delete(p) }
    update_ast(:philosophers) { s.philosophers.put(p, s.philosophers[p].add(p)) }
  end

  action :take_right, p: phil do |s, p|
    right = let_ast { p % n + 1 }
    guard_ast { implies(p % 2 == 1, s.philosophers[p] == Set[p]) }
    guard_ast { s.forks.include?(right) }
    update_ast(:forks) { s.forks.delete(right) }
    update_ast(:philosophers) { s.philosophers.put(p, s.philosophers[p].add(right)) }
  end

  action :release, p: phil do |s, p|
    right = let_ast { p % n + 1 }
    guard_ast { s.philosophers[p] == Set[p, right] }
    update_ast(:forks) { s.forks.union(Set[p, right]) }
    update_ast(:philosophers) { s.philosophers.put(p, Set[]) }
  end
end
