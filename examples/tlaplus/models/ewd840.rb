# frozen_string_literal: true

# vendor/tlaplus-examples/EWD840.tla（Dijkstra のリング上の終了検出）を DSL で書いたもの。N = 3。
# active と color は、ノードの全体を定義域とする関数なので、すべてのキーを持つ Map で表す。
# 初期状態は、active と color のすべての組み合わせと、トークンのすべての位置である。
Fmspec.define(:ewd840) do
  n = 3
  node = int(0..(n - 1))
  color = enum(:color, :white, :black)
  all_maps = ->(values) { values.repeated_permutation(n).map { |vs| (0...n).zip(vs).to_h } }
  state :active, map_of(node, bool), initial_in: all_maps.([false, true])
  state :color, map_of(node, color), initial_in: all_maps.(%i[white black])
  state :tpos, node, initial_in: node
  state :tcolor, color, initial: :black

  action :initiate_probe do |s|
    guard_ast { s.tpos == 0 && (s.tcolor == :black || s.color[0] == :black) }
    update_ast(:tpos) { n - 1 }
    update_ast(:tcolor) { :white }
    update_ast(:color) { s.color.put(0, :white) }
  end

  action :pass_token, i: 1..(n - 1) do |s, i|
    guard_ast { s.tpos == i && (!s.active[i] || s.color[i] == :black || s.tcolor == :black) }
    update_ast(:tpos) { i - 1 }
    update_ast(:tcolor) { ite(s.color[i] == :black, :black, s.tcolor) }
    update_ast(:color) { s.color.put(i, :white) }
  end

  action :send_msg, i: node, j: node do |s, i, j|
    guard_ast { s.active[i] && i != j }
    update_ast(:active) { s.active.put(j, true) }
    update_ast(:color) { s.color.put(i, ite(j > i, :black, s.color[i])) }
  end

  action :deactivate, i: node do |s, i|
    guard_ast { s.active[i] }
    update_ast(:active) { s.active.put(i, false) }
  end

  # node は名前のない範囲の型なので、Map のキーをたどる。
  invariant_ast(:termination_detection) do |s|
    implies(s.tpos == 0 && s.tcolor == :white && s.color[0] == :white && !s.active[0],
            forall(s.active) { |i| !s.active[i] })
  end

  invariant_ast(:inv) do |s|
    forall(s.active) { |i| implies(s.tpos < i, !s.active[i]) } ||
      exists(s.color) { |j| j <= s.tpos && s.color[j] == :black } ||
      s.tcolor == :black
  end
end
