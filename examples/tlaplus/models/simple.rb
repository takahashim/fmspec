# frozen_string_literal: true

# vendor/tlaplus-examples/Simple.tla（Lamport の Teaching Concurrency の例）を、DSL の process で書いたもの。N = 5。
# PlusCal のプロセス proc \in 0..N-1 は、インスタンスが5つのプロセス worker になる。
# PlusCal のラベル a、b はステップに、pc はインスタンスごとのプログラムカウンタに、"Done" は :done にあたる。
# PlusCal の翻訳は、すべてのプロセスが終わった状態に足踏みの遷移（Terminating）を加える。
# DSL の process は、terminal を書かなければ「すべてのインスタンスが :done」を終端条件にする。
Fmspec.define(:simple) do
  n = 5
  index = int(0..(n - 1))
  bit = int(0..1)
  zeros = (0...n).to_h { |i| [i, 0] }
  state :x, map_of(index, bit), initial: zeros
  state :y, map_of(index, bit), initial: zeros

  process :worker, count: n do |id|
    step(:a) { |s| update_ast(:x) { s.x.put(id, 1) } }
    step(:b) { |s| update_ast(:y) { s.y.put(id, s.x[(id - 1) % n]) } }
  end

  invariant_ast(:p_correct) do |s|
    implies(s.worker.all? { |w| w.done }, s.worker.any? { |_w, i| s.y[i] == 1 })
  end

  invariant_ast(:inv) do |s|
    s.worker.all? { |w, i| implies(w.pc == :b || w.done, s.x[i] == 1) } &&
      (s.worker.any? { |w| !w.done } || s.worker.any? { |_w, i| s.y[i] == 1 })
  end
end
