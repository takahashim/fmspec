# frozen_string_literal: true

# vendor/tlaplus-examples/Peterson.tla（Peterson の排他アルゴリズム）を、DSL の process で書いたもの。
# PlusCal のプロセス proc \in 1..2 は、インスタンスが2つのプロセス worker になる。
# インスタンスの番号 id（0 と 1）が、PlusCal の self（1 と 2）の id + 1 にあたる。
Fmspec.define(:peterson) do
  me = int(1..2)
  state :c, map_of(me, bool), initial: { 1 => false, 2 => false }
  state :turn, me, initial: 1

  process :worker, count: 2 do |id|
    this = id + 1
    other = this == 1 ? 2 : 1
    step(:a0) { |_s| unchanged }
    step(:a1) { |s| update(:c) { s.c.put(this, true) } }
    step(:a2) { |_s| update(:turn) { other } }
    step(:a3) { |s| guard { !s.c[other] || s.turn == this } }
    step(:cs) { |_s| unchanged }
    step(:a4) do |s|
      update(:c) { s.c.put(this, false) }
      goto :a0
    end
  end

  # pc がラベルのどれかであること。
  define(:trying) { |pc| any(pc == :a2, pc == :a3, pc == :cs, pc == :a4) }
  define(:critical) { |pc| pc == :cs || pc == :a4 }
  define(:idle) { |pc| any(pc == :a0, pc == :a1, pc == :a2) }

  invariant(:inv) do |s|
    (s.c[1] == trying(s.worker[0].pc) && s.c[2] == trying(s.worker[1].pc)) &&
      (implies(critical(s.worker[0].pc), s.turn == 1 || idle(s.worker[1].pc)) &&
       implies(critical(s.worker[1].pc), s.turn == 2 || idle(s.worker[0].pc))) &&
      !(critical(s.worker[0].pc) && critical(s.worker[1].pc))
  end
end
