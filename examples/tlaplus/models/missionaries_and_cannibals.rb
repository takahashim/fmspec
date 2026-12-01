# frozen_string_literal: true

# vendor/tlaplus-examples/MissionariesAndCannibals.tla を DSL で書いたもの。
# Missionaries = {m1, m2, m3}、Cannibals = {c1, c2, c3}。
# 不変条件 solution（東岸が空でない）が破れることが、川を渡りきる手順の発見にあたる。
Fmspec.define(:missionaries_and_cannibals) do
  person = enum(:person, :m1, :m2, :m3, :c1, :c2, :c3)
  side = enum(:side, :e, :w)
  constant :missionaries, set_of(person), Set[:m1, :m2, :m3]
  constant :cannibals, set_of(person), Set[:c1, :c2, :c3]
  state :bank_of_boat, side, initial: :e
  state :who_is_on_bank, map_of(side, set_of(person)), initial: { e: Set[:m1, :m2, :m3, :c1, :c2, :c3], w: Set[] }

  # 宣教師がいないか、宣教師が人食い人種より少なくない。c と m は人食い人種と宣教師の集合。
  define_ast(:safe) { |c, m, group| group.subset?(c) || group.intersection(c).size <= group.intersection(m).size }

  action :move, boat: set_of(person) do |s, boat|
    here = let_ast { s.bank_of_boat }
    there = let_ast { ite(here == :e, :w, :e) }
    left = let_ast { s.who_is_on_bank[here].difference(boat) }
    arrived = let_ast { s.who_is_on_bank[there].union(boat) }
    guard_ast { boat.subset?(s.who_is_on_bank[here]) }
    guard_ast { boat.size >= 1 && boat.size <= 2 }
    guard_ast { safe(s.cannibals, s.missionaries, left) && safe(s.cannibals, s.missionaries, arrived) }
    update_ast(:bank_of_boat) { there }
    update_ast(:who_is_on_bank) { s.who_is_on_bank.put(here, left).put(there, arrived) }
  end

  invariant_ast(:solution) { |s| !s.who_is_on_bank[:e].empty? }
end
