# frozen_string_literal: true

# vendor/tlaplus-examples/GermanControl.tla（German のキャッシュコヒーレンスのプロトコルの制御部分）を DSL で書いたもの。
# NODE = {n1, n2}。NoNode は Option の値なしで表す。
# MCGermanControl.cfg は SYMMETRY でノードの入れ替えをまとめるが、fmspec に対称性の削減はないので、
# 比較では SYMMETRY を外して TLC にかける。
Fmspec.define(:german_control) do
  node = enum(:node, :n1, :n2)
  cache_state = enum(:cache_state, :i, :s, :e)
  req = enum(:req, :empty, :req_s, :req_e)
  msg2 = enum(:msg2, :empty, :inv, :gnt_s, :gnt_e)
  msg3 = enum(:msg3, :empty, :inv_ack)
  all = ->(value) { node.labels.to_h { |n| [n, value] } }
  state :cache, map_of(node, cache_state), initial: all.(:i)
  state :chan1, map_of(node, req), initial: all.(:empty)
  state :chan2, map_of(node, msg2), initial: all.(:empty)
  state :chan3, map_of(node, msg3), initial: all.(:empty)
  state :inv_set, set_of(node), initial: Set[]
  state :shr_set, set_of(node), initial: Set[]
  state :ex_gntd, bool, initial: false
  state :cur_cmd, req, initial: :empty
  state :cur_ptr, option(node), initial: nil

  action :send_req, i: node, exclusive: bool do |s, i, exclusive|
    guard_ast { s.chan1[i] == :empty }
    guard_ast { ite(exclusive, s.cache[i] != :e, s.cache[i] == :i) }
    update_ast(:chan1) { s.chan1.put(i, ite(exclusive, :req_e, :req_s)) }
  end

  action :recv_req, i: node do |s, i|
    guard_ast { s.cur_cmd == :empty && s.chan1[i] != :empty }
    update_ast(:cur_cmd) { s.chan1[i] }
    update_ast(:cur_ptr) { some(i) }
    update_ast(:chan1) { s.chan1.put(i, :empty) }
    update_ast(:inv_set) { s.shr_set }
  end

  action :send_inv, i: node do |s, i|
    guard_ast { s.chan2[i] == :empty && s.inv_set.include?(i) }
    guard_ast { s.cur_cmd == :req_e || (s.cur_cmd == :req_s && s.ex_gntd) }
    update_ast(:chan2) { s.chan2.put(i, :inv) }
    update_ast(:inv_set) { s.inv_set.delete(i) }
  end

  action :send_inv_ack, i: node do |s, i|
    guard_ast { s.chan2[i] == :inv && s.chan3[i] == :empty }
    update_ast(:chan2) { s.chan2.put(i, :empty) }
    update_ast(:chan3) { s.chan3.put(i, :inv_ack) }
    update_ast(:cache) { s.cache.put(i, :i) }
  end

  action :recv_inv_ack, i: node do |s, i|
    guard_ast { s.chan3[i] == :inv_ack && s.cur_cmd != :empty }
    update_ast(:chan3) { s.chan3.put(i, :empty) }
    update_ast(:shr_set) { s.shr_set.delete(i) }
    update_ast(:ex_gntd) { false }
  end

  action :send_gnt, i: node do |s, i|
    guard_ast { s.cur_cmd != :empty && s.cur_ptr == some(i) && s.chan2[i] == :empty && !s.ex_gntd }
    guard_ast { implies(s.cur_cmd == :req_e, s.shr_set.empty?) }
    update_ast(:chan2) { s.chan2.put(i, ite(s.cur_cmd == :req_s, :gnt_s, :gnt_e)) }
    update_ast(:shr_set) { s.shr_set.add(i) }
    update_ast(:ex_gntd) { s.cur_cmd == :req_e }
    update_ast(:cur_cmd) { :empty }
    update_ast(:cur_ptr) { nil }
  end

  action :recv_gnt, i: node do |s, i|
    guard_ast { s.chan2[i] == :gnt_s || s.chan2[i] == :gnt_e }
    update_ast(:cache) { s.cache.put(i, ite(s.chan2[i] == :gnt_s, :s, :e)) }
    update_ast(:chan2) { s.chan2.put(i, :empty) }
  end

  invariant_ast(:coherence) do |s|
    forall(:node) do |i|
      forall(:node) do |j|
        implies(i != j,
                implies(s.cache[i] == :e, s.cache[j] == :i) &&
                implies(s.cache[i] == :s, s.cache[j] == :i || s.cache[j] == :s))
      end
    end
  end
end
