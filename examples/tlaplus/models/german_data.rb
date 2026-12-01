# frozen_string_literal: true

# vendor/tlaplus-examples/GermanData.tla（German のプロトコルにデータの値を加えたもの）を DSL で書いたもの。
# NODE = {n1, n2}、DATA = {d1, d2}。NoNode と NoData は Option の値なしで表す。
# MCGermanData.cfg は SYMMETRY でノードとデータの入れ替えをまとめるが、比較では SYMMETRY を外して TLC にかける。
Fmspec.define(:german_data) do
  node = enum(:node, :n1, :n2)
  data = enum(:data, :d1, :d2)
  cache_state = enum(:cache_state, :i, :s, :e)
  req = enum(:req, :empty, :req_s, :req_e)
  msg2 = enum(:msg2, :empty, :inv, :gnt_s, :gnt_e)
  msg3 = enum(:msg3, :empty, :inv_ack)
  payload = option(data)
  line = record(state: cache_state, data: payload)
  all = ->(value) { node.labels.to_h { |n| [n, value] } }
  state :cache, map_of(node, line), initial: all.({ state: :i, data: nil })
  state :chan1, map_of(node, record(cmd: req, data: payload)), initial: all.({ cmd: :empty, data: nil })
  state :chan2, map_of(node, record(cmd: msg2, data: payload)), initial: all.({ cmd: :empty, data: nil })
  ack = record(cmd: msg3, data: payload)
  state :chan3, map_of(node, ack), initial: all.({ cmd: :empty, data: nil })
  state :inv_set, set_of(node), initial: Set[]
  state :shr_set, set_of(node), initial: Set[]
  state :ex_gntd, bool, initial: false
  state :cur_cmd, req, initial: :empty
  state :cur_ptr, option(node), initial: nil
  state :mem_data, data, initial_in: data
  state :aux_data, data, initial_in: data
  initially { |s| s.mem_data == s.aux_data }

  # [chan EXCEPT ![i].cmd = c] のように、メッセージの種類だけを変える。
  define(:with_cmd) { |msg, cmd| { cmd: cmd, data: msg[:data] } }

  action :store, i: node, d: data do |s, i, d|
    guard { s.cache[i][:state] == :e }
    update(:cache) { s.cache.put(i, { state: s.cache[i][:state], data: some(d) }) }
    update(:aux_data) { d }
  end

  action :send_req, i: node, exclusive: bool do |s, i, exclusive|
    guard { s.chan1[i][:cmd] == :empty }
    guard { ite(exclusive, s.cache[i][:state] != :e, s.cache[i][:state] == :i) }
    update(:chan1) { s.chan1.put(i, with_cmd(s.chan1[i], ite(exclusive, :req_e, :req_s))) }
  end

  action :recv_gnt, i: node do |s, i|
    guard { s.chan2[i][:cmd] == :gnt_s || s.chan2[i][:cmd] == :gnt_e }
    granted = let { ite(s.chan2[i][:cmd] == :gnt_s, :s, :e) }
    update(:cache) { s.cache.put(i, { state: granted, data: s.chan2[i][:data] }) }
    update(:chan2) { s.chan2.put(i, { cmd: :empty, data: nil }) }
  end

  action :send_inv_ack, i: node do |s, i|
    guard { s.chan2[i][:cmd] == :inv && s.chan3[i][:cmd] == :empty }
    written = let { ite(s.cache[i][:state] == :e, s.cache[i][:data], nil) }
    update(:chan2) { s.chan2.put(i, { cmd: :empty, data: nil }) }
    update(:chan3) { s.chan3.put(i, { cmd: :inv_ack, data: written }) }
    update(:cache) { s.cache.put(i, { state: :i, data: nil }) }
  end

  action :recv_req, i: node do |s, i|
    guard { s.cur_cmd == :empty && s.chan1[i][:cmd] != :empty }
    update(:cur_cmd) { s.chan1[i][:cmd] }
    update(:cur_ptr) { some(i) }
    update(:chan1) { s.chan1.put(i, with_cmd(s.chan1[i], :empty)) }
    update(:inv_set) { s.shr_set }
  end

  action :send_inv, i: node do |s, i|
    guard { s.chan2[i][:cmd] == :empty && s.inv_set.include?(i) }
    guard { s.cur_cmd == :req_e || (s.cur_cmd == :req_s && s.ex_gntd) }
    update(:chan2) { s.chan2.put(i, with_cmd(s.chan2[i], :inv)) }
    update(:inv_set) { s.inv_set.delete(i) }
  end

  # 排他的に与えていたなら、書き戻されたデータをメモリに入れ、チャネルのデータも消す。
  # そうでなければ、メッセージの種類だけを Empty にし、データは残す（元の仕様のとおり）。
  action :recv_inv_ack, i: node do |s, i|
    guard { s.chan3[i][:cmd] == :inv_ack && s.cur_cmd != :empty }
    update(:shr_set) { s.shr_set.delete(i) }
    update(:ex_gntd) { false }
    update(:mem_data) { ite(s.ex_gntd, s.chan3[i][:data].unwrap, s.mem_data) }
    update(:chan3) { s.chan3.put(i, ite(s.ex_gntd, { cmd: :empty, data: nil }, with_cmd(s.chan3[i], :empty))) }
  end

  action :send_gnt, i: node do |s, i|
    guard { s.cur_cmd != :empty && s.cur_ptr == some(i) && s.chan2[i][:cmd] == :empty && !s.ex_gntd }
    guard { implies(s.cur_cmd == :req_e, s.shr_set.empty?) }
    granted = let { ite(s.cur_cmd == :req_s, :gnt_s, :gnt_e) }
    update(:chan2) { s.chan2.put(i, { cmd: granted, data: some(s.mem_data) }) }
    update(:shr_set) { s.shr_set.add(i) }
    update(:ex_gntd) { s.cur_cmd == :req_e }
    update(:cur_cmd) { :empty }
    update(:cur_ptr) { nil }
  end

  invariant(:coherence) do |s|
    forall(:node) do |i|
      forall(:node) do |j|
        implies(i != j,
                implies(s.cache[i][:state] == :e, s.cache[j][:state] == :i) &&
                implies(s.cache[i][:state] == :s, s.cache[j][:state] == :i || s.cache[j][:state] == :s))
      end
    end
  end

  invariant(:data_prop) do |s|
    implies(!s.ex_gntd, s.mem_data == s.aux_data) &&
      forall(:node) { |i| implies(s.cache[i][:state] != :i, s.cache[i][:data] == some(s.aux_data)) }
  end

  invariant(:transaction_consistency) { |s| (s.cur_cmd == :empty) == s.cur_ptr.none? }

  invariant(:directory_accurate) do |s|
    forall(:node) { |i| implies(s.cache[i][:state] == :s || s.cache[i][:state] == :e, s.shr_set.include?(i)) }
  end

  invariant(:exclusive_isolation) do |s|
    forall(:node) do |i|
      implies(s.cache[i][:state] == :e,
              s.ex_gntd && forall(:node) { |j|
                i == j || (s.cache[j][:state] == :i && s.chan2[j][:cmd] != :gnt_s &&
                           s.chan2[j][:cmd] != :gnt_e && s.chan3[j][:cmd] != :inv_ack)
              })
    end
  end

  invariant(:writeback_carries_latest) do |s|
    forall(:node) do |i|
      implies(s.chan3[i][:cmd] == :inv_ack && s.cur_cmd != :empty && s.ex_gntd,
              s.chan3[i][:data] == some(s.aux_data) && forall(:node) { |j|
                i == j || (s.cache[j][:state] != :e && s.chan2[j][:cmd] != :gnt_e &&
                           s.chan3[j][:cmd] != :inv_ack)
              })
    end
  end
end
