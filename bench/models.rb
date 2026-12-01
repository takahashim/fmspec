# frozen_string_literal: true

# 性能測定用のモデル（仕様書 §13）。`ruby -Ilib bench/models.rb DIR` で、各モデルのIRを DIR に書く。
require "fmspec"
require "fileutils"
require "json"

module Bench
  MODELS = {}

  # 小規模カウンタ。3つの整数を独立に増減する。状態は 80^3 = 512000。
  MODELS[:counters] = Fmspec.define(:counters) do
    %i[a b c].each { |v| state v, int(0..79), initial: 0 }
    action(:inc_a) do |s|
      guard_ast { s.a < 79 }
      update_ast(:a) { s.a + 1 }
    end
    action(:dec_a) do |s|
      guard_ast { s.a > 0 }
      update_ast(:a) { s.a - 1 }
    end
    action(:inc_b) do |s|
      guard_ast { s.b < 79 }
      update_ast(:b) { s.b + 1 }
    end
    action(:dec_b) do |s|
      guard_ast { s.b > 0 }
      update_ast(:b) { s.b - 1 }
    end
    action(:inc_c) do |s|
      guard_ast { s.c < 79 }
      update_ast(:c) { s.c + 1 }
    end
    action(:dec_c) do |s|
      guard_ast { s.c > 0 }
      update_ast(:c) { s.c - 1 }
    end
    invariant_ast(:bounded) { |s| s.a + s.b + s.c <= 237 }
  end

  # 引数のある操作。5つの整数に、0..9 の値を直接書く。状態は 10^5 = 100000、各状態から50の遷移。
  MODELS[:registers] = Fmspec.define(:registers) do
    %i[r0 r1 r2 r3 r4].each { |v| state v, int(0..9), initial: 0 }
    action(:set_r0, x: 0..9) { |_s, x| update_ast(:r0) { x } }
    action(:set_r1, x: 0..9) { |_s, x| update_ast(:r1) { x } }
    action(:set_r2, x: 0..9) { |_s, x| update_ast(:r2) { x } }
    action(:set_r3, x: 0..9) { |_s, x| update_ast(:r3) { x } }
    action(:set_r4, x: 0..9) { |_s, x| update_ast(:r4) { x } }
    invariant_ast(:sum) { |s| s.r0 + s.r1 + s.r2 + s.r3 + s.r4 <= 45 }
  end

  # 複数レコード。注文ごとの状態を Map に持つ。
  MODELS[:orders] = Fmspec.define(:orders) do
    order = enum(:order, :o1, :o2, :o3, :o4, :o5, :o6, :o7)
    status = enum(:status, :new, :paid, :shipped, :cancelled)
    state :orders, map_of(order, status), initial: {}
    state :paid, int(0..7), initial: 0

    action :place, o: order do |s, o|
      guard_ast { !s.orders.key?(o) }
      update_ast(:orders) { s.orders.put(o, :new) }
    end
    action :pay, o: order do |s, o|
      guard_ast { s.orders.key?(o) && s.orders[o] == :new }
      update_ast(:orders) { s.orders.put(o, :paid) }
      update_ast(:paid) { s.paid + 1 }
    end
    action :ship, o: order do |s, o|
      guard_ast { s.orders.key?(o) && s.orders[o] == :paid }
      update_ast(:orders) { s.orders.put(o, :shipped) }
    end
    action :cancel, o: order do |s, o|
      guard_ast { s.orders.key?(o) && s.orders[o] == :new }
      update_ast(:orders) { s.orders.put(o, :cancelled) }
    end
    invariant_ast(:paid_count) { |s| s.paid <= s.orders.size }
    invariant_ast(:shipped_were_paid) { |s| forall(s.orders) { |o| s.orders[o] != :shipped || s.paid > 0 } }
  end

  # 集合。部分集合を作り、要素を出し入れする。
  MODELS[:sets] = Fmspec.define(:sets) do
    item = enum(:item, :i0, :i1, :i2, :i3, :i4, :i5, :i6, :i7, :i8, :i9)
    state :left, set_of(item), initial: Set[]
    state :right, set_of(item), initial: Set[]
    action :add_left, x: item do |s, x|
      guard_ast { !s.right.include?(x) }
      update_ast(:left) { s.left.add(x) }
    end
    action :move, x: item do |s, x|
      guard_ast { s.left.include?(x) }
      update_ast(:left) { s.left.delete(x) }
      update_ast(:right) { s.right.add(x) }
    end
    action :drop, x: item do |s, x|
      guard_ast { s.right.include?(x) }
      update_ast(:right) { s.right.delete(x) }
    end
    invariant_ast(:disjoint) { |s| s.left.intersection(s.right).empty? }
  end

  # 並行するプロセス。4つのプロセスがロックなしで読み書きする。
  MODELS[:processes] = Fmspec.define(:processes) do
    state :count, int(0..9), initial: 0
    process :incr, count: 4 do
      local :seen, int(0..9), initial: 0
      step(:load) { |s| update_ast(:seen) { s.count } }
      step(:store) { |s| update_ast(:count) { ite(s.seen < 9, s.seen + 1, s.seen) } }
    end
    invariant_ast(:bounded) { |s| s.count <= 9 }
  end
end

if $PROGRAM_NAME == __FILE__
  dir = ARGV.fetch(0, "tmp/bench")
  FileUtils.mkdir_p(dir)
  Bench::MODELS.each do |name, model|
    File.write(File.join(dir, "#{name}.json"), model.to_json)
    puts File.join(dir, "#{name}.json")
  end
end
