# frozen_string_literal: true

# テストで使う仕様。DSL で書く。
module TestModels
  module_function

  # 仕様書 §4.1 のチケット例。guard と初期値、購入の更新式を差し替えられる。
  # 差し替えは、操作の宣言を Ruby の if で選ぶ。式ブロックの中には、Ruby の分岐を書けない。
  def tickets(guarded: true, initial: 0, constant_update: nil)
    Fmspec.define(:tickets) do
      state :sold, int(0..4), initial: initial
      constant :capacity, 3

      if constant_update
        action :purchase, quantity: 1..2 do |_s, _quantity|
          update_ast(:sold) { constant_update }
        end
      elsif guarded
        action :purchase, quantity: 1..2 do |s, quantity|
          guard_ast { s.sold + quantity <= s.capacity }
          update_ast(:sold) { s.sold + quantity }
        end
      else
        action :purchase, quantity: 1..2 do |s, quantity|
          update_ast(:sold) { s.sold + quantity }
        end
      end

      action :cancel do |s|
        guard_ast { s.sold > 0 }
        update_ast(:sold) { s.sold - 1 }
      end

      invariant_ast(:capacity_respected) { |s| s.sold <= s.capacity }
    end
  end

  # tickets と同じ仕様。不変条件を Prism AST から作る版として、名前を残している。
  def tickets_ast(guarded: true, initial: 0) = tickets(guarded: guarded, initial: initial)

  # 1状態で、同じ公開入力が内部選択に応じて success または forbidden を返す自己ループ。
  def responder
    Fmspec.define(:responder) do
      result = enum(:result, :success, :forbidden)
      state :x, int(0..0), initial: 0

      action :request, id: 7..7 do |_s, _id|
        allowed = choose(:allowed, bool)
        returns_ast(result) { ite(allowed, :success, :forbidden) }
        ensures_ast(:succeeds) { |_after, out| out == :success }
      end
    end
  end

  # 0 から `max` まで1ずつ数えるカウンタを `width` 個（1..3）持つ。到達可能な状態は (max + 1) ** width 個。
  # 式ブロックの宣言の名前はシンボルリテラルで書くので、カウンタごとに書き下し、Ruby の if で数を選ぶ。
  def counters(width, max)
    raise ArgumentError, "width は 1..3 です: #{width}" unless (1..3).cover?(width)

    Fmspec.define(:counters) do
      state :c0, int(0..max), initial: 0
      action :inc0 do |s|
        guard_ast { s.c0 < max }
        update_ast(:c0) { s.c0 + 1 }
      end
      if width >= 2
        state :c1, int(0..max), initial: 0
        action :inc1 do |s|
          guard_ast { s.c1 < max }
          update_ast(:c1) { s.c1 + 1 }
        end
      end
      if width >= 3
        state :c2, int(0..max), initial: 0
        action :inc2 do |s|
          guard_ast { s.c2 < max }
          update_ast(:c2) { s.c2 + 1 }
        end
      end
    end
  end

  # i64 の最大値を持つ状態変数 big と、big + 1 の桁あふれを評価するかどうかが演算の評価の境界で決まる不変条件を持つ。
  # 不変条件の名前は、境界を決める演算と、その結果（verified、violated、error）を表す。
  def big
    Fmspec.define(:big) do
      state :big, int(0..Fmspec::I64_MAX), initial: Fmspec::I64_MAX
      invariant_ast(:ite_false_verified) { |s| ite(false, s.big + 1 > 0, true) }
      invariant_ast(:ite_true_error) { |s| ite(true, s.big + 1 > 0, true) }
      invariant_ast(:and_false_violated) { |s| false && s.big + 1 > 0 }
      invariant_ast(:or_true_verified) { |s| true || s.big + 1 > 0 }
      invariant_ast(:implies_false_verified) { |s| implies(false, s.big + 1 > 0) }
      invariant_ast(:and_true_error) { |s| true && s.big + 1 > 0 }
      invariant_ast(:or_false_error) { |s| false || s.big + 1 > 0 }
      invariant_ast(:implies_true_error) { |s| implies(true, s.big + 1 > 0) }
    end
  end
end
