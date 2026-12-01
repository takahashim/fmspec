# frozen_string_literal: true

# examples/tlaplus/models/sliding_puzzles.rb の操作を、手でAST版に書いたもの（test/action_ast_examples_test.rb が
# 元の例とIRを比べる）。元の例は駒の形の表を Ruby で回して式を組み立てるので、書き直し器では書き直せない。
# ここでは形ごとに定義を書き下し、元の例と同じ形のIRになるように書く。n 項の all と any は3個以上の引数に使い、
# 2個は && と ||、1個は式そのもので書く（比べるときは、トレーシング版の1要素の all と any をその要素にそろえる）。

# vendor/tlaplus-examples/SlidingPuzzles.tla（Klotski、箱入り娘の一種）を DSL で書いたもの。盤面は 4 x 5 である。
# TLA+ の board は駒（マスの集合）の集合で、同じ形の駒は区別しない。DSL の集合の要素に集合は使えないので、
# 駒の形ごとに、駒の基準のマス（左上）の集合で表す。形が同じ駒は区別しないので、この対応は一対一である。
#
#   縦長（1 x 2）の駒が4つ、正方形（2 x 2）が1つ、横長（2 x 1）が1つ、1マスの駒が4つ
#
# TLA+ の Next は、空いたマスを1つ選び、その隣の駒を空いたマスの方向へ1マス動かす。
# これは、どれかの駒を、行き先のマスがすべて盤面の中で、ほかの駒と重ならないときに1マス動かすことと同じである。
# 不変条件 klotski_goal（正方形が下の中央にない）が破れることが、パズルの解にあたる。
Fmspec.define(:sliding_puzzles) do
  w = 4
  h = 5
  pos = tuple(int(0..(w - 1)), int(0..(h - 1)))
  state :tall, set_of(pos), initial: Set[[0, 0], [3, 0], [0, 2], [3, 2]]
  state :square, pos, initial: [1, 0]
  state :wide, pos, initial: [1, 2]
  state :unit, set_of(pos), initial: Set[[1, 3], [2, 3], [0, 4], [3, 4]]

  # 基準のマスが b の、形ごとの駒が、マス (x, y) を覆う。
  define_ast(:covers_tall) { |b, x, y| (b[0] + 0 == x && b[1] + 0 == y) || (b[0] + 0 == x && b[1] + 1 == y) }
  define_ast(:covers_unit) { |b, x, y| b[0] + 0 == x && b[1] + 0 == y }
  define_ast(:covers_square) do |b, x, y|
    any(b[0] + 0 == x && b[1] + 0 == y, b[0] + 1 == x && b[1] + 0 == y,
        b[0] + 0 == x && b[1] + 1 == y, b[0] + 1 == x && b[1] + 1 == y)
  end
  define_ast(:covers_wide) { |b, x, y| (b[0] + 0 == x && b[1] + 0 == y) || (b[0] + 1 == x && b[1] + 0 == y) }
  # マス (x, y) が w x h の盤面の中にあり、動かす駒（形ごと。tall と unit は基準のマス a）以外の駒が覆わない。
  define_ast(:open_tall) do |tall, unit, square, wide, a, x, y, w, h|
    x >= 0 && x < w && y >= 0 && y < h &&
      !any(exists(tall) { |b| b != a && covers_tall(b, x, y) }, exists(unit) { |b| covers_unit(b, x, y) },
           covers_square(square, x, y), covers_wide(wide, x, y))
  end
  define_ast(:open_unit) do |tall, unit, square, wide, a, x, y, w, h|
    x >= 0 && x < w && y >= 0 && y < h &&
      !any(exists(tall) { |b| covers_tall(b, x, y) }, exists(unit) { |b| b != a && covers_unit(b, x, y) },
           covers_square(square, x, y), covers_wide(wide, x, y))
  end
  define_ast(:open_square) do |tall, unit, wide, x, y, w, h|
    x >= 0 && x < w && y >= 0 && y < h &&
      !any(exists(tall) { |b| covers_tall(b, x, y) }, exists(unit) { |b| covers_unit(b, x, y) }, covers_wide(wide, x, y))
  end
  define_ast(:open_wide) do |tall, unit, square, x, y, w, h|
    x >= 0 && x < w && y >= 0 && y < h &&
      !any(exists(tall) { |b| covers_tall(b, x, y) }, exists(unit) { |b| covers_unit(b, x, y) }, covers_square(square, x, y))
  end
  directions = [[1, 0], [0, 1], [-1, 0], [0, -1]]

  directions.each do |dx, dy|
    tag = { [1, 0] => :right, [0, 1] => :down, [-1, 0] => :left, [0, -1] => :up }.fetch([dx, dy])

    action :"move_tall_#{tag}", a: domain_ast { |s| s.tall } do |s, a|
      guard_ast do
        open_tall(s.tall, s.unit, s.square, s.wide, a, a[0] + 0 + dx, a[1] + 0 + dy, w, h) &&
          open_tall(s.tall, s.unit, s.square, s.wide, a, a[0] + 0 + dx, a[1] + 1 + dy, w, h)
      end
      update_ast(:tall) { s.tall.delete(a).add([a[0] + dx, a[1] + dy]) }
    end

    action :"move_unit_#{tag}", a: domain_ast { |s| s.unit } do |s, a|
      guard_ast { open_unit(s.tall, s.unit, s.square, s.wide, a, a[0] + 0 + dx, a[1] + 0 + dy, w, h) }
      update_ast(:unit) { s.unit.delete(a).add([a[0] + dx, a[1] + dy]) }
    end

    action :"move_square_#{tag}" do |s|
      guard_ast do
        all(open_square(s.tall, s.unit, s.wide, s.square[0] + 0 + dx, s.square[1] + 0 + dy, w, h),
            open_square(s.tall, s.unit, s.wide, s.square[0] + 1 + dx, s.square[1] + 0 + dy, w, h),
            open_square(s.tall, s.unit, s.wide, s.square[0] + 0 + dx, s.square[1] + 1 + dy, w, h),
            open_square(s.tall, s.unit, s.wide, s.square[0] + 1 + dx, s.square[1] + 1 + dy, w, h))
      end
      update_ast(:square) { [s.square[0] + dx, s.square[1] + dy] }
    end

    action :"move_wide_#{tag}" do |s|
      guard_ast do
        open_wide(s.tall, s.unit, s.square, s.wide[0] + 0 + dx, s.wide[1] + 0 + dy, w, h) &&
          open_wide(s.tall, s.unit, s.square, s.wide[0] + 1 + dx, s.wide[1] + 0 + dy, w, h)
      end
      update_ast(:wide) { [s.wide[0] + dx, s.wide[1] + dy] }
    end
  end

  invariant(:klotski_goal) { |s| s.square.ne([1, 3]) }
end
