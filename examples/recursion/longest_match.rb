# frozen_string_literal: true

# 字句解析の1歩の意味（最長一致、長さが同じなら先に並ぶ規則、どの規則も一致しなければ INVALID の1バイト）。
#
# パターンの言語 L(p) を、再帰的な定義 matches で書く。パターンは、ε、バイトの範囲、連接、選択、繰り返しの
# 5つの構成の木で、節点の表を定数にする。子の節点の番号は親より小さいので、減少量
# `r * 6 + (j - i)`（区間の長さは5以下）は、子への呼び出しでも、繰り返しの自分への呼び出しでも減る。
require "fmspec"

Fmspec.define(:longest_match) do
  kind = enum(:kind, :eps, :set, :cat, :alt, :star)
  pattern = record(kind: kind, lo: int(0..255), hi: int(0..255), a: int(0..15), b: int(0..15))
  rule = record(root: int(0..15), skip: bool)
  bytes = list_of(int(0..255), max: 5)
  # 規則の番号（4 は INVALID）、開始の位置、長さ。
  token = tuple(int(0..4), int(0..5), int(0..5))

  constant :re, list_of(pattern, max: 16), [
    { kind: :set, lo: 97, hi: 122, a: 0, b: 0 }, #  0 [a-z]
    { kind: :set, lo: 48, hi: 57, a: 0, b: 0 },  #  1 [0-9]
    { kind: :alt, lo: 0, hi: 0, a: 0, b: 1 },    #  2 [a-z0-9]
    { kind: :star, lo: 0, hi: 0, a: 2, b: 0 },   #  3 [a-z0-9]*
    { kind: :cat, lo: 0, hi: 0, a: 0, b: 3 },    #  4 ident
    { kind: :star, lo: 0, hi: 0, a: 1, b: 0 },   #  5 [0-9]*
    { kind: :cat, lo: 0, hi: 0, a: 1, b: 5 },    #  6 number
    { kind: :set, lo: 32, hi: 32, a: 0, b: 0 },  #  7 ' '
    { kind: :star, lo: 0, hi: 0, a: 7, b: 0 },   #  8 ' '*
    { kind: :cat, lo: 0, hi: 0, a: 7, b: 8 },    #  9 ws
    { kind: :set, lo: 43, hi: 43, a: 0, b: 0 },  # 10 '+'
    { kind: :cat, lo: 0, hi: 0, a: 10, b: 10 },  # 11 '++'
    { kind: :alt, lo: 0, hi: 0, a: 10, b: 11 }   # 12 op
  ]
  # 規則の列：ident、number、ws（skip）、op。
  constant :rules, list_of(rule, max: 4), [
    { root: 4, skip: false }, { root: 6, skip: false }, { root: 9, skip: true }, { root: 12, skip: false }
  ]

  # input[i, j) が、表の r 番目の節点の言語に属する。
  function(:matches, inp: bytes, r: int(0..15), i: int(0..5), j: int(0..5), returns: bool) do |inp, r, i, j|
    decreases(r * 6 + (j - i)) do
      ite(const(:re)[r][:kind] == :eps, i == j,
          ite(const(:re)[r][:kind] == :set,
              j == i + 1 && const(:re)[r][:lo] <= inp[i] && inp[i] <= const(:re)[r][:hi],
              ite(const(:re)[r][:kind] == :cat,
                  exists(int(0..5)) { |k| i <= k && k <= j && matches(inp, const(:re)[r][:a], i, k) && matches(inp, const(:re)[r][:b], k, j) },
                  ite(const(:re)[r][:kind] == :alt,
                      matches(inp, const(:re)[r][:a], i, j) || matches(inp, const(:re)[r][:b], i, j),
                      i == j || exists(int(0..5)) { |k| i < k && k <= j && matches(inp, const(:re)[r][:a], i, k) && matches(inp, r, k, j) }))))
    end
  end

  # 規則 i が、位置 pos から長さ l（1以上）のバイトの列に一致する。
  define(:candidate) do |inp, pos, i, l|
    i < const(:rules).size && l >= 1 && pos + l <= inp.size && matches(inp, const(:rules)[i][:root], pos, pos + l)
  end

  # 候補 (i, l) が選ばれる。l が最大で、長さが同じなら i が最小。
  define(:chosen) do |inp, pos, i, l|
    candidate(inp, pos, i, l) &&
      forall(int(0..3)) { |j| forall(int(1..5)) { |m| implies(m > l || (m == l && j < i), !candidate(inp, pos, j, m)) } }
  end

  state :inp, bytes, initial_in: ["", "a1 +", "++ab", "12a", "a+-1", "+++", "  a", "-"].map(&:bytes)
  state :pos, int(0..5), initial: 0
  state :out, list_of(token, max: 5), initial: []

  # 選ばれた候補の長さだけ進め、skip でなければトークンを出す。
  action :step, i: int(0..3), l: int(1..5) do |s, i, l|
    guard { s.pos < s.inp.size && chosen(s.inp, s.pos, i, l) }
    update(:pos) { s.pos + l }
    update(:out) { ite(const(:rules)[i][:skip], s.out, s.out.push([i, s.pos, l])) }
  end

  # どの規則も一致しなければ、INVALID のトークンを1バイトで出す。
  action :invalid do |s|
    guard { s.pos < s.inp.size && forall(int(0..3)) { |j| forall(int(1..5)) { |m| !candidate(s.inp, s.pos, j, m) } } }
    update(:pos) { s.pos + 1 }
    update(:out) { s.out.push([4, s.pos, 1]) }
  end

  terminal { |s| s.pos == s.inp.size }

  # 決定性：選ばれる候補は高々1つである。
  invariant(:deterministic) do |s|
    forall(int(0..3)) do |i1|
      forall(int(1..5)) do |l1|
        forall(int(0..3)) do |i2|
          forall(int(1..5)) { |l2| implies(chosen(s.inp, s.pos, i1, l1) && chosen(s.inp, s.pos, i2, l2), i1 == i2 && l1 == l2) }
        end
      end
    end
  end

  # トークンは位置の順に並び、重ならない。
  invariant(:ordered) do |s|
    forall(int(0..5)) { |k| implies(k + 1 < s.out.size, s.out[k][1] + s.out[k][2] <= s.out[k + 1][1]) }
  end
end
