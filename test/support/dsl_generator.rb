# frozen_string_literal: true

# DSL の仕様の Ruby のソースをランダムに生成する。test/dsl_concrete_test.rb が使う。
#
# 式は AST版の書き方（guard_ast、update_ast、invariant_ast など）で書く。式ブロックは Prism がソースを読むので、
# 比較テストは生成したソースをファイルに書いてから読み込む。
#
# 型に従って式を組み立てる。型の決まらないリテラル（ラベル、配列で書いた Tuple、Hash で書いた Record、Set[...]、nil）は、
# AST版で型が文脈から決まる位置（更新式、== と != の片側、複合型のメソッドの引数、もう一方が式の ite の枝）にだけ書く。
# AST版の受け付ける書き方だけを生成するので、DSL が拒否する仕様はないはずである。
#
# トレーシング版の生成器が書いていた次の書き方は、AST版に対応するものがないので生成しない。
#
# - 式の中の let（操作の let_ast と、モデルの define_ast で代える）
# - Set の演算子（|、&、-、+、<=）。メソッド（union、intersection、difference、subset?）で書く
# - 型.value(値)、型[:ラベル]、none(型)。List と Map の値のリテラル
# - 入れ子の option の型の量化（option(option(bool)) など）
# - 2個以下の all と any（&& と || で書く）
class DslGenerator
  COLORS = %i[red green blue].freeze

  def initialize(seed)
    @rng = Random.new(seed)
    @locals = 0
    # define_ast の定義。[名前, 引数の型の列, 本体の型, 本体を展開すると量化を含むか] の列。
    @definitions = []
    # 定義の呼び出しを含む let_ast の名前。
    @calling_lets = []
    # 定義を呼べるか。
    @call = true
    # 量化を書けるか（let_ast の式には書けない）。
    @quantify = true
  end

  def pick(items) = items.empty? ? nil : items[@rng.rand(items.length)]
  def chance(probability) = @rng.rand < probability

  # ---- 型 ----
  # 型は [:int, min, max]、[:bool]、[:enum]、[:set, 要素]、[:map, キー, 値]、[:list, 要素, max]、
  # [:option, 中身]、[:tuple, a, b]、[:record, a, b] で表す。

  def int_type = [:int, pick([0, 0, -1]), pick([1, 2, 3])]
  def key_type = pick([[:enum], [:bool], [:int, 0, 2]])

  def state_type
    case @rng.rand(10)
    when 0, 1 then int_type
    when 2 then [:bool]
    when 3 then [:enum]
    when 4 then [:set, key_type]
    when 5 then [:map, pick([[:enum], [:bool]]), pick([[:int, 0, 2], [:bool]])]
    when 6 then [:list, pick([[:int, 0, 2], [:enum]]), 1 + @rng.rand(2)]
    when 7 then [:option, pick([[:enum], [:int, 0, 1]])]
    when 8 then [:tuple, [:int, 0, 2], [:bool]]
    else [:record, [:int, 0, 2], [:enum]]
    end
  end

  def type_src(t)
    case t[0]
    when :int then "int(#{t[1]}..#{t[2]})"
    when :bool then "bool"
    when :enum then "_color"
    when :set then "set_of(#{type_src(t[1])})"
    when :map then "map_of(#{type_src(t[1])}, #{type_src(t[2])})"
    when :list then "list_of(#{type_src(t[1])}, max: #{t[2]})"
    when :option then "option(#{type_src(t[1])})"
    when :tuple then "tuple(#{type_src(t[1])}, #{type_src(t[2])})"
    when :record then "record(a: #{type_src(t[1])}, b: #{type_src(t[2])})"
    end
  end

  def values(t)
    case t[0]
    when :int then (t[1]..t[2]).to_a
    when :bool then [false, true]
    when :enum then COLORS
    end
  end

  # 型の決まる位置に書く、型の値のリテラル。範囲の外の整数も、ときどき混ぜる。List と Map は書けないので nil。
  def literal(t, scope)
    case t[0]
    when :int then (chance(0.1) ? t[2] + 1 : @rng.rand(t[1]..t[2])).to_s
    when :bool then chance(0.5).to_s
    when :enum then pick(COLORS).inspect
    when :set
      items = values(t[1]).select { chance(0.4) }.map(&:inspect)
      items << typed(t[1], scope, 0) if chance(0.3)
      items << (t[1][2] + 1).to_s if t[1][0] == :int && chance(0.3)
      "Set[#{items.join(', ')}]"
    when :option
      inner = t[1][0] == :int ? free(t[1], scope, 0) : expr(t[1], scope, 0)
      chance(0.4) || inner.nil? ? "nil" : "some(#{inner})"
    when :tuple then "[#{typed(t[1], scope, 0)}, #{typed(t[2], scope, 0)}]"
    when :record then "{ a: #{typed(t[1], scope, 0)}, b: #{typed(t[2], scope, 0)} }"
    end
  end

  # 初期値に使う、型に属する Ruby の値。
  def initial(t)
    case t[0]
    when :int then @rng.rand(t[1]..t[2]).to_s
    when :bool then chance(0.5).to_s
    when :enum then pick(COLORS).inspect
    when :set then "Set[#{values(t[1]).select { chance(0.4) }.map(&:inspect).join(', ')}]"
    when :list then "[#{Array.new(@rng.rand(0..t[2])) { initial(t[1]) }.join(', ')}]"
    when :map then "{ #{values(t[1]).select { chance(0.4) }.map { |k| "#{k.inspect} => #{initial(t[2])}" }.join(', ')} }"
    when :option then chance(0.4) ? "nil" : initial(t[1])
    when :tuple then "[#{initial(t[1])}, #{initial(t[2])}]"
    when :record then "{ a: #{initial(t[1])}, b: #{initial(t[2])} }"
    end
  end

  # 式の型として同じか。整数は範囲を区別しない（Set、Map、List の中を除く）。
  def same?(a, b)
    return a == b if %i[set map list].include?(a[0])
    return b[0] == :int if a[0] == :int
    return b[0] == a[0] && same?(a[1], b[1]) && (a[2].nil? || same?(a[2], b[2])) if %i[option tuple record].include?(a[0])

    a[0] == b[0]
  end

  # ---- 式 ----
  # scope は [ソース, 型] の参照の列。

  def refs(t, scope) = scope.select { |_, rt| same?(rt, t) }.map(&:first)

  # 型 t の、型の決まった式のソース（型の決まらないリテラルではない）。書けなければ nil。
  # 参照が1つでもあれば nil にはならない。
  def expr(t, scope, depth)
    found = refs(t, scope)
    return pick(found) if !found.empty? && (depth.zero? || chance(0.4))

    case t[0]
    when :int then int_expr(scope, depth)
    when :bool then bool_expr(scope, depth)
    when :enum, :option
      options = extract(t, scope, depth)
      options << "some(#{(inner = expr(t[1], scope, depth - 1))})" if t[0] == :option && depth.positive? && inner
      base = found.empty? ? pick(options) : pick(found + options)
      return base if base.nil? || depth.zero? || chance(0.5)

      chance(0.5) ? "ite(#{bool_expr(scope, depth - 1)}, #{typed(t, scope, depth - 1)}, #{base})" : "ite(#{bool_expr(scope, depth - 1)}, #{base}, #{typed(t, scope, depth - 1)})"
    else
      composite(t, scope, depth)
    end
  end

  # 型の決まらない位置の整数と真偽値の式。リテラルでもよい（整数と真偽値のリテラルは型が決まる）。
  def free(t, scope, depth)
    return literal(t, scope) if chance(0.25)

    expr(t, scope, depth)
  end

  # 型の決まる位置の式。型の決まらないリテラルでもよい。書けなければ nil（List と Map の参照がないとき）。
  def typed(t, scope, depth)
    lit = chance(0.3) ? literal(t, scope) : nil
    lit || expr(t, scope, depth) || literal(t, scope)
  end

  def int_expr(scope, depth)
    return int_leaf(scope) if depth.zero?

    sub = -> { free([:int, 0, 2], scope, depth - 1) }
    case @rng.rand(12)
    when 0, 1 then "(#{sub.()} #{pick(%w[+ - *])} #{sub.()})"
    when 2 then "(#{pick(%w[1 2 -1])} #{pick(%w[+ - *])} #{sub.()})"
    when 3 then "(#{sub.()} #{pick(%w[/ %])} #{sub.()})"
    when 4 then chance(0.5) ? "(0 - #{sub.()})" : "(-(#{sub.()}))"
    when 5 then "#{pick(%w[min max])}(#{sub.()}, #{sub.()})"
    when 6 then "ite(#{bool_expr(scope, depth - 1)}, #{sub.()}, #{sub.()})"
    when 7 then call_definition([:int], scope, depth) || "(#{sub.()} + 1)"
    else pick(extract([:int], scope, depth) + ["(#{sub.()} + 1)"])
    end
  end

  def int_leaf(scope)
    found = refs([:int, 0, 0], scope)
    found.empty? || chance(0.3) ? @rng.rand(-2..3).to_s : pick(found)
  end

  def local
    @locals += 1
    "q#{@locals}"
  end

  # 複合型の値から取り出す、型 t の式の候補。
  def extract(t, scope, depth)
    options = []
    d = [depth - 1, 0].max
    scope.each do |src, st|
      case st[0]
      when :set then options << "#{src}.size" if t[0] == :int
      when :map
        options << "#{src}.size" if t[0] == :int
        options << "#{src}[#{typed(st[1], scope, d)}]" if same?(st[2], t)
      when :list
        options << "#{src}.size" if t[0] == :int
        if same?(st[1], t)
          options << "#{src}[#{free([:int, 0, 0], scope, d)}]"
          options << "#{src}.#{pick(%w[first last])}"
        end
      when :tuple
        options << "#{src}[0]" if same?(st[1], t)
        options << "#{src}[1]" if same?(st[2], t)
      when :record
        options << "#{src}[:a]" if same?(st[1], t)
        options << "#{src}[:b]" if same?(st[2], t)
      when :option then options << "#{src}.unwrap" if same?(st[1], t)
      end
    end
    options
  end

  # 量化の範囲に書く型と、束縛変数の型。
  def quantified_type
    base = lambda do
      case @rng.rand(3)
      when 0 then [":color", [:enum]]
      when 1 then ["bool", [:bool]]
      else
        low = pick([-1, 0])
        high = low + @rng.rand(3)
        ["int(#{low}..#{high})", [:int, low, high]]
      end
    end
    return base.() unless chance(0.25)

    src, t = base.()
    ["option(#{src})", [:option, t]]
  end

  # define_ast の定義の呼び出し。本体の型が t の定義がなければ nil。
  #
  # 量化を含む定義の引数には、定義の呼び出し（それを含む let_ast の参照も）を書かない。展開すると量化の中に
  # 同じ名前の束縛変数の量化が入れ子になり、変換器が BuildError にするからである
  # （例: define_ast(:f) { |a| exists(:color) { |c| a } } と f(f(true))）。
  def call_definition(t, scope, depth)
    found = @definitions.select { |_, _, result| result == t }
    return if found.empty? || !@call

    name, params, _, quantified = pick(found)
    saved = @call
    @call = !quantified
    scope = scope.reject { |src, _| @calling_lets.include?(src) } if quantified
    "#{name}(#{params.map { |pt| free(pt, scope, depth - 1) }.join(', ')})"
  ensure
    @call = saved unless saved.nil?
  end

  def bool_expr(scope, depth)
    return pick(refs([:bool], scope) + [chance(0.5).to_s, "(#{int_leaf(scope)} < #{int_leaf(scope)})"]) if depth.zero?

    d = depth - 1
    case @rng.rand(15)
    when 0, 1 then "(#{free([:int, 0, 0], scope, d)} #{pick(%w[< <= > >=])} #{free([:int, 0, 0], scope, d)})"
    when 2, 3
      t = pick(scope.map(&:last) + [[:int, 0, 0]])
      left = expr(t, scope, d)
      return "(#{free([:int, 0, 0], scope, d)} == #{free([:int, 0, 0], scope, d)})" unless left

      right = typed(t, scope, d)
      left, right = right, left if chance(0.2)
      "(#{left} #{pick(%w[== !=])} #{right})"
    when 4 then "(#{free([:bool], scope, d)} #{pick(%w[&& ||])} #{free([:bool], scope, d)})"
    when 5 then "!(#{free([:bool], scope, d)})"
    when 6 then "#{pick(%w[all any])}(#{Array.new(@rng.rand(3..4)) { free([:bool], scope, d) }.join(', ')})"
    when 7 then "implies(#{free([:bool], scope, d)}, #{free([:bool], scope, d)})"
    when 8 then "ite(#{bool_expr(scope, d)}, #{free([:bool], scope, d)}, #{free([:bool], scope, d)})"
    when 9
      return "(#{int_leaf(scope)} >= 0)" unless @quantify

      v = local
      domain, t = quantified_type
      "#{pick(%w[forall exists])}(#{domain}) { |#{v}| #{bool_expr(scope + [[v, t]], d)} }"
    when 10 then call_definition([:bool], scope, depth) || "(#{int_leaf(scope)} != 1)"
    else pick(collection_bool(scope, d) + ["(#{int_leaf(scope)} >= 0)"])
    end
  end

  def collection_bool(scope, d)
    options = []
    scope.each do |src, t|
      case t[0]
      when :set
        options << "#{receiver(src, t, scope, d)}.include?(#{typed(t[1], scope, d)})"
        options << "#{receiver(src, t, scope, d)}.empty?"
        options << "#{receiver(src, t, scope, d)}.subset?(#{typed(t, scope, d)})"
        options << quantify(src, t, t[1], scope, d) if @quantify
      when :map
        options << "#{receiver(src, t, scope, d)}.key?(#{typed(t[1], scope, d)})"
        options << "#{receiver(src, t, scope, d)}.empty?"
        options << quantify(src, t, t[1], scope, d) if @quantify
      when :list
        options << "#{receiver(src, t, scope, d)}.include?(#{typed(t[1], scope, d)})"
        options << "#{receiver(src, t, scope, d)}.empty?"
        options << quantify(src, t, t[1], scope, d) if @quantify
      when :option then options << "#{receiver(src, t, scope, d)}.#{pick(%w[some? none?])}"
      when :tuple then options << "#{src}[1]"
      end
    end
    options
  end

  # 複合型の式をたどる量化。整数の要素なら、ときどき、要素によって評価が失敗する本体にする（0 による除算）。
  def quantify(src, t, elem, scope, d)
    v = local
    body = if elem[0] == :int && chance(0.4)
             "((#{free([:int, 0, 0], scope, 0)} #{pick(%w[/ %])} #{v}) #{pick(%w[< <= > >=])} #{free([:int, 0, 0], scope, 0)})"
           else
             bool_expr(scope + [[v, elem]], d)
           end
    "#{pick(%w[forall exists])}(#{receiver(src, t, scope, d)}) { |#{v}| #{body} }"
  end

  # メソッドの受け手にする複合型の式。たいていは参照そのもので、ときどき組み立てた式にする。
  def receiver(src, t, scope, d)
    return src if d.zero? || chance(0.7)

    built = expr(t, scope, d)
    built.start_with?("ite(") || built.match?(/\A[\w.]+\z/) ? built : "(#{built})"
  end

  # 複合型の式。参照がなければ nil。
  def composite(t, scope, depth)
    found = refs(t, scope)
    return if found.empty?
    return pick(found) if depth.zero? || chance(0.3)

    base = pick(found)
    d = depth - 1
    case t[0]
    when :set
      keys = scope.select { |_, st| st[0] == :map && st[1] == t[1] }.map { |src, _| "#{src}.keys" }
      case @rng.rand(5)
      when 0 then "#{base}.add(#{typed(t[1], scope, d)})"
      when 1 then "#{base}.delete(#{typed(t[1], scope, d)})"
      when 2 then "#{base}.#{pick(%w[union intersection difference])}(#{typed(t, scope, d)})"
      when 3 then keys.empty? ? "#{base}.union(#{typed(t, scope, d)})" : pick(keys)
      else "ite(#{bool_expr(scope, d)}, #{base}, #{typed(t, scope, d)})"
      end
    when :map
      case @rng.rand(3)
      when 0 then "#{base}.put(#{typed(t[1], scope, d)}, #{typed(t[2], scope, d)})"
      when 1 then "#{base}.delete(#{typed(t[1], scope, d)})"
      else "ite(#{bool_expr(scope, d)}, #{base}, #{typed(t, scope, d)})"
      end
    when :list
      case @rng.rand(3)
      when 0 then "#{base}.push(#{typed(t[1], scope, d)})"
      when 1 then "#{base}.#{pick(%w[pop shift])}"
      else "ite(#{bool_expr(scope, d)}, #{typed(t, scope, d)}, #{base})"
      end
    else
      "ite(#{bool_expr(scope, d)}, #{base}, #{typed(t, scope, d)})"
    end
  end

  # ---- 仕様 ----

  def model
    @states = Array.new(1 + @rng.rand(3)) { |i| ["s#{i}", state_type] }
    lines = ["_color = enum(:color, :red, :green, :blue)"]
    @states.each do |name, t|
      lines << "state :#{name}, #{type_src(t)}, initial: #{initial(t)}"
    end
    state_scope = @states.map { |n, t| ["s.#{n}", t] }
    # 構築時の値（外側のローカル変数）と、定数。
    if chance(0.3)
      lines << "k0 = #{@rng.rand(-1..2)}"
      state_scope << ["k0", [:int, 0, 0]]
    end
    if chance(0.3)
      lines << "constant :k1, #{@rng.rand(-1..2)}"
      state_scope << ["s.k1", [:int, 0, 0]]
    end
    @rng.rand(0..2).times { |i| lines << definition("f#{i}") }
    Array.new(1 + @rng.rand(3)) { |i| lines.concat(action("a#{i}", state_scope)) }
    Array.new(@rng.rand(3)) do |i|
      lines << "invariant_ast(:inv#{i}) { |s| #{bool_expr(state_scope, 2)} }"
    end
    lines << "terminal_ast { |s| #{bool_expr(state_scope, 2)} }" if chance(0.3)
    lines
  end

  # define_ast の定義。本体は閉じているので、参照できるのは定義の引数だけである。
  def definition(name)
    params = Array.new(1 + @rng.rand(2)) { [local, pick([[:int, 0, 0], [:bool]])] }
    result = pick([[:int], [:bool]])
    body = result == [:int] ? int_expr(params, 2) : bool_expr(params, 2)
    quantified = body.include?("{ |") || @definitions.any? { |n, _, _, q| q && body.include?("#{n}(") }
    @definitions << [name, params.map(&:last), result, quantified]
    "define_ast(:#{name}) { |#{params.map(&:first).join(', ')}| #{body} }"
  end

  def param_type = pick([[:int, 0, 2], [:bool], [:enum], [:int, -1, 1]])

  def action(name, state_scope)
    @calling_lets = []
    params = Array.new(@rng.rand(3)) { |i| ["p#{i}", param_type] }
    collections = state_scope.select { |src, t| src.start_with?("s.") && %i[set list].include?(t[0]) }
    domains = params.each_with_index.map do |(_, t), i|
      if i.zero? && !collections.empty? && chance(0.3)
        src, ct = pick(collections)
        params[i][1] = ct[1]
        "domain_ast { |s| #{src} }"
      else
        t[0] == :int && chance(0.5) ? "#{t[1]}..#{t[2]}" : type_src(t)
      end
    end
    head = params.empty? ? "" : ", #{params.zip(domains).map { |(n, _), d| "#{n}: #{d}" }.join(', ')}"
    args = (["s"] + params.map(&:first)).join(", ")
    scope = state_scope + params
    body = []
    if chance(0.3)
      if !collections.empty? && chance(0.3)
        src, ct = pick(collections)
        body << "c0 = choose(:c0, domain_ast { #{src} })"
        scope += [["c0", ct[1]]]
      else
        t = param_type
        body << "c0 = choose(:c0, #{type_src(t)})"
        scope += [["c0", t]]
      end
    end
    @rng.rand(0..2).times do |i|
      next unless chance(0.4)

      @quantify = false
      t = pick([[:int, 0, 0], [:bool]])
      value = t[0] == :int ? int_expr(scope, 2) : bool_expr(scope, 2)
      @calling_lets << "l#{i}" if value.match?(/\bf\d+\(/) || @calling_lets.any? { |l| value.match?(/\b#{l}\b/) }
      body << "l#{i} = let_ast { #{value} }"
      scope += [["l#{i}", t]]
    ensure
      @quantify = true
    end
    @rng.rand(0..2).times { body << "guard_ast { #{bool_expr(scope, 2)} }" }
    targets = @states.select { chance(0.6) }
    out = chance(0.3) ? pick([[:int, 0, 2], [:bool], [:enum]]) : nil
    if chance(0.25) && !targets.empty?
      body << "accept_if_ast { #{bool_expr(scope, 2)} }"
      # 受理と拒否の枝の出力は、同じ型の書き方にする。
      declared = out && output_type(out, branched: true)
      %w[on_accept on_reject].each do |branch|
        chosen = targets.select { chance(0.7) }
        inner = chosen.map { |n, t| "update_ast(:#{n}) { #{typed(t, scope, 2)} }" }
        inner << "unchanged" if inner.empty?
        inner << returns(out, declared, scope) if out
        body << "#{branch} do"
        body.concat(inner.map { |l| "  #{l}" })
        body << "end"
      end
    else
      targets.each { |n, t| body << "update_ast(:#{n}) { #{typed(t, scope, 2)} }" }
      body << returns(out, output_type(out), scope) if out
    end
    if chance(0.3)
      after = @states.map { |n, t| ["after.#{n}", t] }
      after << ["after.k1", [:int, 0, 0]] if state_scope.any? { |src, _| src == "s.k1" }
      outs = out && chance(0.8) ? [["out", out]] : []
      binders = (["after"] + outs.map(&:first)).join(", ")
      body << "ensures_ast(:#{name}_e) { |#{binders}| #{bool_expr(scope + after + outs, 2)} }"
    end
    body << "preserves :#{@states.first[0]}" if chance(0.1) && targets.none? { |n, _| n == @states.first[0] }
    ["action :#{name}#{head} do |#{args}|", *body.map { |l| "  #{l}" }, "end"]
  end

  # 出力の型の書き方。省略すると、式の型になる（整数は範囲なし）。Enum のラベルを書けるように、枝の出力では Enum の型を省略しない。
  def output_type(out, branched: false)
    case out[0]
    when :int then chance(0.5) ? type_src(out) : nil
    when :enum then branched || chance(0.5) ? "_color" : nil
    end
  end

  # 出力の宣言。型を省略した Enum の出力は、型の決まった式にする（書けなければ型を書く）。
  def returns(out, declared, scope)
    value = if declared then typed(out, scope, 2)
            elsif out[0] == :enum then expr(out, scope, 2)
            else free(out, scope, 2)
            end
    if value.nil?
      declared = "_color"
      value = typed(out, scope, 2)
    end
    "returns_ast#{declared ? "(#{declared})" : ''} { #{value} }"
  end
end
