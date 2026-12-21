# frozen_string_literal: true

require "set"
require "prism"

# DSL の仕様のブロックを、記号式ではなく具体的な値で評価する解釈器。
# test/dsl_concrete_test.rb が、DSL の生成した IR を参照実装で評価した結果と比べる。
#
# Fmspec の Builder、Expr、Types、InvariantAST は使わない。型と値の意味は docs/dsl.md と docs/ir.md から独立に書いた。
# 仕様の定義のブロックと操作のブロックは Ruby で実行して、宣言（状態、操作、式ブロック）を集める。
# 式ブロック（invariant、guard、update など）は実行せず、Prism で読んだ構文木を、状態と引数の
# 具体的な値ごとに評価し直す。
#
# 評価の失敗は例外（EvalError）にする。構文木を左から評価するので、演算はオペランドの失敗を記述順に伝え、
# 打ち切る演算（&&、||、implies、if、all、any）は、評価したオペランドの失敗だけを伝える。
# 量化だけは、本体の失敗を保留して残りをたどる（docs/ir.md の「量化」）。
# expr の名前と define の定義の引数は、参照した位置で式を評価する（名前を式に置き換えた式の意味）。
#
# process、migration、responds、compose は、IR への展開を経ずに、docs/dsl.md に書いた意味で直接評価する
# （プログラムカウンタと goto、クラッシュ、段階、義務の経過、名前空間と同期）。状態は IR の状態変数の名前から
# 値へのハッシュで表し、状態変数と操作は名前で比べる。並びは IR の組み立て方の選択だからである。
module ConcreteDsl
  # この解釈器が扱わない書き方（leads_to、トレーシング版の式など）。
  class Unsupported < StandardError; end

  # DSL が構築時に拒否するはずの書き方。
  class BuildError < StandardError; end

  # 評価の失敗。種類は docs/ir.md の「評価の順序と失敗」の表のとおり。
  class EvalError < StandardError
    attr_reader :kind

    def initialize(kind)
      @kind = kind
      super(kind)
    end
  end

  # 値のある Option。値のない Option は nil。
  Some = Struct.new(:value)

  I64 = (-(2**63))..((2**63) - 1)

  # ---- 型 ----

  module T
    # 型に共通の操作。
    module Common
      def ==(other) = other.class == self.class && other.to_ir == to_ir
      alias eql? ==
      def hash = to_ir.hash

      # 正規順の値の列（キー型）。
      def values = raise(Unsupported, "#{to_ir} の値は列挙しない")

      def rank(value)
        @ranks ||= values.each_with_index.to_h
        @ranks.fetch(value)
      end

      # 値を置くときに、スロットの順で最初に範囲外になる整数。なければ nil。
      def first_out_of_range(_value) = nil
    end

    class Int
      include Common
      attr_reader :min, :max

      def initialize(min, max)
        @min = min
        @max = max
      end

      def any? = min.nil?
      def to_ir = { "int" => { "min" => min, "max" => max } }
      def member?(v) = v.is_a?(Integer) && (any? || v.between?(min, max))
      def values = (min..max).to_a
      def first_out_of_range(v) = member?(v) ? nil : v
      def to_json(v) = v
      def from_json(j) = j
    end

    ANY_INT = Int.new(nil, nil)

    class Bool
      include Common

      def to_ir = { "bool" => {} }
      def member?(v) = [true, false].include?(v)
      def values = [false, true]
      def to_json(v) = v
      def from_json(j) = j
    end

    BOOL = Bool.new

    class Enum
      include Common
      attr_reader :name, :labels

      def initialize(name, labels)
        @name = name
        @labels = labels
      end

      def to_ir = { "enum" => name.to_s }
      def ==(other) = other.is_a?(Enum) && other.name == name && other.labels == labels
      alias eql? ==
      def hash = [name, labels].hash
      def member?(v) = labels.include?(v)
      def values = labels
      def to_json(v) = v.to_s
      def from_json(j) = j.to_sym
    end

    class Tuple
      include Common
      attr_reader :items

      def initialize(items)
        @items = items
      end

      def to_ir = { "tuple" => items.map(&:to_ir) }
      def member?(v) = v.is_a?(Array) && v.length == items.length && items.zip(v).all? { |t, x| t.member?(x) }
      def values = items.map(&:values).reduce([[]]) { |acc, vs| acc.flat_map { |p| vs.map { |x| p + [x] } } }
      def first_out_of_range(v) = items.zip(v).each { |t, x| (bad = t.first_out_of_range(x)) && (return bad) } && nil
      def to_json(v) = items.zip(v).map { |t, x| t.to_json(x) }
      def from_json(j) = items.zip(j).map { |t, x| t.from_json(x) }
    end

    class Record
      include Common
      attr_reader :fields

      def initialize(fields)
        @fields = fields
      end

      def to_ir = { "record" => fields.map { |n, t| { "name" => n.to_s, "type" => t.to_ir } } }
      def member?(v) = v.is_a?(Hash) && v.keys.sort == fields.keys.sort && fields.all? { |n, t| t.member?(v[n]) }

      def values
        names = fields.keys
        Tuple.new(fields.values).values.map { |vs| names.zip(vs).to_h }
      end

      def first_out_of_range(v) = fields.each { |n, t| (bad = t.first_out_of_range(v[n])) && (return bad) } && nil
      def to_json(v) = fields.to_h { |n, t| [n.to_s, t.to_json(v[n])] }
      def from_json(j) = fields.to_h { |n, t| [n, t.from_json(j.fetch(n.to_s))] }
    end

    class Option
      include Common
      attr_reader :inner

      def initialize(inner)
        @inner = inner
      end

      def to_ir = { "option" => inner.to_ir }
      def member?(v) = v.nil? || (v.is_a?(Some) && inner.member?(v.value))
      def values = [nil] + inner.values.map { |x| Some.new(x) }
      def first_out_of_range(v) = v.nil? ? nil : inner.first_out_of_range(v.value)
      def to_json(v) = v.nil? ? nil : { "some" => inner.to_json(v.value) }
      def from_json(j) = j.nil? ? nil : Some.new(inner.from_json(j.fetch("some")))
    end

    class SetOf
      include Common
      attr_reader :elem

      def initialize(elem)
        @elem = elem
      end

      def to_ir = { "set" => elem.to_ir }
      def member?(v) = v.is_a?(::Set) && v.all? { |x| elem.member?(x) }
      def to_json(v) = v.sort_by { |x| elem.rank(x) }.map { |x| elem.to_json(x) }
      def from_json(j) = j.map { |x| elem.from_json(x) }.to_set
    end

    class MapOf
      include Common
      attr_reader :key, :value

      def initialize(key, value)
        @key = key
        @value = value
      end

      def to_ir = { "map" => { "key" => key.to_ir, "value" => value.to_ir } }
      def member?(v) = v.is_a?(Hash) && v.all? { |k, x| key.member?(k) && value.member?(x) }
      def to_json(v) = v.sort_by { |k, _| key.rank(k) }.map { |k, x| [key.to_json(k), value.to_json(x)] }
      def from_json(j) = j.to_h { |k, x| [key.from_json(k), value.from_json(x)] }
    end

    class ListOf
      include Common
      attr_reader :elem, :max

      def initialize(elem, max)
        @elem = elem
        @max = max
      end

      def to_ir = { "list" => { "of" => elem.to_ir, "max" => max } }
      def member?(v) = v.is_a?(Array) && v.length <= max && v.all? { |x| elem.member?(x) }
      def to_json(v) = v.map { |x| elem.to_json(x) }
      def from_json(j) = j.map { |x| elem.from_json(x) }
    end

    module_function

    # IR の型の JSON から型を作る。
    def from_ir(json, enums)
      kind, body = json.first
      case kind
      when "int" then Int.new(body["min"], body["max"])
      when "bool" then BOOL
      when "enum" then enums.fetch(body)
      when "tuple" then Tuple.new(body.map { |t| from_ir(t, enums) })
      when "record" then Record.new(body.to_h { |f| [f["name"].to_sym, from_ir(f["type"], enums)] })
      when "option" then Option.new(from_ir(body, enums))
      when "set" then SetOf.new(from_ir(body, enums))
      when "map" then MapOf.new(from_ir(body["key"], enums), from_ir(body["value"], enums))
      when "list" then ListOf.new(from_ir(body["of"], enums), body["max"])
      end
    end

    # 型の書き方（型か整数の範囲）を型にする。
    def coerce(spec)
      case spec
      when Common then spec
      when Range then Int.new(spec.begin, spec.exclude_end? ? spec.end - 1 : spec.end)
      else raise BuildError, "型ではない: #{spec.inspect}"
      end
    end
  end

  # ---- 値 ----

  # 型を持った具体的な値。型は、型の決まらないリテラルを置く位置の型と、複合型の演算の型の検査に使う。
  Val = Struct.new(:type, :value)

  module_function

  # 状態変数の初期値と定数の Ruby の値を、型に従って値にする。型に属するかは呼び出し側が確かめる。
  def from_ruby(raw, type)
    case type
    when T::Tuple
      raise BuildError, "tuple の値" unless raw.is_a?(Array) && raw.length == type.items.length

      type.items.zip(raw).map { |t, x| from_ruby(x, t) }
    when T::Record
      raise BuildError, "record の値" unless raw.is_a?(Hash) && raw.keys.map(&:to_sym).sort == type.fields.keys.sort

      type.fields.to_h { |n, t| [n, from_ruby(raw.key?(n) ? raw[n] : raw[n.to_s], t)] }
    when T::Option then raw.nil? ? nil : Some.new(from_ruby(raw, type.inner))
    when T::SetOf
      raise BuildError, "set の値" unless raw.is_a?(::Set) || raw.is_a?(Array)

      raw.to_a.to_set { |x| from_ruby(x, type.elem) }
    when T::ListOf
      raise BuildError, "list の値" unless raw.is_a?(Array)

      raw.map { |x| from_ruby(x, type.elem) }
    when T::MapOf
      raise BuildError, "map の値" unless raw.is_a?(Hash)

      raw.to_h { |k, x| [from_ruby(k, type.key), from_ruby(x, type.value)] }
    else raw
    end
  end

  # ---- 式ブロックのソース ----

  # 式ブロックの構文木と、ブロックの引数の名前と、構築時の値を読む束縛。
  # `path` は、BlockNode を含むノードの列（外側から順に）。expr の名前を読むのに使う。
  Block = Struct.new(:node, :params, :binding, :path) do
    # ブロックの本体の、ただ1つの式。
    def body = ConcreteDsl.single(node.body)
  end

  # 内部選択と公開引数の、domain で書いた動的ドメイン。
  DomainAst = Struct.new(:block)

  def single(body)
    statements = body.is_a?(Prism::StatementsNode) ? body.body : [body].compact
    raise BuildError, "式ブロックの本体は式1つ" unless statements.length == 1

    statements.first
  end

  # 式の if（条件演算子も同じ）の、真の枝と偽の枝。elsif は、偽の枝の if である。else は必ず書く。
  def branches(node)
    raise BuildError, "if には else を書く" if node.subsequent.nil?

    otherwise = node.subsequent
    [single(node.statements), otherwise.is_a?(Prism::IfNode) ? otherwise : single(otherwise.statements)]
  end

  # ブロックの範囲と一致する BlockNode を、ブロックのファイルの構文木から探す。範囲は CRuby の命令列から得る。
  def block(proc)
    file, = proc.source_location
    range = RubyVM::InstructionSequence.of(proc).to_a.dig(4, :code_location)
    @trees ||= {}
    root = @trees[file] ||= Prism.parse_file(file).value
    found = find_block(root, range, [])
    raise BuildError, "ブロックの構文木が見つからない（#{file}:#{range&.first}）" unless found

    Block.new(found[0], proc.parameters.map(&:last), proc.binding, found[1])
  end

  # `名前 = choose(型)` の名前。呼び出しの位置の節点の番号で、代入の文を探す。
  def choice_name(location)
    id = RubyVM::AbstractSyntaxTree.node_id_for_backtrace_location(location)
    @trees ||= {}
    root = @trees[location.path] ||= Prism.parse_file(location.path).value
    write = find_write(root, id)
    raise BuildError, "choose は代入の文に書く（#{location.path}:#{location.lineno}）" unless write

    write.name
  end

  def find_write(node, id)
    return node if node.is_a?(Prism::LocalVariableWriteNode) && node.value.node_id == id

    node.compact_child_nodes.each do |child|
      found = find_write(child, id)
      return found if found
    end
    nil
  end

  def find_block(node, range, path)
    location = node.location
    if node.is_a?(Prism::BlockNode) &&
       [location.start_line, location.start_column, location.end_line, location.end_column] == range
      return [node, path.dup]
    end

    path.push(node)
    node.compact_child_nodes.each do |child|
      found = find_block(child, range, path)
      return found if found
    end
    nil
  ensure
    path.pop if path.last.equal?(node)
  end

  # ---- 状態の見え方 ----

  # `s.名前` の受け手になる値。member は `s.名前` の呼び出しの節点を読み、Val か、さらに受け手になる値を返す。
  module View; end

  # 状態変数、定数、名前空間（プロセス、移行、合成した仕様）を名前で読む。
  class StateView
    include View

    def initialize(members)
      @members = members
    end

    def with(extra) = StateView.new(@members.merge(extra))

    # 値は、参照したときに作る手続きでもよい（such_that の遷移後の状態は、参照した状態変数の更新式だけを評価する）。
    def member(node, _ev, _env)
      raise Unsupported, "引数のある状態の参照 #{node.name}" if node.arguments || node.block

      found = @members.fetch(node.name) { raise Unsupported, "状態 #{node.name}" }
      found.is_a?(Proc) ? found.() : found
    end
  end

  # such_that の遷移後の状態。更新のある状態変数は、読んだときに更新式を評価する（範囲は確かめない）。
  class LazyState
    def initialize(state, thunks)
      @state = state
      @thunks = thunks
      @memo = {}
    end

    def fetch(name)
      return @state.fetch(name) unless @thunks.key?(name)

      @memo.fetch(name) { @memo[name] = @thunks.fetch(name).().value }
    end
  end

  # `s.プロセス`。インスタンスの見え方の列。
  class ProcessView
    include View

    def initialize(instances)
      @instances = instances
    end

    def member(node, ev, env)
      case node.name
      when :[]
        i = ev.value(node.arguments.arguments.first, env).value
        @instances.fetch(i) { raise BuildError, "インスタンスの番号 #{i}" }
      when :all?, :any?, :count then traverse(node, ev, env)
      else raise Unsupported, "プロセスのメソッド #{node.name}"
      end
    end

    # インスタンスを番号順にたどる。all? は最初の偽で、any? は最初の真で打ち切る。失敗はその場で伝える
    # （インスタンスの数だけ本体を並べた all、any、和と同じ）。
    def traverse(node, ev, env)
      names = node.block.parameters.parameters.requireds.map(&:name)
      body = ConcreteDsl.single(node.block.body)
      count = 0
      @instances.each_with_index do |instance, i|
        benv = env.merge(names[0] => instance)
        benv[names[1]] = Val.new(T::ANY_INT, i) if names[1]
        held = ev.truth(body, benv)
        return Val.new(T::BOOL, false) if node.name == :all? && !held
        return Val.new(T::BOOL, true) if node.name == :any? && held

        count += 1 if held
      end
      node.name == :count ? Val.new(T::ANY_INT, count) : Val.new(T::BOOL, node.name == :all?)
    end
  end

  # `s.移行`。段階と、段階の比較。
  class MigrationView
    include View

    def initialize(phase)
      @phase = phase
    end

    def member(node, _ev, _env)
      labels = (node.arguments&.arguments || []).map { |a| a.unescaped.to_sym }
      type = @phase.type
      case node.name
      when :phase then @phase
      when :reached then Val.new(T::BOOL, type.rank(@phase.value) >= type.rank(labels.fetch(0)))
      when :during then Val.new(T::BOOL, labels.include?(@phase.value))
      else raise Unsupported, "移行のメソッド #{node.name}"
      end
    end
  end

  # ---- 式の評価 ----

  # 名前を参照した位置で評価する式（expr の名前と、define の定義の引数）。
  Thunk = Struct.new(:node, :env)

  # 環境の中の、構築時の値を読む束縛のキー（Ruby の名前には現れない）。
  BINDING = :"<binding>"

  # 構文木を評価する。環境は、名前から Val、Thunk、状態の見え方へのハッシュ。
  # `model` は、定数（constants）、列挙型（enums）、式の定義（definitions）を読む。
  class Evaluator
    ARITHMETIC = %i[+ - * / %].freeze
    ORDERING = %i[< <= > >=].freeze
    BOOLEAN = %i[! == != < <= > >= include? key? subset? some? none? empty?].freeze

    def initialize(model)
      @model = model
    end

    # Bool の式の値。
    def truth(node, env) = value(node, env).value

    # 式の値（Val）。`expect` は、型の決まらないリテラルを読む型。
    def value(node, env, expect = nil)
      case node
      when Prism::IntegerNode then int(node.value)
      when Prism::TrueNode then bool(true)
      when Prism::FalseNode then bool(false)
      when Prism::NilNode then Val.new(expect, nil)
      when Prism::SymbolNode then Val.new(expect, node.unescaped.to_sym)
      when Prism::ArrayNode then tuple(node.elements, env, expect)
      when Prism::HashNode then record(node.elements, env, expect)
      when Prism::ParenthesesNode then value(ConcreteDsl.single(node.body), env, expect)
      when Prism::AndNode then bool(truth(node.left, env) && truth(node.right, env))
      when Prism::OrNode then bool(truth(node.left, env) || truth(node.right, env))
      when Prism::IfNode then conditional(node, env, expect)
      when Prism::LocalVariableReadNode then local(node.name, env, expect)
      when Prism::CallNode then call(node, env, expect)
      else raise Unsupported, "構文 #{node.class}"
      end
    end

    # 式の型。値を評価せずに、構文から決める。型の決まらないリテラルなら nil。
    def type_of(node, env)
      case node
      when Prism::IntegerNode then T::ANY_INT
      when Prism::TrueNode, Prism::FalseNode, Prism::AndNode, Prism::OrNode then T::BOOL
      when Prism::ParenthesesNode then type_of(ConcreteDsl.single(node.body), env)
      when Prism::IfNode then ConcreteDsl.branches(node).then { |a, b| type_of(a, env) || type_of(b, env) }
      when Prism::LocalVariableReadNode
        case (entry = env[node.name])
        when Val then entry.type
        when Thunk then type_of(entry.node, entry.env)
        when nil then built_type(env[BINDING].local_variable_get(node.name))
        end
      when Prism::CallNode then call_type(node, env)
      end
    end

    private

    def int(v)
      raise EvalError, "overflow" unless I64.cover?(v)

      Val.new(T::ANY_INT, v)
    end

    def bool(v) = Val.new(T::BOOL, v)

    def arguments(node) = node.arguments&.arguments || []

    def local(name, env, expect)
      case (entry = env[name])
      when Val then entry
      when Thunk then value(entry.node, entry.env, expect)
      when nil then built(env.fetch(BINDING).local_variable_get(name), expect)
      else raise Unsupported, "#{name} は状態"
      end
    end

    # 構築時の値（外側のローカル変数）。リテラルと同じく、置く位置の型で読む。
    def built(raw, expect)
      case raw
      when Integer then int(raw)
      when true, false then bool(raw)
      when Symbol, nil then Val.new(expect, raw)
      when ::Set then set_items(raw.to_a.map { |x| -> { built(x, expect&.elem) } }, expect)
      when Hash then Val.new(expect, raw.to_h { |k, x| [k, built(x, expect&.fields&.[](k)).value] })
      else raise Unsupported, "構築時の値 #{raw.inspect}"
      end
    end

    def built_type(raw)
      case raw
      when Integer then T::ANY_INT
      when true, false then T::BOOL
      end
    end

    # 配列で書いた Tuple の値。要素を記述順に評価する。
    def tuple(elements, env, expect)
      items = elements.each_with_index.map { |e, i| value(e, env, expect&.items&.[](i)) }
      Val.new(expect || T::Tuple.new(items.map(&:type)), items.map(&:value))
    end

    # Hash で書いた Record の値。フィールドを型の順に評価する。
    def record(elements, env, expect)
      written = elements.to_h { |e| [e.key.unescaped.to_sym, e.value] }
      names = expect ? expect.fields.keys : written.keys
      Val.new(expect, names.to_h { |n| [n, value(written.fetch(n), env, expect&.fields&.[](n)).value] })
    end

    # Set の値。要素を記述順に評価し、評価するたびに要素の型に属するかを確かめる。
    def set_items(items, expect)
      values = items.map do |item|
        x = item.()
        raise EvalError, "not_in_domain" if expect && !expect.elem.member?(x.value)

        x.value
      end
      Val.new(expect, values.to_set)
    end

    def set_literal?(node)
      node.receiver.is_a?(Prism::ConstantReadNode) && node.receiver.name == :Set && node.name == :[]
    end

    # 節点が状態の見え方（`s`、`s.プロセス`、`s.プロセス[0]`、`s.接頭辞` など）なら、その見え方。
    def view_of(node, env)
      case node
      when Prism::LocalVariableReadNode
        entry = env[node.name]
        entry if entry.is_a?(View)
      when Prism::CallNode
        outer = node.receiver && view_of(node.receiver, env)
        return unless outer

        found = outer.member(node, self, env)
        found if found.is_a?(View)
      end
    end

    def call(node, env, expect)
      return set_items(arguments(node).map { |a| -> { value(a, env, expect&.elem) } }, expect) if set_literal?(node)

      if node.receiver && (view = view_of(node.receiver, env))
        found = view.member(node, self, env)
        raise Unsupported, "#{node.name} は値ではない" unless found.is_a?(Val)

        return found
      end
      return function(node, env, expect) if node.receiver.nil?

      name = node.name
      return bool(!truth(node.receiver, env)) if name == :!
      return int(0 - value(node.receiver, env).value) if name == :-@
      return equality(node, env) if %i[== !=].include?(name)
      return arithmetic(node, env) if ARITHMETIC.include?(name) || ORDERING.include?(name)

      collection_method(node, value(node.receiver, env), arguments(node), env)
    end

    # 式の if。条件を評価し、選んだ枝だけを評価する。型の決まらないリテラルの枝は、もう一方の枝の型で読む。
    def conditional(node, env, expect)
      on_true, on_false = ConcreteDsl.branches(node)
      type = expect || type_of(on_true, env) || type_of(on_false, env)
      chosen = value(truth(node.predicate, env) ? on_true : on_false, env, type)
      Val.new(chosen.type || type, chosen.value)
    end

    # 受け手のない呼び出し。
    def function(node, env, expect)
      args = arguments(node)
      case node.name
      when :implies then bool(!truth(args[0], env) || truth(args[1], env))
      when :all then bool(args.all? { |a| truth(a, env) })
      when :any then bool(args.any? { |a| truth(a, env) })
      when :some
        x = value(args[0], env)
        Val.new(T::Option.new(x.type), Some.new(x.value))
      when :min, :max
        a = value(args[0], env)
        b = value(args[1], env)
        (node.name == :min ? a.value <= b.value : a.value >= b.value) ? a : b
      when :forall, :exists then quantify(node, env)
      when :const then @model.constants.fetch(args[0].unescaped.to_sym)
      else definition(node, args, env, expect)
      end
    end

    # define の定義の呼び出し。本体を、定義の引数を呼び出しの引数の式に結んだ環境で評価する。
    # 本体は閉じているので、本体の環境には定義の引数のほかの名前はない。
    def definition(node, args, env, expect)
      block = @model.definitions.fetch(node.name) { raise Unsupported, "呼び出し #{node.name}" }
      value(block.body, definition_env(block, args, env), expect)
    end

    def definition_env(block, args, env) = block.params.zip(args).to_h { |p, a| [p, Thunk.new(a, env)] }

    # forall は最初の偽で、exists は最初の真で打ち切る。
    # 本体の失敗は最初のものを保留して残りをたどり、打ち切る要素がなければその失敗を返す。
    def quantify(node, env)
      all = node.name == :forall
      over = arguments(node).first
      elem, items = if (type = domain_type(over))
                      [type, type.values.sort_by { |x| type.rank(x) }]
                    else
                      elements(value(over, env))
                    end
      block = node.block
      name = block.parameters.parameters.requireds.first.name
      body = ConcreteDsl.single(block.body)
      pending = nil
      items.each do |x|
        r = truth(body, env.merge(name => Val.new(elem, x)))
        return bool(r) if r != all
      rescue EvalError => e
        pending ||= e
      end
      raise pending if pending

      bool(all)
    end

    # 量化の範囲の型の書き方（:Enumの名前、bool、int(整数..整数)、option(型)）なら、その型。
    def domain_type(node)
      return @model.enums.fetch(node.unescaped) if node.is_a?(Prism::SymbolNode)
      return unless node.is_a?(Prism::CallNode) && node.receiver.nil? && node.block.nil?

      args = arguments(node)
      case node.name
      when :bool then T::BOOL
      when :int then T::Int.new(args[0].left.value, args[0].right.value)
      when :option then T::Option.new(domain_type(args[0]))
      end
    end

    # 量化でたどる値。型は正規順に、要素（Set）、キー（Map）は正規順に、List は位置の順にたどる。
    def elements(c)
      case c.type
      when T::SetOf then [c.type.elem, c.value.sort_by { |x| c.type.elem.rank(x) }]
      when T::MapOf then [c.type.key, c.value.keys.sort_by { |x| c.type.key.rank(x) }]
      else [c.type.elem, c.value]
      end
    end

    # 型の決まらないリテラルは、もう一方の式の型で読む。
    def equality(node, env)
      other = arguments(node).first
      if (type = type_of(node.receiver, env))
        left = value(node.receiver, env)
        right = value(other, env, left.type || type)
      else
        type = type_of(other, env)
        left = value(node.receiver, env, type)
        right = value(other, env, type)
      end
      bool(node.name == :== ? left.value == right.value : left.value != right.value)
    end

    def arithmetic(node, env)
      a = value(node.receiver, env).value
      b = value(arguments(node).first, env).value
      case node.name
      when :+ then int(a + b)
      when :- then int(a - b)
      when :* then int(a * b)
      when :/, :%
        raise EvalError, "division_by_zero" if b.zero?

        int(node.name == :/ ? a / b : a % b)
      else bool(a.public_send(node.name, b))
      end
    end

    # 式を受け手にするメソッド。受け手を評価してから、引数を記述順に評価する。
    def collection_method(node, recv, args, env)
      type = recv.type
      c = recv.value
      arg = ->(t) { value(args[0], env, t).value }
      case node.name
      when :[] then index(node, recv, args[0], env)
      when :some? then bool(!c.nil?)
      when :none? then bool(c.nil?)
      when :empty? then bool(c.empty?)
      when :size then int(c.size)
      when :first, :last
        raise EvalError, "empty" if c.empty?

        Val.new(type.elem, c.public_send(node.name))
      when :pop, :shift
        raise EvalError, "empty" if c.empty?

        Val.new(type, node.name == :pop ? c[0...-1] : c[1..])
      when :unwrap
        raise EvalError, "none" if c.nil?

        Val.new(type.inner, c.value)
      when :keys then Val.new(T::SetOf.new(type.key), c.keys.to_set)
      when :include? then bool(c.include?(arg.(type.elem)))
      when :key? then bool(c.key?(arg.(type.key)))
      when :add
        x = arg.(type.elem)
        raise EvalError, "not_in_domain" unless type.elem.member?(x)

        Val.new(type, c | [x])
      when :push
        # 要素を検査してから、満杯かを調べる。
        x = arg.(type.elem)
        raise EvalError, "not_in_domain" unless type.elem.member?(x)
        raise EvalError, "full" if c.length >= type.max

        Val.new(type, c + [x])
      when :delete
        type.is_a?(T::SetOf) ? Val.new(type, c - [arg.(type.elem)]) : Val.new(type, c.except(arg.(type.key)))
      when :put
        # キーを評価して検査してから、値を評価して検査する。
        k = arg.(type.key)
        raise EvalError, "not_in_domain" unless type.key.member?(k)

        v = value(args[1], env, type.value).value
        raise EvalError, "not_in_domain" unless type.value.member?(v)

        Val.new(type, c.merge(k => v))
      when :union then Val.new(type, c | arg.(type))
      when :intersection then Val.new(type, c & arg.(type))
      when :difference then Val.new(type, c - arg.(type))
      when :subset? then bool(c.subset?(arg.(type)))
      else raise Unsupported, "メソッド #{node.name}"
      end
    end

    def index(node, recv, key, env)
      type = recv.type
      case type
      when T::Tuple then Val.new(type.items[key.value], recv.value[key.value])
      when T::Record then Val.new(type.fields[key.unescaped.to_sym], recv.value[key.unescaped.to_sym])
      when T::ListOf
        i = value(key, env).value
        raise EvalError, "index_out_of_range" unless i >= 0 && i < recv.value.length

        Val.new(type.elem, recv.value[i])
      when T::MapOf
        k = value(key, env, type.key).value
        raise EvalError, "missing_key" unless recv.value.key?(k)

        Val.new(type.value, recv.value[k])
      else raise Unsupported, "#{node.name} の受け手 #{type.inspect}"
      end
    end

    def call_type(node, env)
      return if set_literal?(node)

      if node.receiver && (view = view_of(node.receiver, env))
        return T::BOOL if view.is_a?(ProcessView) && %i[all? any?].include?(node.name)
        return T::ANY_INT if view.is_a?(ProcessView) && node.name == :count

        found = view.member(node, self, env)
        return found.is_a?(Val) ? found.type : nil
      end

      args = arguments(node)
      if node.receiver.nil?
        case node.name
        when :some then (inner = type_of(args[0], env)) && T::Option.new(inner)
        when :min, :max then T::ANY_INT
        when :implies, :all, :any, :forall, :exists then T::BOOL
        when :const then @model.constants.fetch(args[0].unescaped.to_sym).type
        else
          block = @model.definitions.fetch(node.name) { raise Unsupported, "呼び出し #{node.name}" }
          type_of(block.body, definition_env(block, args, env))
        end
      elsif BOOLEAN.include?(node.name) then T::BOOL
      elsif ARITHMETIC.include?(node.name) || node.name == :size || node.name == :-@ then T::ANY_INT
      else
        type = type_of(node.receiver, env)
        case node.name
        when :[]
          case type
          when T::Tuple then type.items[args[0].value]
          when T::Record then type.fields[args[0].unescaped.to_sym]
          when T::ListOf then type.elem
          when T::MapOf then type.value
          end
        when :first, :last then type.elem
        when :unwrap then type.inner
        when :keys then T::SetOf.new(type.key)
        else type
        end
      end
    end
  end

  # ---- 仕様 ----

  # 型の書き方（仕様の定義と操作のブロックで使う）。
  module Types
    def int(range) = T.coerce(range)
    def bool = T::BOOL
    def tuple(*items) = T::Tuple.new(items.map { |t| T.coerce(t) })
    def record(**fields) = T::Record.new(fields.transform_values { |t| T.coerce(t) })
    def option(type) = T::Option.new(T.coerce(type))
    def set_of(type) = T::SetOf.new(T.coerce(type))
    def map_of(key, value) = T::MapOf.new(T.coerce(key), T.coerce(value))
    def list_of(type, max:) = T::ListOf.new(T.coerce(type), max)
    def domain(&block) = DomainAst.new(ConcreteDsl.block(block))
  end

  NONE = Object.new

  # 初期値の候補（initial: か initial_in: の書き方）を、型の値の列にする。
  def candidates(type, initial, initial_in)
    return type.values if initial_in.is_a?(T::Common)

    raw = initial_in.equal?(NONE) ? [initial] : initial_in.to_a
    raw.map do |x|
      v = from_ruby(x, type)
      raise BuildError, "初期値が型に属さない" unless type.member?(v)

      v
    end.uniq
  end

  # Bool の式の評価の結果。"true"、"false"、または失敗の種類。
  def result
    yield ? "true" : "false"
  rescue EvalError => e
    e.kind
  end

  # 状態は、IR の状態変数の名前（文字列）から値へのハッシュで表す。
  # 状態変数と操作の並びは IR の組み立て方の選択なので、名前で比べる。
  StateVar = Struct.new(:name, :type, :candidates)

  # 仕様の定義のブロックを実行して、状態、定数、操作、性質を集める。
  class Model
    include Types

    attr_reader :constants, :enums, :definitions, :evaluator

    def initialize
      @vars = []
      @types = {}
      @plain = []
      @constants = {}
      @actions = []
      @invariants = []
      @enums = {}
      @definitions = {}
      @processes = []
      @migrations = []
      @monitors = []
      @terminal_block = nil
      @initially_block = nil
      @evaluator = Evaluator.new(self)
    end

    def enum(name, *labels)
      found = @enums[name.to_s]
      return found if found && found.labels == labels

      raise BuildError, "列挙型 #{name} のラベルが違う" if found

      @enums[name.to_s] = T::Enum.new(name, labels)
    end

    def add_var(name, type, candidates)
      raise BuildError, "状態変数 #{name} が重なる" if @types.key?(name)

      @vars << StateVar.new(name, type, candidates)
      @types[name] = type
    end

    def state(name, type, initial: NONE, initial_in: NONE)
      type = T.coerce(type)
      add_var(name.to_s, type, ConcreteDsl.candidates(type, initial, initial_in))
      @plain << name.to_sym
    end

    def ghost(name, type, initial:) = state(name, type, initial: initial)

    def constant(name, *args)
      raw = args.last
      type = if args.length == 2 then T.coerce(args[0])
             else
               case raw
               when Integer then T::ANY_INT
               when true, false then T::BOOL
               when Symbol
                 found = @enums.values.select { |e| e.labels.include?(raw) }
                 raise BuildError, "ラベル #{raw} の型が決まらない" unless found.length == 1

                 found[0]
               else raise BuildError, "定数 #{name} の型が決まらない"
               end
             end
      value = ConcreteDsl.from_ruby(raw, type)
      raise BuildError, "定数 #{name} が型に属さない" unless type.member?(value)

      @constants[name.to_sym] = Val.new(type, value)
    end

    def define(name, &block) = @definitions[name.to_sym] = ConcreteDsl.block(block)
    def initially(&block) = @initially_block = ConcreteDsl.block(block)
    def terminal(&block) = @terminal_block = ConcreteDsl.block(block)
    def action(name, **params, &block) = @actions << Action.new(self, name.to_s, params, block)

    def invariant(name, &block)
      found = ConcreteDsl.block(block)
      add_invariant(name.to_s) { |st| evaluate(found, st) }
    end

    def add_invariant(name, &check) = @invariants << [name, check]

    def process(name, count: 1, crash: nil, crash_at: nil, max_crashes: nil, retries: nil, &block)
      @processes << Process.new(self, name, count: count, crash: crash, crash_at: crash_at,
                                            max_crashes: max_crashes, retries: retries, &block)
    end

    def migration(name, phases:, &block) = @migrations << Migration.new(self, name, phases, &block)

    def responds(name, within:, counting: nil, on_terminal: :violation, &block)
      monitor = Monitor.new(self, name.to_s, within, counting&.map(&:to_s), on_terminal)
      monitor.instance_exec(&block)
      @monitors << monitor
      @types[monitor.var] = monitor.type
      add_invariant(name.to_s) { |st| monitor.check(st) }
    end

    # `update(:名前)` の更新先。action のブロックは、state と ghost の状態変数だけを更新する。
    def resolve(target)
      raise BuildError, "状態変数 #{target}" unless @plain.include?(target.to_sym)

      target.to_s
    end

    def var_type(name) = @types.fetch(name)
    def state_names = @vars.map(&:name) + @monitors.map(&:var)
    def invariant_names = @invariants.map(&:first)
    def invariant_result(name, state) = @invariants.to_h.fetch(name).(state)

    # 状態の見え方。state と ghost の状態変数、定数、プロセス、移行を名前で読む。
    def view(state)
      members = @constants.dup
      @plain.each { |n| members[n] = -> { Val.new(@types.fetch(n.to_s), state.fetch(n.to_s)) } }
      @processes.each { |p| members[p.name] = p.view(state) }
      @migrations.each { |m| members[m.name] = MigrationView.new(Val.new(m.type, state.fetch(m.var))) }
      StateView.new(members)
    end

    # 性質のブロックを状態で評価し、"true"、"false"、または失敗の種類を返す。
    def evaluate(block, state, view = view(state))
      env = { block.params.first => view, BINDING => block.binding }
      ConcreteDsl.result { @evaluator.truth(block.body, env) }
    end

    # 終端条件。書かなければ、プロセスがあるときだけ「すべてのインスタンスが終えた」。
    def terminal? = !@terminal_block.nil? || !@processes.empty?

    def terminal_result(state)
      return evaluate(@terminal_block, state) if @terminal_block

      @processes.all? { |p| p.finished?(state) } ? "true" : "false"
    end

    def initial_states
      combos = @vars.reduce([{}]) { |acc, v| acc.flat_map { |st| v.candidates.map { |x| st.merge(v.name => x) } } }
      if @initially_block
        combos = combos.select do |st|
          r = evaluate(@initially_block, st)
          raise BuildError, "初期条件の評価が失敗した" unless %w[true false].include?(r)

          r == "true"
        end
      end
      combos.uniq.map do |st|
        @monitors.reduce(st) { |acc, m| acc.merge(m.var => m.initial(st)) }
      rescue EvalError
        raise BuildError, "初期状態でトリガーか応答の評価が失敗した"
      end
    end

    def actions
      @all_actions ||= all_actions
    end

    def all_actions
      all = @actions + @processes.flat_map(&:actions) + @migrations.flat_map(&:actions)
      @monitors.empty? ? all : all.map { |a| Monitored.new(a, @monitors) }
    end
  end

  # ---- 操作 ----

  # 遷移の前半（guard まで）を終えた状態。`state` は遷移前の状態、`env` は式ブロックの環境、`choices` は内部選択の値。
  Ready = Struct.new(:state, :env, :choices)

  # 操作の共通の流れ。prepare は [:invalid]、[:error, 失敗の列]、または Ready を返す。finish は
  #   [:error, 起こりうる失敗の集合（[箇所, 状態変数名, 種類] の配列）]
  #   [:ok, 遷移先の状態, 出力（なければ nil）, 遷移契約の名前から結果へのハッシュ]
  # を返す。`params` と `choices` は、名前（文字列）から値へのハッシュ。
  module Runnable
    def run(state, params, choices)
      ready = prepare(state, params, choices)
      ready.is_a?(Array) ? ready : finish(ready)
    end
  end

  # 操作のブロックの中の宣言。ブロックを一度だけ実行して集める。
  # `resolve` は update の名前を IR の状態変数の名前にし、`contract` は ensures の名前を IR の遷移契約の名前にする。
  class Declarations
    include Types

    Branch = Struct.new(:updates, :output)
    # 出力の式ブロックと、書いた型（なければ nil）。
    Output = Struct.new(:block, :type)

    attr_reader :name, :choices, :lets, :guards, :always, :condition, :accept, :reject, :contracts, :gotos, :modified, :restriction

    def initialize(model, name, resolve:, contract: ->(n) { n }, gotos: false)
      @model = model
      @name = name
      @resolve = resolve
      @contract = contract
      @choices = []
      @lets = []
      @guards = []
      @always = Branch.new({}, nil)
      @branch = @always
      @condition = nil
      @accept = nil
      @reject = nil
      @contracts = []
      @gotos = gotos ? [] : nil
      @modified = []
      @restriction = nil
    end

    # 変えてよい状態変数。次の値は、型の値から選ぶ内部選択 `名前'` の値である。
    def modifies(*names)
      names.each do |n|
        target = @resolve.(n)
        @modified << target
        @choices << [:"#{n}'", @model.var_type(target)]
      end
      nil
    end

    # modifies の状態変数の次の値が満たす条件。遷移契約 `操作_such_that` にもなる。
    def such_that(&block)
      @restriction = ConcreteDsl.block(block)
      @contracts << ["#{@name}_such_that", @restriction]
      nil
    end

    def enum(name, *labels) = @model.enum(name, *labels)
    def unchanged = nil

    def choose(domain)
      @choices << [ConcreteDsl.choice_name(caller_locations(1, 1).first), domain]
      nil
    end

    # `名前 = expr { 式 }` の名前は、構文木の代入から読む。
    def expr(&block)
      found = ConcreteDsl.block(block)
      write = found.path[-2]
      raise BuildError, "expr は代入の文に書く" unless write.is_a?(Prism::LocalVariableWriteNode)

      @lets << [write.name, found]
      nil
    end

    def guard(&block) = (@guards << ConcreteDsl.block(block)) && nil

    def update(target, &block)
      @branch.updates[@resolve.(target)] = ConcreteDsl.block(block)
      nil
    end

    def returns(type = nil, &block)
      @branch.output = Output.new(ConcreteDsl.block(block), type && T.coerce(type))
      nil
    end

    def accept_if(&block) = (@condition = ConcreteDsl.block(block)) && nil
    def on_accept(&block) = (@accept = in_branch(&block)) && nil
    def on_reject(&block) = (@reject = in_branch(&block)) && nil

    def in_branch
      @branch = Branch.new({}, nil)
      yield
      @branch
    ensure
      @branch = @always
    end

    def ensures(name, &block) = (@contracts << [@contract.(name.to_s), ConcreteDsl.block(block)]) && nil

    # 遷移契約 `操作_preserves_状態変数`。値は、比べる状態変数の名前（文字列）。
    def preserves(*names)
      names.each { |n| @contracts << ["#{@name}_preserves_#{n}", @resolve.(n)] }
      nil
    end

    # 次に実行するステップ。条件のない goto のあとには書けない。
    def goto(target, &block)
      raise Unsupported, "goto はプロセスのステップの中だけ" unless @gotos
      raise BuildError, "条件のない goto のあとの goto" if @gotos.any? { |_, b| b.nil? }

      @gotos << [target.to_sym, block && ConcreteDsl.block(block)]
      nil
    end

    def output? = !!(@always.output || @accept&.output || @reject&.output)
  end

  # 操作の本体（action、ステップ、advance、on_crash のブロック）。ブロックを一度実行して宣言を集め、
  # 状態と引数ごとに式ブロックを評価する。`params` は公開引数の名前（文字列）から型の書き方へのハッシュ。
  # `view` は、状態から状態の見え方を作る手続き（ステップでは、インスタンスのローカル変数を加える）。
  class Body
    attr_reader :decl

    def initialize(model, decl, block, params, view)
      @model = model
      @decl = decl
      @block_params = block ? block.parameters.map(&:last) : []
      @binding = block&.binding
      @params = params
      @view = view
      @evaluator = model.evaluator
      decl.instance_exec(*Array.new(@block_params.length), &block) if block
    end

    def value(block, env, type = nil) = @evaluator.value(block.body, env, type)
    def output? = @decl.output?

    def prepare(state, params, choices)
      pre = @view.(state)
      state_name, *param_names = @block_params
      env = { BINDING => @binding }
      env[state_name] = pre if state_name
      # 動的ドメイン（公開引数、内部選択の順）。[ドメインを評価する手続き, 値] の列。
      domains = []
      bound = []
      @params.each_with_index do |(name, spec), i|
        v = params.fetch(name)
        type = if spec.is_a?(DomainAst)
                 block = spec.block
                 denv = { block.params.first => pre, BINDING => block.binding }
                 block.params.drop(1).each_with_index { |n, j| denv[n] = bound[j] }
                 domains << [-> { value(block, denv) }, v]
                 @evaluator.type_of(block.body, denv).elem
               else
                 T.coerce(spec)
               end
        bound << Val.new(type, v)
        env[param_names[i]] = bound.last if param_names[i]
      end
      @decl.choices.each do |name, spec|
        v = choices.fetch(name.to_s)
        type = if spec.is_a?(DomainAst)
                 block = spec.block
                 denv = env.dup
                 domains << [-> { value(block, denv) }, v]
                 @evaluator.type_of(block.body, denv).elem
               else
                 T.coerce(spec)
               end
        env[name] = Val.new(type, v)
      end
      @decl.lets.each { |name, block| env[name] = Thunk.new(block.body, env) }

      domains.each do |domain, v|
        return [:invalid] unless domain.().value.include?(v)
      rescue EvalError => e
        return [:error, [["guard", "", e.kind]]]
      end
      @decl.guards.each do |block|
        return [:invalid] unless @evaluator.truth(block.body, env)
      rescue EvalError => e
        return [:error, [["guard", "", e.kind]]]
      end
      # such_that は guard のあとで、遷移後の状態で評価する。条件を満たさない値への遷移はない。
      if (cond = @decl.restriction)
        begin
          post = @view.(LazyState.new(state, update_thunks(env, state)))
          return [:invalid] unless @evaluator.truth(cond.body, env.merge(cond.params[0] => post))
        rescue EvalError => e
          return [:error, [["guard", "", e.kind]]]
        end
      end
      Ready.new(state, env, choices)
    end

    # 更新先の状態変数の名前から、更新後の値（Val）を返す手続きへのハッシュ。受理と拒否の枝の更新と、modifies を含む。
    # 出力は [手続き, 型] で、2つ目の値として返す。
    def update_thunks(env, state, with_output: false)
      updates = @decl.always.updates.to_h { |n, block| [n, -> { value(block, env, @model.var_type(n)) }] }
      @decl.modified.each { |n| updates[n] = -> { env.fetch(:"#{n.split('.').last}'") } }
      output = @decl.always.output&.then { |o| [-> { value(o.block, env, o.type) }, o.type] }
      if (condition = @decl.condition)
        accept = @decl.accept || Declarations::Branch.new({}, nil)
        reject = @decl.reject || Declarations::Branch.new({}, nil)
        chosen = begin
          @evaluator.truth(condition.body, env) ? accept : reject
        rescue EvalError => e
          e
        end
        (accept.updates.keys | reject.updates.keys).each do |n|
          updates[n] = lambda do
            raise chosen if chosen.is_a?(EvalError)

            block = chosen.updates[n]
            block ? value(block, env, @model.var_type(n)) : Val.new(@model.var_type(n), state[n])
          end
        end
        if accept.output || reject.output
          type = [accept.output, reject.output].compact.map(&:type).compact.first
          output = [lambda do
            raise chosen if chosen.is_a?(EvalError)
            raise Unsupported, "片方の枝だけの出力" unless chosen.output

            value(chosen.output.block, env, type)
          end, type]
        end
      end
      with_output ? [updates, output] : updates
    end

    # `extra` は、展開が加える更新。状態変数の名前から、環境を受け取って Val を返す手続きへのハッシュ。
    def finish(ready, extra = {})
      env = ready.env
      state = ready.state
      updates, output = update_thunks(env, state, with_output: true)
      extra.each { |n, fn| updates[n] = -> { fn.(env) } }

      errors = []
      after = state.dup
      updates.each do |n, thunk|
        v = thunk.()
        if @model.var_type(n).first_out_of_range(v.value).nil?
          after[n] = v.value
        else
          errors << ["update", n, "out_of_range"]
        end
      rescue EvalError => e
        errors << ["update", n, e.kind]
      end
      out = nil
      if output
        thunk, type = output
        begin
          out = thunk.()
          if type && !type.first_out_of_range(out.value).nil?
            errors << ["output", "", "out_of_range"]
          elsif type
            out = Val.new(type, out.value)
          end
        rescue EvalError => e
          errors << ["output", "", e.kind]
        end
      end
      return [:error, errors] unless errors.empty?

      post = @view.(after)
      contracts = @decl.contracts.to_h do |name, block|
        next [name, state[block] == after[block] ? "true" : "false"] if block.is_a?(String)

        cenv = env.merge(block.params[0] => post)
        cenv[block.params[1]] = out if block.params[1]
        [name, ConcreteDsl.result { @evaluator.truth(block.body, cenv) }]
      end
      [:ok, after, out&.value, contracts]
    end
  end

  # action で書いた操作。
  class Action
    include Runnable
    attr_reader :name, :params

    def initialize(model, name, params, block)
      @name = name
      @params = params.transform_keys(&:to_s)
      decl = Declarations.new(model, name, resolve: model.method(:resolve))
      @body = Body.new(model, decl, block, @params, model.method(:view))
    end

    def output? = @body.output?
    def prepare(state, params, choices) = @body.prepare(state, params, choices)
    def finish(ready) = @body.finish(ready)
  end

  # ---- process ----

  # process のブロックの中の宣言。インスタンスごとに、ブロックを番号で実行して集める。
  class ProcessBody
    include Types
    attr_reader :locals, :steps, :crash_block

    def initialize(model)
      @model = model
      @locals = {}
      @steps = []
      @crash_block = nil
    end

    def enum(name, *labels) = @model.enum(name, *labels)

    def local(name, type, initial: NONE, initial_in: NONE, durable: false)
      type = T.coerce(type)
      @locals[name.to_sym] = { type: type, candidates: ConcreteDsl.candidates(type, initial, initial_in), durable: durable }
    end

    def step(name, &block) = @steps << [name.to_sym, block]
    def on_crash(&block) = @crash_block = block
  end

  # 並行するプロセス。インスタンス i は、プログラムカウンタ `名前[i].pc`、ローカル変数 `名前[i].ローカル変数`、
  # 再起動するクラッシュでは回数 `名前[i].crashes` を状態変数に持つ。
  class Process
    attr_reader :name, :model, :instances, :steps, :pc_type, :crash, :crash_at, :limit, :retries, :crashes_type

    def initialize(model, name, count:, crash:, crash_at:, max_crashes:, retries:, &block)
      raise BuildError, "retries と max_crashes は一緒に書けない" if retries && max_crashes

      @model = model
      @name = name.to_sym
      @crash = crash
      @retries = retries
      @limit = retries || max_crashes || 1
      @instances = Array.new(count) { |i| ProcessBody.new(model).tap { |b| b.instance_exec(i, &block) } }
      @steps = @instances.first.steps.map(&:first)
      raise BuildError, "ステップはインスタンスごとに同じ" unless @instances.all? { |b| b.steps.map(&:first) == @steps }

      labels = @steps + [:done]
      labels << :crashed if crashed_label?
      @pc_type = model.enum("#{name}.pc", *labels)
      @crash_at = crash_at ? crash_at.map(&:to_sym) : @steps.drop(1)
      @crashes_type = T::Int.new(0, @limit) if crash == :restart
      @instances.each_with_index do |b, i|
        model.add_var(var(i, :pc), @pc_type, [@steps.first])
        b.locals.each { |n, l| model.add_var(var(i, n), l[:type], l[:candidates]) }
        model.add_var(var(i, :crashes), @crashes_type, [0]) if @crashes_type
      end
    end

    def crashed_label? = @crash == :abort || (@crash == :restart && @retries)
    def var(i, member) = "#{@name}[#{i}].#{member}"

    def finished?(state)
      ends = crashed_label? ? %i[done crashed] : %i[done]
      @instances.each_index.all? { |i| ends.include?(state.fetch(var(i, :pc))) }
    end

    # `s.プロセス` の見え方。
    def view(state)
      ProcessView.new(@instances.each_index.map do |i|
        pc = state.fetch(var(i, :pc))
        members = { pc: Val.new(@pc_type, pc), done: Val.new(T::BOOL, pc == :done) }
        members[:crashed] = Val.new(T::BOOL, pc == :crashed) if crashed_label?
        members[:crashes] = Val.new(@crashes_type, state.fetch(var(i, :crashes))) if @crashes_type
        StateView.new(members.merge(local_members(state, i)))
      end)
    end

    def local_members(state, i) = @instances[i].locals.to_h { |n, l| [n, Val.new(l[:type], state.fetch(var(i, n)))] }

    # ステップの式ブロックでの見え方。`s.ローカル変数` で、そのインスタンスのローカル変数を読む。
    def step_view(i) = ->(state) { @model.view(state).with(local_members(state, i)) }

    def actions
      @instances.each_index.flat_map do |i|
        steps = @steps.each_index.map { |k| StepAction.new(self, i, k) }
        @crash ? steps + [CrashAction.new(self, i)] : steps
      end
    end
  end

  # プロセスのステップ。プログラムカウンタがそのステップのときだけ有効で、goto の行き先か次のステップに進む。
  class StepAction
    include Runnable
    attr_reader :name

    def initialize(process, i, k)
      @process = process
      @pc = process.var(i, :pc)
      @step = process.steps[k]
      @next = process.steps[k + 1] || :done
      @name = "#{process.name}[#{i}].#{@step}"
      model = process.model
      locals = process.instances[i].locals
      resolve = ->(t) { locals.key?(t.to_sym) ? process.var(i, t) : model.resolve(t) }
      decl = Declarations.new(model, @name, resolve: resolve, contract: ->(n) { "#{process.name}[#{i}].#{n}" }, gotos: true)
      @body = Body.new(model, decl, process.instances[i].steps[k][1], {}, process.step_view(i))
      @evaluator = model.evaluator
    end

    def params = {}
    def output? = @body.output?

    def prepare(state, params, choices)
      return [:invalid] unless state.fetch(@pc) == @step

      @body.prepare(state, params, choices)
    end

    def finish(ready)
      @body.finish(ready, { @pc => ->(env) { Val.new(@process.pc_type, destination(env)) } })
    end

    # goto を書いた順に調べ、最初に条件が真になった行き先。どれでもなければ次のステップ。
    def destination(env)
      @body.decl.gotos.each do |target, cond|
        return target if cond.nil? || @evaluator.truth(cond.body, env)
      end
      @next
    end
  end

  # クラッシュの操作 `名前[i].crash`。
  class CrashAction
    include Runnable
    attr_reader :name

    def initialize(process, i)
      @process = process
      @i = i
      @name = "#{process.name}[#{i}].crash"
      model = process.model
      locals = process.instances[i].locals
      resolve = lambda do |t|
        raise BuildError, "on_crash はローカル変数を更新できない" if locals.key?(t.to_sym)

        model.resolve(t)
      end
      decl = Declarations.new(model, @name, resolve: resolve, contract: ->(n) { "#{process.name}[#{i}].#{n}" })
      @body = Body.new(model, decl, process.instances[i].crash_block, {}, model.method(:view))
      # 再起動で選び直すローカル変数（durable でなく、初期値の候補が複数）。
      @reselect = process.crash == :restart ? locals.select { |_, l| !l[:durable] && l[:candidates].length > 1 } : {}
    end

    def params = {}
    def output? = false
    def var(member) = @process.var(@i, member)

    def prepare(state, params, choices)
      return [:invalid] unless @process.crash_at.include?(state.fetch(var(:pc)))
      return [:invalid] if @process.crash == :restart && !@process.retries && state.fetch(var(:crashes)) >= @process.limit
      return [:invalid] unless @reselect.all? { |n, l| l[:candidates].include?(choices.fetch(n.to_s)) }

      @body.prepare(state, params, choices)
    end

    def finish(ready)
      @body.finish(ready, resets(ready))
    end

    # :abort と、再試行が尽きた retries: では :crashed で終える。再起動では、最初のステップに戻り、
    # durable でないローカル変数を初期値（候補が複数なら選び直した値）に戻し、回数を1増やす。
    def resets(ready)
      pc = ->(label) { ->(_env) { Val.new(@process.pc_type, label) } }
      crashes = ready.state[var(:crashes)]
      return { var(:pc) => pc.(:crashed) } if @process.crash == :abort
      return { var(:pc) => pc.(:crashed) } if @process.retries && crashes >= @process.retries

      updates = { var(:pc) => pc.(@process.steps.first) }
      @process.instances[@i].locals.each do |n, l|
        next if l[:durable]

        v = @reselect.key?(n) ? ready.choices.fetch(n.to_s) : l[:candidates].first
        updates[var(n)] = ->(_env) { Val.new(l[:type], v) }
      end
      updates[var(:crashes)] = ->(_env) { Val.new(@process.crashes_type, crashes + 1) }
      updates
    end
  end

  # ---- migration ----

  # migration のブロックの中の宣言。
  class MigrationBody
    attr_reader :advances, :properties

    def initialize
      @advances = {}
      @properties = []
    end

    def advance(phase, &block) = @advances[phase.to_sym] = block
    def holds(name, during:, &block) = @properties << [name.to_s, during.map(&:to_sym), ConcreteDsl.block(block)]
  end

  # 移行。段階を状態変数 `名前.phase` に持ち、段階ごとに、その段階へ進む操作 `名前.段階` を作る。
  class Migration
    attr_reader :name, :type, :var, :model, :body, :phases

    def initialize(model, name, phases, &block)
      @model = model
      @name = name.to_sym
      @phases = phases.map(&:to_sym)
      @var = "#{name}.phase"
      @type = model.enum(@var, *@phases)
      model.add_var(@var, @type, [@phases.first])
      @body = MigrationBody.new
      @body.instance_exec(&block) if block
      @body.properties.each do |hold, during, found|
        # 段階が during のどれかでなければ、式を評価せずに成り立つ。
        model.add_invariant("#{name}.#{hold}") { |st| during.include?(st.fetch(@var)) ? model.evaluate(found, st) : "true" }
      end
    end

    def actions = @phases.each_cons(2).map { |from, to| AdvanceAction.new(self, from, to) }
  end

  # 移行の段階を進める操作。直前の段階にいるときだけ有効で、advance の guard と更新に、段階の更新を加える。
  class AdvanceAction
    include Runnable
    attr_reader :name

    def initialize(migration, from, to)
      @migration = migration
      @from = from
      @to = to
      @name = "#{migration.name}.#{to}"
      model = migration.model
      decl = Declarations.new(model, @name, resolve: model.method(:resolve))
      @body = Body.new(model, decl, migration.body.advances[to], {}, model.method(:view))
    end

    def params = {}
    def output? = @body.output?

    def prepare(state, params, choices)
      return [:invalid] unless state.fetch(@migration.var) == @from

      @body.prepare(state, params, choices)
    end

    def finish(ready) = @body.finish(ready, { @migration.var => ->(_env) { Val.new(@migration.type, @to) } })
  end

  # ---- responds ----

  # 有界応答性。docs/dsl.md の「有界応答性」の義務の意味で書く。
  #
  # 位置 i のトリガーは義務を作り、i から数えるステップが within 以下の位置（i 自身を含む）で応答が起きれば
  # 果たされる。同時に存在する義務は1つの応答ですべて果たされるので、残っている義務のうち最も古いものの経過
  # （数えるステップの数）だけで、違反かが決まる。状態変数 `名前.elapsed` に、その経過（義務がなければ -1、
  # 期限を過ぎていれば within + 1）を持つ。
  class Monitor
    attr_reader :var, :type

    def initialize(model, name, within, counting, on_terminal)
      @model = model
      @name = name
      @within = within
      @counting = counting
      @on_terminal = on_terminal
      @var = "#{name}.elapsed"
      @type = T::Int.new(-1, within + 1)
      @trigger = [[], nil]
      @response = [[], nil]
    end

    def trigger(*actions, &block) = @trigger = [actions.map(&:to_s), block && ConcreteDsl.block(block)]
    def response(*actions, &block) = @response = [actions.map(&:to_s), block && ConcreteDsl.block(block)]

    # 位置で、トリガーか応答が起きるか。`action` はその位置に至る操作（初期状態では nil）、`state` はその位置の状態。
    def occurs?(part, action, state)
      actions, block = part
      return true if action && actions.include?(action)
      return false unless block

      r = @model.evaluate(block, state)
      raise EvalError, r unless %w[true false].include?(r)

      r == "true"
    end

    def initial(state) = !occurs?(@response, nil, state) && occurs?(@trigger, nil, state) ? 0 : -1

    # 操作 `action` で `after` に至ったときの経過。応答は、トリガーより先に調べる（応答があれば、
    # 同じ位置のトリガーの義務も果たされる）。期限を過ぎていれば、応答を調べずに過ぎたままにする。
    def advance(elapsed, action, after)
      if elapsed.negative?
        return -1 if occurs?(@response, action, after)

        return occurs?(@trigger, action, after) ? 0 : -1
      end
      counted = elapsed + (@counting.nil? || @counting.include?(action) ? 1 : 0)
      return @within + 1 if counted > @within

      occurs?(@response, action, after) ? -1 : counted
    end

    # 不変条件。期限を過ぎていない。on_terminal: :violation なら、義務を残したまま終端状態にない。
    def check(state)
      elapsed = state.fetch(@var)
      return "false" if elapsed > @within
      return "true" unless @on_terminal == :violation && @model.terminal?

      t = @model.terminal_result(state)
      return t unless %w[true false].include?(t)

      t == "true" && elapsed >= 0 ? "false" : "true"
    end
  end

  # 有界応答性のある仕様の操作。遷移のあと、各モニタの経過を更新する。
  class Monitored
    include Runnable

    def initialize(inner, monitors)
      @inner = inner
      @monitors = monitors
    end

    def name = @inner.name
    def params = @inner.params
    def output? = @inner.output?
    def prepare(state, params, choices) = @inner.prepare(state, params, choices)

    def finish(ready)
      outcome = @inner.finish(ready)
      return outcome unless outcome[0] == :ok

      after = outcome[1].dup
      errors = []
      @monitors.each do |m|
        after[m.var] = m.advance(ready.state.fetch(m.var), name, outcome[1])
      rescue EvalError => e
        errors << ["update", m.var, e.kind]
      end
      errors.empty? ? [:ok, after, *outcome[2..]] : [:error, errors]
    end
  end

  # ---- compose ----

  # 合成した仕様。各仕様の状態変数、操作、不変条件、遷移契約の名前に接頭辞を付ける。
  class Composite
    attr_reader :constants, :definitions, :evaluator

    def initialize(parts, &block)
      @parts = parts.transform_keys(&:to_s)
      @syncs = []
      @invariants = []
      @initially_block = nil
      @terminal_block = nil
      @constants = {}
      @definitions = {}
      @evaluator = Evaluator.new(self)
      instance_exec(&block) if block
    end

    def sync(name, **members) = @syncs << [name.to_s, members.to_h { |p, a| [p.to_s, a.to_s] }]
    def invariant(name, &block) = @invariants << [name.to_s, ConcreteDsl.block(block)]
    def initially(&block) = @initially_block = ConcreteDsl.block(block)
    def terminal(&block) = @terminal_block = ConcreteDsl.block(block)

    def enums
      @parts.values.map(&:enums).reduce({}) do |acc, e|
        acc.merge(e) { |n, a, b| a == b ? a : raise(BuildError, "列挙型 #{n} のラベルが違う") }
      end
    end

    def self.project(state, prefix)
      state.each_with_object({}) { |(k, v), h| h[k.delete_prefix("#{prefix}.")] = v if k.start_with?("#{prefix}.") }
    end

    def state_names = @parts.flat_map { |p, m| m.state_names.map { |n| "#{p}.#{n}" } }
    def var_type(name) = @parts.fetch(name[/\A[^.]+/]).var_type(name.delete_prefix("#{name[/\A[^.]+/]}."))
    def view(state) = StateView.new(@parts.to_h { |p, m| [p.to_sym, m.view(Composite.project(state, p))] })

    def invariant_names = @parts.flat_map { |p, m| m.invariant_names.map { |n| "#{p}.#{n}" } } + @invariants.map(&:first)

    def invariant_result(name, state)
      own = @invariants.to_h[name]
      return evaluate(own, state) if own

      prefix, inner = name.split(".", 2)
      @parts.fetch(prefix).invariant_result(inner, Composite.project(state, prefix))
    end

    def evaluate(block, state)
      env = { block.params.first => view(state), BINDING => block.binding }
      ConcreteDsl.result { @evaluator.truth(block.body, env) }
    end

    # 終端条件。書かなければ、すべての仕様が終端であること（終端条件のない仕様があれば、終端条件を持たない）。
    def terminal? = !@terminal_block.nil? || @parts.values.all?(&:terminal?)

    def terminal_result(state)
      return evaluate(@terminal_block, state) if @terminal_block

      @parts.each do |p, m|
        r = m.terminal_result(Composite.project(state, p))
        return r unless r == "true"
      end
      "true"
    end

    def initial_states
      combos = @parts.reduce([{}]) do |acc, (p, m)|
        rows = m.initial_states.map { |st| st.transform_keys { |k| "#{p}.#{k}" } }
        acc.flat_map { |st| rows.map { |row| st.merge(row) } }
      end
      return combos unless @initially_block

      combos.select do |st|
        r = evaluate(@initially_block, st)
        raise BuildError, "初期条件の評価が失敗した" unless %w[true false].include?(r)

        r == "true"
      end
    end

    def actions
      @all_actions ||= all_actions
    end

    def all_actions
      synced = @syncs.flat_map { |_, members| members.to_a }
      alone = @parts.flat_map do |p, m|
        m.actions.reject { |a| synced.include?([p, a.name]) }.map { |a| Prefixed.new(p, a) }
      end
      alone + @syncs.map do |name, members|
        SyncAction.new(name, members.map { |p, a| [p, @parts.fetch(p).actions.find { |x| x.name == a }] })
      end
    end
  end

  # 合成した仕様の操作の、遷移の前半を終えた状態。`inner` は、各仕様の操作の prepare の結果。
  Wrapped = Struct.new(:state, :inner)

  # 結果の状態変数と遷移契約の名前に、接頭辞を付ける。
  module Prefixing
    def prefixed(outcome, prefix, state)
      case outcome[0]
      when :ok
        after = state.merge(outcome[1].transform_keys { |k| "#{prefix}.#{k}" })
        [:ok, after, outcome[2], outcome[3].transform_keys { |k| "#{prefix}.#{k}" }]
      when :error then [:error, outcome[1].map { |site, target, kind| [site, target.empty? ? "" : "#{prefix}.#{target}", kind] }]
      else outcome
      end
    end
  end

  # 同期しない操作。他の仕様の状態を変えずに、単独で実行する。
  class Prefixed
    include Runnable
    include Prefixing

    def initialize(prefix, inner)
      @prefix = prefix
      @inner = inner
    end

    def name = "#{@prefix}.#{@inner.name}"
    def params = @inner.params
    def output? = @inner.output?

    def prepare(state, params, choices)
      ready = @inner.prepare(Composite.project(state, @prefix), params, choices)
      ready.is_a?(Array) ? prefixed(ready, @prefix, state) : Wrapped.new(state, ready)
    end

    def finish(wrapped) = prefixed(@inner.finish(wrapped.inner), @prefix, wrapped.state)
  end

  # 同期した操作。各仕様の guard を仕様の順にすべて調べてから、すべての仕様の状態を一度に更新する。
  # 同じ名前の公開引数は、すべての仕様で同じ値をとる。
  class SyncAction
    include Runnable
    include Prefixing
    attr_reader :name

    def initialize(name, members)
      @name = name
      @members = members
    end

    def params = @members.reduce({}) { |acc, (_, a)| acc.merge(a.params) }
    def output? = @members.any? { |_, a| a.output? }

    def prepare(state, params, choices)
      readies = @members.map do |p, a|
        ready = a.prepare(Composite.project(state, p), params, choices)
        return prefixed(ready, p, state) if ready.is_a?(Array)

        [p, a, ready]
      end
      Wrapped.new(state, readies)
    end

    def finish(wrapped)
      state = wrapped.state
      readies = wrapped.inner
      errors = []
      after = state
      out = nil
      contracts = {}
      readies.each do |p, a, ready|
        outcome = prefixed(a.finish(ready), p, state)
        next errors.concat(outcome[1]) if outcome[0] == :error

        after = after.merge(outcome[1].select { |k, _| k.start_with?("#{p}.") })
        out = outcome[2] if a.output?
        contracts.merge!(outcome[3])
      end
      errors.empty? ? [:ok, after, out, contracts] : [:error, errors]
    end
  end

  # 仕様の定義のブロックを実行する。
  def define(&block)
    model = Model.new
    model.instance_eval(&block)
    model
  end

  # 仕様を合成する。`parts` は、接頭辞から ConcreteDsl.define で定義した仕様へのハッシュ。
  def compose(**parts, &block) = Composite.new(parts, &block)
end
