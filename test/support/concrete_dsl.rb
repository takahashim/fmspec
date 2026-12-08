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
module ConcreteDsl
  # この解釈器が扱わない書き方（process、migration、responds、トレーシング版の式など）。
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

  # ---- 式の評価 ----

  # 名前を参照した位置で評価する式（expr の名前と、define の定義の引数）。
  Thunk = Struct.new(:node, :env)

  # 状態（遷移前か遷移後）。`s.名前` で、状態変数と定数の値を読む。
  StateView = Struct.new(:values)

  # 環境の中の、構築時の値を読む束縛のキー（Ruby の名前には現れない）。
  BINDING = :"<binding>"

  # 構文木を評価する。環境は、名前から Val、Thunk、StateView へのハッシュ。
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

    def state_reference?(node, env)
      node.receiver.is_a?(Prism::LocalVariableReadNode) && env[node.receiver.name].is_a?(StateView) && node.arguments.nil?
    end

    def call(node, env, expect)
      return set_items(arguments(node).map { |a| -> { value(a, env, expect&.elem) } }, expect) if set_literal?(node)
      return env[node.receiver.name].values.fetch(node.name) if state_reference?(node, env)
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
      return env[node.receiver.name].values.fetch(node.name).type if state_reference?(node, env)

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

  # 仕様の定義のブロックを実行して、状態、定数、操作、性質を集める。
  class Model
    include Types

    attr_reader :states, :constants, :actions, :invariants, :terminal_block, :initially_block, :enums, :definitions

    def initialize
      @states = []
      @constants = {}
      @actions = []
      @invariants = []
      @enums = {}
      @definitions = {}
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

    def state(name, type, initial: NONE, initial_in: NONE)
      @states << { name: name.to_sym, type: T.coerce(type), initial: initial, initial_in: initial_in }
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
    def invariant(name, &block) = @invariants << [name.to_s, ConcreteDsl.block(block)]
    def terminal(&block) = @terminal_block = ConcreteDsl.block(block)
    def action(name, **params, &block) = @actions << Action.new(self, name.to_s, params, block)

    %i[process migration responds].each do |m|
      define_method(m) { |*| raise Unsupported, m.to_s }
    end

    def view(values)
      names = @states.map { |s| s[:name] }
      StateView.new(@constants.merge(names.zip(values.each_with_index.map { |v, i| Val.new(@states[i][:type], v) }).to_h))
    end

    # 状態変数ごとの初期値の候補。
    def candidates(st)
      type = st[:type]
      raw = if st[:initial_in].equal?(NONE)
              [st[:initial]]
            elsif st[:initial_in].is_a?(T::Common)
              return st[:initial_in].values
            else
              st[:initial_in].to_a
            end
      raw.map do |x|
        v = ConcreteDsl.from_ruby(x, type)
        raise BuildError, "初期値が型に属さない" unless type.member?(v)

        v
      end
    end

    def initial_states
      combos = @states.map { |st| candidates(st) }.reduce([[]]) { |acc, vs| acc.flat_map { |p| vs.map { |v| p + [v] } } }
      combos = combos.select { |vs| holds?(@initially_block, vs) } if @initially_block
      combos.uniq
    end

    def holds?(block, values)
      r = evaluate(block, values)
      raise BuildError, "初期条件の評価が失敗した" unless r == "true" || r == "false"

      r == "true"
    end

    # 性質のブロックを状態で評価し、"true"、"false"、または失敗の種類を返す。
    def evaluate(block, values)
      env = { block.params.first => view(values), BINDING => block.binding }
      ConcreteDsl.result { @evaluator.truth(block.body, env) }
    end
  end

  # Bool の式の評価の結果。"true"、"false"、または失敗の種類。
  def result
    yield ? "true" : "false"
  rescue EvalError => e
    e.kind
  end

  # 操作。ブロックを一度実行して宣言を集め、式ブロックを状態と引数の値ごとに評価する。
  class Action
    attr_reader :name, :params

    def initialize(model, name, params, block)
      @model = model
      @name = name
      @params = params
      @block = block
      @decl = Declarations.new(model, name)
      @decl.instance_exec(*Array.new(block.parameters.length), &block)
    end

    # 状態と引数（公開引数、内部選択の値）での結果。
    #   [:invalid]
    #   [:error, 起こりうる失敗の集合（[箇所, 状態変数名, 種類] の配列）]
    #   [:ok, 遷移先の状態, 出力（なければ nil）, 遷移契約の名前から結果へのハッシュ]
    def run(state, args, choices)
      Run.new(@model, @decl, state, @block.binding).outcome(@block.parameters.map(&:last), @params.values, args, choices)
    end
  end

  # 操作のブロックの中の宣言。ブロックを一度だけ実行して集める。
  class Declarations
    include Types

    Branch = Struct.new(:updates, :output)
    # 出力の式ブロックと、書いた型（なければ nil）。
    Output = Struct.new(:block, :type)

    attr_reader :name, :choices, :lets, :guards, :always, :condition, :accept, :reject, :contracts

    def initialize(model, name)
      @model = model
      @name = name
      @choices = []
      @lets = []
      @guards = []
      @always = Branch.new({}, nil)
      @branch = @always
      @condition = nil
      @accept = nil
      @reject = nil
      @contracts = []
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
      index = @model.states.index { |s| s[:name] == target } or raise BuildError, "状態変数 #{target}"
      @branch.updates[index] = ConcreteDsl.block(block)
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

    def ensures(name, &block) = (@contracts << [name.to_s, ConcreteDsl.block(block)]) && nil

    def preserves(*names)
      names.each do |n|
        index = @model.states.index { |s| s[:name] == n.to_sym } or raise BuildError, "状態変数 #{n}"
        @contracts << ["#{@name}_preserves_#{n}", index]
      end
      nil
    end

    %i[goto].each do |m|
      define_method(m) { |*| raise Unsupported, m.to_s }
    end
  end

  # 1つの状態と引数での、操作の評価。
  class Run
    # `binding` は、構築時の値を読む束縛（操作のブロックの外側）。
    def initialize(model, decl, state, binding)
      @model = model
      @decl = decl
      @state = state
      @binding = binding
      @evaluator = Evaluator.new(model)
    end

    def value(block, env, type = nil) = @evaluator.value(block.body, env, type)

    def outcome(names, specs, args, choices)
      pre = @model.view(@state)
      state_name, *param_names = names
      env = { state_name => pre, BINDING => @binding }
      # 動的ドメイン（公開引数、内部選択の順）。[ドメインを評価する手続き, 値] の列。
      domains = []
      bound = []
      specs.each_with_index do |spec, i|
        type = if spec.is_a?(DomainAst)
                 block = spec.block
                 denv = { block.params.first => pre, BINDING => block.binding }
                 block.params.drop(1).each_with_index { |n, j| denv[n] = bound[j] }
                 domains << [-> { value(block, denv) }, args[i]]
                 @evaluator.type_of(block.body, denv).elem
               else
                 T.coerce(spec)
               end
        bound << Val.new(type, args[i])
        env[param_names[i]] = bound.last
      end
      @decl.choices.each_with_index do |(name, spec), i|
        type = if spec.is_a?(DomainAst)
                 block = spec.block
                 denv = env.dup
                 domains << [-> { value(block, denv) }, choices[i]]
                 @evaluator.type_of(block.body, denv).elem
               else
                 T.coerce(spec)
               end
        env[name] = Val.new(type, choices[i])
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
      transition(env)
    end

    def transition(env)
      updates = @decl.always.updates.to_h { |i, block| [i, -> { value(block, env, state_type(i)) }] }
      output = @decl.always.output&.then { |o| [-> { value(o.block, env, o.type) }, o.type] }
      if (condition = @decl.condition)
        accept = @decl.accept || Declarations::Branch.new({}, nil)
        reject = @decl.reject || Declarations::Branch.new({}, nil)
        chosen = begin
          @evaluator.truth(condition.body, env) ? accept : reject
        rescue EvalError => e
          e
        end
        (accept.updates.keys | reject.updates.keys).each do |i|
          updates[i] = lambda do
            raise chosen if chosen.is_a?(EvalError)

            block = chosen.updates[i]
            block ? value(block, env, state_type(i)) : Val.new(state_type(i), @state[i])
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

      errors = []
      after = @state.dup
      updates.each do |i, thunk|
        v = thunk.()
        if state_type(i).first_out_of_range(v.value).nil?
          after[i] = v.value
        else
          errors << ["update", state_name(i), "out_of_range"]
        end
      rescue EvalError => e
        errors << ["update", state_name(i), e.kind]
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

      post = @model.view(after)
      contracts = @decl.contracts.to_h do |name, block|
        next [name, @state[block] == after[block] ? "true" : "false"] if block.is_a?(Integer)

        cenv = env.merge(block.params[0] => post)
        cenv[block.params[1]] = out if block.params[1]
        [name, ConcreteDsl.result { @evaluator.truth(block.body, cenv) }]
      end
      [:ok, after, out&.value, contracts]
    end

    def state_type(index) = @model.states[index][:type]
    def state_name(index) = @model.states[index][:name].to_s
  end

  # 仕様の定義のブロックを実行する。
  def define(&block)
    model = Model.new
    model.instance_eval(&block)
    model
  end
end
