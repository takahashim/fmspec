# frozen_string_literal: true

require "prism"

# 例の `action` と `step` のブロックの guard と update を、トレーシング版からAST版（guard_ast、update_ast）に
# 機械的に書き直す（docs/plans/action_ast_rewrite.md）。条件のある `goto :行き先, 条件` は `goto_ast(:行き先) { 条件 }` にする。
#
# 書き直しはソースの文字列の上で行い、AST版の変換器とは独立している。式の中では、トレーシング版の書き方のうち
# AST版に別の書き方があるもの（`&` と `&&`、`|` と `||`、`eq` と `==`、`ne` と `!=`、`not_` と `!`、
# `a.implies(b)` と `implies(a, b)`）を置き換え、演算子の結合の違いが出ないように、置き換えた演算のオペランドを
# 括弧で囲む。
# 型を入れたローカル変数（`型 = enum(:名前, ...)`）を使う書き方は、AST版の書き方にする。`型[:ラベル]` は `:ラベル` に、
# `forall(型)` と `exists(型)` は `forall(:名前)` と `exists(:名前)` にする。値のない Option の `none(型)` は `nil` に、
# `型.value(値)` は `値` にする。
# 式に名前を付けた lambda（`名前 = ->(引数) { 式 }`）を `名前.(引数)` で呼ぶ書き方は、`名前(引数)` にし、
# lambda の代入の後ろに、同じ式の定義 `define_ast(:名前) { |引数| 式 }` を加える。
# 式をローカル変数に代入する文（`名前 = 式`）は、`名前 = let_ast { 式 }` にする。
# オペランドが Set の集合の演算子（`|`、`&`、`-`、`<=`）は、`union`、`intersection`、`difference`、`subset?` にする。
# 書き直し器は型を知らないので、`Set[...]`、`set_of` で宣言した状態変数と定数と公開引数、値が Set の Map の添字、
# Set の式を代入した局所変数と、それらの演算をオペランドに持つものを Set とみなす。lambda の引数は、呼び出しで Set を
# 渡したものを Set とみなす。
# ほかの部分はソースのまま残す。
module ActionRewrite
  RENAMES = { :& => "&&", :| => "||", :eq => "==", :ne => "!=" }.freeze
  # オペランドが Set のときの、集合の演算子のAST版の書き方。`<=` は包含で、ほかは Set を返す。
  SET_OPERATORS = { :| => "union", :& => "intersection", :- => "difference", :<= => "subset?" }.freeze
  # Set を受け手にして Set を返すメソッド。
  SET_METHODS = %i[union intersection difference add delete].freeze
  # 式を持たず、そのまま残す文。
  KEEP = %i[choose unchanged goto label].freeze

  Unit = Struct.new(:kind, :name, :line)
  # 書き直しの文脈。`types` は列挙型を代入したローカル変数の名前から列挙型の名前へ、`lambdas` は lambda を代入した
  # ローカル変数の名前から、その代入の節点へ。`used` は、書き直した式が呼んだ lambda の名前。
  # `sets` は Set の状態変数と定数の名前から、Set なら :set、値が Set の Map なら :map へ。`set_locals` は、
  # 書き直すブロックの中で Set を指すローカル変数（公開引数と、Set の式を代入した局所変数）の名前。
  # `set_args` は lambda の名前から、呼び出しで Set を渡した引数の位置の列へ。
  Context = Struct.new(:types, :lambdas, :used, :sets, :set_locals, :set_args)

  module_function

  # 書き直せるブロックの列。ブロックの文が、guard（引数1つ）、update（キーと値の組だけ）、内部選択の代入、
  # ブロックを含まない式のローカル変数への代入、KEEP の文だけからなり、guard か update を1つ以上持つもの。
  def units(source)
    scan(source).map(&:first)
  end

  # `index` 番目の書き直せるブロックだけを書き直したソース。
  def rewrite(source, index)
    _, statements, set_params = scan(source).fetch(index)
    context = Context.new(enum_locals(source), lambda_locals(source), [], set_declarations(source), set_params,
                          Hash.new { |hash, key| hash[key] = [] })
    edits = statements.filter_map do |st|
      replaced = statement(st, " " * st.location.start_column, context)
      [st.location.start_offset, st.location.length, replaced] if replaced
    end
    edits.concat(definitions(context))
    out = source.b.dup
    edits.sort_by { |offset, length, _| [-offset, -length] }.each do |offset, length, text|
      out[offset, length] = text.b
    end
    out.force_encoding(Encoding::UTF_8)
  end

  # 呼んだ lambda の定義を、lambda の代入の後ろに加える編集。定義の本体から呼ぶ lambda も加える。
  # 定義の本体からは、書き直すブロックのローカル変数は見えない。lambda の引数は、呼び出しで Set を渡したものを
  # Set とみなす。
  def definitions(context)
    added = []
    until (pending = context.used.uniq - added).empty?
      added.concat(pending)
      pending.each do |name|
        write = context.lambdas.fetch(name)
        write.value.body.body.first.then { |body| context.used.concat(expr_calls(body, context)) }
      end
    end
    added.map do |name|
      write = context.lambdas.fetch(name)
      lambda = write.value
      names = lambda.parameters.parameters.requireds.map(&:name)
      context.set_locals = context.set_args[name].map { |i| names[i] }
      parameters = names.join(", ")
      body = expr(lambda.body.body.first, context)
      offset = write.location.start_offset + write.location.length
      [offset, 0, "\n#{' ' * write.location.start_column}define_ast(:#{name}) { |#{parameters}| #{body} }"]
    end
  end

  # 式の中で呼ぶ lambda の名前。
  def expr_calls(node, context)
    found = []
    walk(node) { |child| found << child.receiver.name if lambda_call?(child, context) }
    found
  end

  def scan(source)
    found = []
    walk(Prism.parse(source).value) do |node|
      next unless node.is_a?(Prism::CallNode) && node.receiver.nil? && %i[action step].include?(node.name) &&
                  node.block.is_a?(Prism::BlockNode)

      body = node.block.body
      statements = body.is_a?(Prism::StatementsNode) ? body.body : []
      next unless statements.all? { |st| rewritable?(st) }
      next unless statements.any? { |st| st.is_a?(Prism::CallNode) && %i[guard update].include?(st.name) }

      name = node.arguments&.arguments&.first
      name = name.is_a?(Prism::SymbolNode) ? name.unescaped : name&.slice
      found << [Unit.new(node.name, name, node.location.start_line), statements, set_params(node)]
    end
    found
  end

  # 操作の公開引数のうち、型が `set_of(...)` のものの、ブロックの引数の名前。
  def set_params(call)
    pairs = call.arguments&.arguments&.find { |argument| argument.is_a?(Prism::KeywordHashNode) }&.elements || []
    names = pairs.map { |pair| pair.is_a?(Prism::AssocNode) && set_type?(pair.value) }
    parameters = call.block.parameters&.parameters&.requireds&.drop(1) || []
    parameters.each_with_index.filter_map { |parameter, i| parameter.name if names[i] }
  end

  # `state :名前, 型` と `constant :名前, 型` の型が Set か、値が Set の Map なら、名前から :set か :map へ。
  def set_declarations(source)
    found = {}
    walk(Prism.parse(source).value) do |node|
      next unless node.is_a?(Prism::CallNode) && node.receiver.nil? && %i[state constant].include?(node.name)

      name, type = node.arguments&.arguments
      next unless name.is_a?(Prism::SymbolNode)

      if set_type?(type)
        found[name.unescaped.to_sym] = :set
      elsif type.is_a?(Prism::CallNode) && type.name == :map_of && set_type?(type.arguments&.arguments&.last)
        found[name.unescaped.to_sym] = :map
      end
    end
    found
  end

  def set_type?(node) = node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :set_of

  # 式が Set か。`Set[...]`、Set の状態変数と定数、値が Set の Map の添字、Set のローカル変数と、
  # それらを受け手かオペランドにする集合の演算。
  def set?(node, context)
    case node
    when Prism::ParenthesesNode
      body = node.body
      body.is_a?(Prism::StatementsNode) && body.body.length == 1 && set?(body.body.first, context)
    when Prism::LocalVariableReadNode then context.set_locals.include?(node.name)
    when Prism::CallNode then set_call?(node, context)
    else false
    end
  end

  def set_call?(node, context)
    receiver = node.receiver
    arguments = node.arguments&.arguments || []
    return true if node.name == :[] && receiver.is_a?(Prism::ConstantReadNode) && receiver.name == :Set
    if %i[| & -].include?(node.name) && receiver && arguments.length == 1
      return set?(receiver, context) || set?(arguments.first, context)
    end
    return set?(receiver, context) if SET_METHODS.include?(node.name) && receiver
    return context.sets[node.name] == :set if receiver.is_a?(Prism::LocalVariableReadNode) && arguments.empty?

    node.name == :[] && receiver.is_a?(Prism::CallNode) && receiver.receiver.is_a?(Prism::LocalVariableReadNode) &&
      context.sets[receiver.name] == :map
  end

  # 列挙型を代入したローカル変数の名前から、列挙型の名前へ。
  def enum_locals(source)
    found = {}
    walk(Prism.parse(source).value) do |node|
      next unless node.is_a?(Prism::LocalVariableWriteNode)

      value = node.value
      next unless value.is_a?(Prism::CallNode) && value.receiver.nil? && value.name == :enum

      name = value.arguments&.arguments&.first
      found[node.name] = name.unescaped if name.is_a?(Prism::SymbolNode)
    end
    found
  end

  # 引数が通常の位置引数だけで、本体が式1つの lambda を代入したローカル変数の名前から、代入の節点へ。
  def lambda_locals(source)
    found = {}
    walk(Prism.parse(source).value) do |node|
      next unless node.is_a?(Prism::LocalVariableWriteNode) && node.value.is_a?(Prism::LambdaNode)

      parameters = node.value.parameters&.parameters
      body = node.value.body
      next unless parameters.is_a?(Prism::ParametersNode) && parameters.optionals.empty? && parameters.rest.nil? &&
                  parameters.posts.empty? && parameters.keywords.empty? && parameters.keyword_rest.nil? &&
                  parameters.block.nil? && body.is_a?(Prism::StatementsNode) && body.body.length == 1

      found[node.name] = node
    end
    found
  end

  # `名前.(引数)` の形の lambda の呼び出し。
  def lambda_call?(node, context)
    node.is_a?(Prism::CallNode) && node.name == :call && node.receiver.is_a?(Prism::LocalVariableReadNode) &&
      context.lambdas.key?(node.receiver.name) && node.block.nil?
  end

  def rewritable?(statement)
    if statement.is_a?(Prism::LocalVariableWriteNode)
      return true if choose?(statement)

      return !statement.value.is_a?(Prism::LambdaNode) && !block?(statement.value)
    end
    return false unless statement.is_a?(Prism::CallNode) && statement.receiver.nil? && statement.block.nil?
    return true if KEEP.include?(statement.name)

    arguments = statement.arguments&.arguments || []
    case statement.name
    when :guard then arguments.length == 1 && !arguments.first.is_a?(Prism::KeywordHashNode)
    when :update
      arguments.length == 1 && arguments.first.is_a?(Prism::KeywordHashNode) &&
        arguments.first.elements.all? { |pair| pair.is_a?(Prism::AssocNode) && pair.key.is_a?(Prism::SymbolNode) }
    else false
    end
  end

  def choose?(write) = write.value.is_a?(Prism::CallNode) && write.value.name == :choose

  def block?(node) = node.is_a?(Prism::BlockNode) || node.compact_child_nodes.any? { |child| block?(child) }

  def statement(statement, indent, context)
    if statement.is_a?(Prism::LocalVariableWriteNode)
      return if choose?(statement)

      context.set_locals << statement.name if set?(statement.value, context)
      return "#{statement.name} = let_ast { #{expr(statement.value, context)} }"
    end
    return unless statement.is_a?(Prism::CallNode)

    case statement.name
    when :guard then "guard_ast { #{expr(statement.arguments.arguments.first, context)} }"
    when :goto
      target, condition = statement.arguments.arguments
      "goto_ast(#{target.slice}) { #{expr(condition, context)} }" if condition
    when :update
      statement.arguments.arguments.first.elements.map do |pair|
        "update_ast(:#{pair.key.unescaped}) { #{expr(pair.value, context)} }"
      end.join("\n#{indent}")
    end
  end

  # 式のソースを、AST版の書き方にする。
  def expr(node, context)
    types = context.types
    arguments = node.is_a?(Prism::CallNode) ? node.arguments&.arguments || [] : []
    if lambda_call?(node, context)
      context.used << node.receiver.name
      arguments.each_with_index { |argument, i| context.set_args[node.receiver.name] << i if set?(argument, context) }
      return "#{node.receiver.name}(#{arguments.map { |argument| expr(argument, context) }.join(', ')})"
    end

    if node.is_a?(Prism::CallNode) && node.receiver && SET_OPERATORS.key?(node.name) && arguments.length == 1 &&
       (set?(node.receiver, context) || set?(arguments.first, context))
      "(#{expr(node.receiver, context)}).#{SET_OPERATORS.fetch(node.name)}(#{expr(arguments.first, context)})"
    elsif node.is_a?(Prism::CallNode) && node.receiver && RENAMES.key?(node.name) && arguments.length == 1
      "(#{expr(node.receiver, context)}) #{RENAMES.fetch(node.name)} (#{expr(arguments.first, context)})"
    elsif node.is_a?(Prism::CallNode) && node.receiver && node.name == :not_ && arguments.empty?
      "!(#{expr(node.receiver, context)})"
    elsif node.is_a?(Prism::CallNode) && node.receiver && node.name == :implies && arguments.length == 1
      "implies(#{expr(node.receiver, context)}, #{expr(arguments.first, context)})"
    elsif node.is_a?(Prism::CallNode) && node.receiver.nil? && %i[forall exists].include?(node.name) &&
          arguments.length == 1 && type_local?(arguments.first, types) && node.block
      "#{node.name}(:#{types.fetch(arguments.first.name)}) #{splice(node.block, context)}"
    elsif node.is_a?(Prism::CallNode) && node.name == :value && arguments.length == 1 &&
          node.receiver.is_a?(Prism::LocalVariableReadNode)
      expr(arguments.first, context)
    elsif node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :none && arguments.length == 1 && node.block.nil?
      "nil"
    elsif node.is_a?(Prism::CallNode) && node.name == :[] && type_local?(node.receiver, types) &&
          arguments.length == 1 && arguments.first.is_a?(Prism::SymbolNode)
      arguments.first.slice
    else
      splice(node, context)
    end
  end

  # 列挙型を代入したローカル変数の参照。
  def type_local?(node, types)
    node.is_a?(Prism::LocalVariableReadNode) && types.key?(node.name)
  end

  # 子を書き直したソースで置き換える。
  def splice(node, context)
    text = node.slice.b.dup
    base = node.location.start_offset
    node.compact_child_nodes.sort_by { |child| -child.location.start_offset }.each do |child|
      replaced = expr(child, context)
      next if replaced == child.slice

      text[child.location.start_offset - base, child.location.length] = replaced.b
    end
    text.force_encoding(Encoding::UTF_8)
  end

  def walk(node, &visit)
    return unless node.is_a?(Prism::Node)

    yield node
    node.compact_child_nodes.each { |child| walk(child, &visit) }
  end
end
