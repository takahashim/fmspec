# frozen_string_literal: true

require "prism"

# 例の `action` と `step` のブロックの guard と update を、トレーシング版からAST版（guard_ast、update_ast）に
# 機械的に書き直す（docs/plans/action_ast_rewrite.md）。
#
# 書き直しはソースの文字列の上で行い、AST版の変換器とは独立している。式の中では、トレーシング版の書き方のうち
# AST版に別の書き方があるもの（`&` と `&&`、`|` と `||`、`eq` と `==`、`ne` と `!=`、`not_` と `!`、
# `a.implies(b)` と `implies(a, b)`）を置き換え、演算子の結合の違いが出ないように、置き換えた演算のオペランドを
# 括弧で囲む。
# 型を入れたローカル変数（`型 = enum(:名前, ...)`）を使う書き方は、AST版の書き方にする。`型[:ラベル]` は `:ラベル` に、
# `forall(型)` と `exists(型)` は `forall(:名前)` と `exists(:名前)` にする。値のない Option の `none(型)` は `nil` に、
# `型.value(値)` は `値` にする。
# ほかの部分はソースのまま残す。
module ActionRewrite
  RENAMES = { :& => "&&", :| => "||", :eq => "==", :ne => "!=" }.freeze
  # 式を持たず、そのまま残す文。
  KEEP = %i[choose unchanged goto label].freeze

  Unit = Struct.new(:kind, :name, :line)

  module_function

  # 書き直せるブロックの列。ブロックの文が、guard（引数1つ）、update（キーと値の組だけ）、内部選択の代入、
  # KEEP の文だけからなり、guard か update を1つ以上持つもの。
  def units(source)
    scan(source).map(&:first)
  end

  # `index` 番目の書き直せるブロックだけを書き直したソース。
  def rewrite(source, index)
    _, statements = scan(source).fetch(index)
    types = enum_locals(source)
    out = source.b.dup
    statements.sort_by { |st| -st.location.start_offset }.each do |st|
      replaced = statement(st, " " * st.location.start_column, types)
      out[st.location.start_offset, st.location.length] = replaced.b if replaced
    end
    out.force_encoding(Encoding::UTF_8)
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
      found << [Unit.new(node.name, name, node.location.start_line), statements]
    end
    found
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

  def rewritable?(statement)
    if statement.is_a?(Prism::LocalVariableWriteNode)
      return statement.value.is_a?(Prism::CallNode) && statement.value.name == :choose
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

  def statement(statement, indent, types)
    return unless statement.is_a?(Prism::CallNode)

    case statement.name
    when :guard then "guard_ast { #{expr(statement.arguments.arguments.first, types)} }"
    when :update
      statement.arguments.arguments.first.elements.map do |pair|
        "update_ast(:#{pair.key.unescaped}) { #{expr(pair.value, types)} }"
      end.join("\n#{indent}")
    end
  end

  # 式のソースを、AST版の書き方にする。`types` は、列挙型を代入したローカル変数の名前から、列挙型の名前へ。
  def expr(node, types)
    arguments = node.is_a?(Prism::CallNode) ? node.arguments&.arguments || [] : []
    if node.is_a?(Prism::CallNode) && node.receiver && RENAMES.key?(node.name) && arguments.length == 1
      "(#{expr(node.receiver, types)}) #{RENAMES.fetch(node.name)} (#{expr(arguments.first, types)})"
    elsif node.is_a?(Prism::CallNode) && node.receiver && node.name == :not_ && arguments.empty?
      "!(#{expr(node.receiver, types)})"
    elsif node.is_a?(Prism::CallNode) && node.receiver && node.name == :implies && arguments.length == 1
      "implies(#{expr(node.receiver, types)}, #{expr(arguments.first, types)})"
    elsif node.is_a?(Prism::CallNode) && node.receiver.nil? && %i[forall exists].include?(node.name) &&
          arguments.length == 1 && type_local?(arguments.first, types) && node.block
      "#{node.name}(:#{types.fetch(arguments.first.name)}) #{splice(node.block, types)}"
    elsif node.is_a?(Prism::CallNode) && node.name == :value && arguments.length == 1 &&
          node.receiver.is_a?(Prism::LocalVariableReadNode)
      expr(arguments.first, types)
    elsif node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :none && arguments.length == 1 && node.block.nil?
      "nil"
    elsif node.is_a?(Prism::CallNode) && node.name == :[] && type_local?(node.receiver, types) &&
          arguments.length == 1 && arguments.first.is_a?(Prism::SymbolNode)
      arguments.first.slice
    else
      splice(node, types)
    end
  end

  # 列挙型を代入したローカル変数の参照。
  def type_local?(node, types)
    node.is_a?(Prism::LocalVariableReadNode) && types.key?(node.name)
  end

  # 子を書き直したソースで置き換える。
  def splice(node, types)
    text = node.slice.b.dup
    base = node.location.start_offset
    node.compact_child_nodes.sort_by { |child| -child.location.start_offset }.each do |child|
      replaced = expr(child, types)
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
