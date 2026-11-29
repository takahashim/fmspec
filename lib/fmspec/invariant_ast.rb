# frozen_string_literal: true

require "prism"

module Fmspec
  # `invariant_ast` のブロックを、Prism の構文木から IR の式へ変換する（docs/plans/invariant_ast.md）。
  #
  # ブロックは実行しない。式の意味は対応する IR 演算で決まり、構文や型の誤りはモデルを作る時点で
  # BuildError として報告する。Ruby のヘルパーを呼び出す副作用も起きない。
  # 受け付ける構文と型は、次のとおりである。
  #
  # | 構文 | IR | 型の条件 |
  # |---|---|---|
  # | 整数リテラル、true、false | int、bool | 整数は符号付き64ビットの範囲内 |
  # | s.name | var または const | 宣言の型 |
  # | capture: で渡したローカル変数 | int、bool、enum | 取り込んだ値。Enum のラベルは比較の中で解決 |
  # | 比較に使うシンボルリテラル | enum | もう一方の式から決まる Enum 型 |
  # | (式) | 内側の式 | 内側と同じ |
  # | +、-、*、/、% の二項演算 | add、sub、mul、div、mod | Int × Int → Int |
  # | <、<=、>、>= | lt、le、gt、ge | Int × Int → Bool |
  # | a == b、a != b、a.eq(b)、a.ne(b) | eq、ne | Int 同士、Bool 同士、同じ Enum 型同士 → Bool |
  # | a && b、a \|\| b、!a | all、any、not | オペランドは Bool、結果も Bool |
  # | ite(c, a, b) | ite | c は Bool、枝は同じ型 |
  module InvariantAst
    # Enum のラベル。比較（==、!=、eq、ne）の片側の式が持つ Enum 型から解決するまでの保留。
    Label = Struct.new(:label)

    BINARY = { :+ => "add", :- => "sub", :* => "mul", :/ => "div", :% => "mod" }.freeze
    ORDERING = { :< => "lt", :<= => "le", :> => "gt", :>= => "ge" }.freeze
    EQUALITY = { :== => "eq", :!= => "ne", :eq => "eq", :ne => "ne" }.freeze

    @parsed = {}

    module_function

    # `Builder#invariant_ast` から呼ぶ。ブロックの本体を Bool の IR 式ノードに変換する。
    # `location` は invariant_ast の呼び出し位置である。
    def convert(builder, name, block, capture, location)
      file, block_node = locate(name, block, location)
      Converter.new(builder, name, file, block_node, capture).convert
    end

    # 宣言の呼び出し位置と `Proc#source_location` から、invariant_ast の呼び出しと、
    # それに直接付いたブロックを一意に特定する。名前はシンボルリテラルで書く。
    def locate(name, block, location)
      block_file, block_line = block.source_location
      unless block_file && File.file?(block_file)
        raise BuildError, "不変条件 #{name}: ブロックのソースを読めません（#{block_file.inspect}）。" \
                          "invariant_ast のブロックは、呼び出しに直接付けます"
      end

      file = location&.path
      line = location&.lineno
      unless file && line && File.file?(file) && File.expand_path(file) == File.expand_path(block_file)
        raise BuildError, "不変条件 #{name}: 宣言の位置（#{file.inspect}:#{line}）とブロックのソース" \
                          "（#{block_file.inspect}:#{block_line}）が一致しません。" \
                          "invariant_ast は Fmspec.define の中で、ブロックを直接付けて呼びます"
      end

      calls = calls_at(parse(file, name, line), line)
      attached = calls.select { |call| call.block.is_a?(Prism::BlockNode) && call.block.location.start_line == block_line }
      found = attached.select { |call| literal_name(call) == name.to_sym }
      return [file, found.first.block] if found.length == 1

      where = "不変条件 #{name}: #{file}:#{line}"
      raise BuildError, "#{where}: 宣言の候補が複数あり、呼び出しを一意に特定できません" if found.length > 1
      raise BuildError, "#{where}: 不変条件の名前はシンボルリテラルで書きます（#{name.inspect} を渡しています）" if attached.any?
      if calls.any? { |call| call.block.is_a?(Prism::BlockArgumentNode) ||
                           call.arguments&.arguments&.any? { |argument| argument.is_a?(Prism::BlockArgumentNode) } }
        raise BuildError, "#{where}: ブロックは invariant_ast に直接付けます。別に作った Proc を &block で渡すことはできません"
      end
      if calls.any?
        raise BuildError, "#{where}: 呼び出しに直接付いたブロックが見つかりません" \
                          "（Proc は #{block_file}:#{block_line} から始まります）"
      end

      raise BuildError, "#{where}: invariant_ast の呼び出しが見つかりません。" \
                        "ブロックは呼び出しに直接付けます（別に作った Proc を &block で渡すことはできません）"
    end

    # 呼び出しの第1引数がシンボルリテラルなら、その名前を返す。
    def literal_name(call)
      argument = call.arguments&.arguments&.first
      argument.unescaped.to_sym if argument.is_a?(Prism::SymbolNode)
    end

    # 呼び出し行から始まる invariant_ast の呼び出し。
    def calls_at(ast, line)
      found = []
      walk(ast) do |node|
        found << node if node.is_a?(Prism::CallNode) && node.name == :invariant_ast && node.location.start_line == line
      end
      found
    end

    # ファイルの構文木。読み込み時と変換時でソースが同じことを前提に、mtime ごとにキャッシュする。
    def parse(file, name, line)
      mtime = File.mtime(file)
      cached = @parsed[file]
      return cached[1] if cached && cached[0] == mtime

      result = begin
        Prism.parse_file(file)
      rescue SystemCallError, IOError => e
        raise BuildError, "不変条件 #{name}: #{file}:#{line}: ソースを読めません: #{e.message}"
      end
      unless result.errors.empty?
        where = result.errors.first.location
        raise BuildError, "不変条件 #{name}: #{file}:#{where&.start_line || line}: 構文解析に失敗しました: #{result.errors.first.message}"
      end

      @parsed[file] = [mtime, result.value]
      result.value
    end

    def walk(node, &visit)
      return unless node

      yield node
      node.compact_child_nodes.each { |child| walk(child, &visit) }
    end

    # 構文木を式へ変換する。表にないノードや呼び出しは、その場で拒否する。
    class Converter
      def initialize(builder, name, file, block_node, capture)
        @builder = builder
        @name = name
        @file = file
        @block = block_node
        @capture = capture
        @parameter = nil
        @locals = {}
        # 変換エラーは、不変条件名、ファイル、行・列と理由で報告する。付いた位置で一度だけ修飾する。
        @head = "不変条件 #{name}: #{file}:"
      end

      def convert
        parameter!
        captures!
        expr = as_expr(single_expression)
        wrap(@block) { expr.expect(:bool, "invariant_ast の本体") }.node
      end

      private

      def parameter!
        parameters = @block.parameters
        locals = parameters.locals if parameters.is_a?(Prism::BlockParametersNode)
        parameters = parameters.parameters if parameters.is_a?(Prism::BlockParametersNode)
        valid = parameters.is_a?(Prism::ParametersNode) && locals.to_a.empty? &&
                parameters.requireds.length == 1 && parameters.requireds.first.is_a?(Prism::RequiredParameterNode) &&
                parameters.optionals.empty? && parameters.rest.nil? && parameters.posts.empty? &&
                parameters.keywords.empty? && parameters.keyword_rest.nil? && parameters.block.nil?
        reject!(@block, "ブロックは |s| のように、通常の位置引数を1つだけ受け取ります") unless valid

        @parameter = parameters.requireds.first.name
      end

      def captures!
        reject!(@block, "capture: は名前から値への Hash にします: #{@capture.inspect}") unless @capture.is_a?(Hash)

        @capture.each do |key, value|
          reject!(@block, "capture: のキーは Symbol で書きます: #{key.inspect}") unless key.is_a?(Symbol)
          if key == @parameter
            reject!(@block, "capture: のキー #{key.inspect} はブロックの引数名と同じにはできません")
          end

          @locals[key] =
            case value
            when Integer
              unless value.between?(I64_MIN, I64_MAX)
                reject!(@block, "capture: の #{key.inspect} が符号付き64ビット整数に収まりません: #{value}")
              end

              Expr.lift(value)
            when true, false then Expr.lift(value)
            when Symbol then Label.new(value)
            else
              reject!(@block, "capture: の #{key.inspect} は整数、真偽値、または Enum のラベルの Symbol にします: #{value.inspect}")
            end
        end
      end

      def single_expression
        body = @block.body
        return body if body && !body.is_a?(Prism::StatementsNode)

        statements = body ? body.body : []
        return statements.first if statements.length == 1

        reject!(@block, "ブロックの本体は式1つにします（文が #{statements.length} 個あります）")
      end

      # 式を変換する。`labels:` が真のときだけ、シンボルリテラルと取り込んだラベルを Label として返せる。
      def expression(node, labels: false)
        wrap(node) do
          case node
          when Prism::IntegerNode then Expr.lift(node.value)
          when Prism::TrueNode then Expr.lift(true)
          when Prism::FalseNode then Expr.lift(false)
          when Prism::SymbolNode
            labels ? Label.new(node.unescaped.to_sym) : reject!(node, "Enum のラベルは ==、!=、eq、ne の比較の中で使います")
          when Prism::LocalVariableReadNode then local(node, labels)
          when Prism::ParenthesesNode then parentheses(node, labels)
          when Prism::AndNode then logical(node, "all", "&&")
          when Prism::OrNode then logical(node, "any", "||")
          when Prism::CallNode then call(node, labels)
          else reject!(node, SYNTAX[node.class] || "invariant_ast の式に使えない構文です（#{node.class.name}）")
          end
        end
      end

      def local(node, labels)
        if node.name == @parameter
          reject!(node, "#{@parameter.inspect} は記号的な状態です。#{@parameter}.名前 で状態変数と定数を参照します")
        end

        value = @locals.fetch(node.name) do
          reject!(node, "取り込んでいないローカル変数です: #{node.name}。capture: に { #{node.name}: 値 } を渡します")
        end
        return value unless value.is_a?(Label)

        labels ? value : reject!(node, "取り込んだ Enum のラベル #{value.label.inspect} は ==、!=、eq、ne の比較の中で使います")
      end

      def parentheses(node, labels)
        body = node.body
        return expression(body, labels: labels) if body && !body.is_a?(Prism::StatementsNode)

        statements = body ? body.body : []
        return expression(statements.first, labels: labels) if statements.length == 1

        reject!(node, "括弧の中は式1つにします")
      end

      def logical(node, op, operator)
        unless node.operator == operator
          reject!(node, "#{node.operator} は使えません。#{operator} を使います")
        end

        Expr.binary(op, as_expr(node.left), as_expr(node.right), :bool, :bool)
      end

      def call(node, labels)
        reject!(node, "safe navigation（&.）は使えません") if node.safe_navigation?

        if state_receiver?(node.receiver) && no_arguments?(node) && node.block.nil?
          return @builder.invariant_ast_reference(node.name)
        end

        case node.name
        when :!
          return negation(node)
        when :==, :!=, :eq, :ne
          return equality(node)
        when :ite
          return conditional(node) if node.receiver.nil?
        end
        if node.receiver && (BINARY.key?(node.name) || ORDERING.key?(node.name))
          return binary(node)
        end
        if state_receiver?(node.receiver)
          reject!(node, "状態の参照 #{node.name.inspect} には引数もブロックも渡せません")
        end

        reject_call(node)
      end

      def negation(node)
        unless node.receiver && no_arguments?(node) && node.message_loc&.slice == "!"
          reject!(node, "not は使えません。! を使います")
        end

        as_expr(node.receiver).not_
      end

      def equality(node)
        left = expression(node.receiver, labels: true)
        right = expression(arguments(node, 1).first, labels: true)
        left, right = resolve_labels(node, left, right)
        unless Types.scalar?(left.kind) && Types.scalar?(right.kind)
          reject!(node, "比較は int、bool、同じ Enum 型どうしに限ります（#{Types.kind_name(left.kind)} と #{Types.kind_name(right.kind)}）")
        end
        unless left.kind == right.kind
          raise BuildError, "#{node.name}: 同じ型の式どうしを比べます（#{Types.kind_name(left.kind)} と #{Types.kind_name(right.kind)}）"
        end

        EQUALITY.fetch(node.name) == "eq" ? left.eq(right) : left.ne(right)
      end

      # Enum のラベルを、比較の相手の式が持つ Enum 型から解決する。
      def resolve_labels(node, left, right)
        return [left, right] unless left.is_a?(Label) || right.is_a?(Label)

        if left.is_a?(Label) && right.is_a?(Label)
          reject!(node, "比較の両側がシンボルリテラルでは、Enum の型が決まりません")
        elsif left.is_a?(Label)
          reject!(node, "シンボル #{left.label.inspect} は Enum の式と比べます（#{Types.kind_name(right.kind)} の式です）") unless right.kind.is_a?(Types::Enum)

          [right.kind[left.label], right]
        else
          reject!(node, "シンボル #{right.label.inspect} は Enum の式と比べます（#{Types.kind_name(left.kind)} の式です）") unless left.kind.is_a?(Types::Enum)

          [left, left.kind[right.label]]
        end
      end

      def binary(node)
        left = as_expr(node.receiver)
        right = as_expr(arguments(node, 1).first)
        if BINARY.key?(node.name)
          Expr.binary(BINARY.fetch(node.name), left, right, :int, :int)
        else
          Expr.binary(ORDERING.fetch(node.name), left, right, :int, :bool)
        end
      end

      def conditional(node)
        condition, on_true, on_false = arguments(node, 3)
        c = as_expr(condition).expect(:bool, "ite の条件")
        a = as_expr(on_true)
        b = as_expr(on_false)
        unless Types.scalar?(a.kind) && Types.scalar?(b.kind)
          reject!(node, "ite の枝は int、bool、Enum の式に限ります（#{Types.kind_name(a.kind)} と #{Types.kind_name(b.kind)}）")
        end
        unless a.kind == b.kind
          raise BuildError, "ite: 2つの枝は同じ型にします（#{Types.kind_name(a.kind)} と #{Types.kind_name(b.kind)}）"
        end

        Expr.new({ "ite" => [c.node, a.node, b.node] }, a.kind)
      end

      # Label を残さない式。
      def as_expr(node)
        value = expression(node)
        return value if value.is_a?(Expr)

        reject!(node, "Enum のラベル #{value.label.inspect} は ==、!=、eq、ne の比較の中で使います")
      end

      def arguments(node, count)
        list = node.arguments&.arguments || []
        if list.length != count || list.any? { |argument| argument.is_a?(Prism::KeywordHashNode) } || node.block
          reject!(node, "#{node.name.inspect} には位置引数を#{count}個渡し、ブロックを付けません")
        end

        list
      end

      def no_arguments?(node)
        (node.arguments&.arguments || []).empty? && node.block.nil?
      end

      def state_receiver?(node)
        node.is_a?(Prism::LocalVariableReadNode) && node.name == @parameter
      end

      def reject_call(node)
        if node.receiver
          reject!(node, "メソッド呼び出し .#{node.name} は使えません。" \
                        "invariant_ast では、整数の演算（+ - * / %）、比較（< <= > >=）、==、!=、eq、ne、&&、||、!、ite が使えます")
        else
          reject!(node, "呼び出し #{node.name}(...) は使えません。" \
                        "invariant_ast では、整数の演算（+ - * / %）、比較（< <= > >=）、==、!=、eq、ne、&&、||、!、ite が使えます")
        end
      end

      # 使えない構文の説明。誤りやすいものだけを並べる。
      SYNTAX = {
        Prism::IfNode => "if と条件演算子は使えません。条件式は ite(条件, 真の値, 偽の値) で書きます",
        Prism::UnlessNode => "unless は使えません。条件式は ite で書きます",
        Prism::CaseNode => "case は使えません。条件式は ite で書きます",
        Prism::CaseMatchNode => "case/in は使えません。条件式は ite で書きます",
        Prism::WhileNode => "while は使えません",
        Prism::UntilNode => "until は使えません",
        Prism::ForNode => "for は使えません",
        Prism::LocalVariableWriteNode => "代入は使えません",
        Prism::StringNode => "文字列は使えません。invariant_ast の式は Int、Bool、Enum に限ります",
        Prism::FloatNode => "少数は使えません。invariant_ast の式は Int、Bool、Enum に限ります",
        Prism::NilNode => "nil は使えません。invariant_ast の式は Int、Bool、Enum に限ります",
        Prism::ArrayNode => "配列は使えません。invariant_ast の式は Int、Bool、Enum に限ります",
        Prism::HashNode => "Hash は使えません。invariant_ast の式は Int、Bool、Enum に限ります",
        Prism::RangeNode => "Range は使えません。invariant_ast の式は Int、Bool、Enum に限ります",
        Prism::ConstantReadNode => "Ruby の定数は参照できません",
        Prism::LambdaNode => "入れ子のブロックは使えません",
        Prism::SplatNode => "引数展開は使えません",
        Prism::SelfNode => "self は使えません"
      }.freeze

      def wrap(node)
        yield
      rescue BuildError => e
        raise if e.message.start_with?(@head)

        raise BuildError, decorate(node, e.message)
      end

      def reject!(node, message)
        raise BuildError, decorate(node, message)
      end

      def decorate(node, message)
        location = node&.location || @block.location
        "#{@head}#{location.start_line}:#{location.start_column + 1}: #{message}"
      end
    end
  end
end
