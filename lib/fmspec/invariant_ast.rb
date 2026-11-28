# frozen_string_literal: true

require "prism"

module Fmspec
  # Prism の構文木を IR の式に変換する。ブロックは実行せず、許可した構文だけを読む。
  module InvariantAST
    Label = Struct.new(:value, :node)

    # 1つの Fmspec.define が読んだソースを固定する。Model#with では同じ AST の入力を使う。
    class Sources
      def initialize
        @sources = {}
      end

      # 外側の定義ブロックが読めるファイルは、定義時点の内容を取っておく。
      # 読めないファイルは、invariant_ast を使ったときに改めてエラーにする。
      def snapshot(file)
        return unless file && File.file?(file) && File.readable?(file)

        path = File.expand_path(file)
        @sources[path] ||= File.binread(file)
      rescue SystemCallError, IOError
        nil
      end

      def parse(file, line, what)
        path = File.expand_path(file)
        source = @sources[path] ||= File.binread(file)
        InvariantAST.parse(source, file, line, what)
      rescue SystemCallError, IOError => e
        raise BuildError, "#{what}: #{file}:#{line}: ブロックのソースを読めないので、AST に変換できません（#{e.message}）"
      end
    end

    module_function

    def convert(builder:, name:, capture:, block:, location:, sources:, what:)
      unless name.is_a?(Symbol)
        where = location && "#{location.path}:#{location.lineno}"
        raise BuildError, "#{what}: #{where}: 不変条件名はシンボルリテラルで書きます: #{name.inspect}"
      end

      call, body = locate(block, location, name, sources, what)
      file = block.source_location.first
      parameter = block_parameter(body, file, what)
      Compiler.new(builder, parameter, capture, call, file, what).convert(body)
    end

    # 呼び出し行とブロックの開始行を両方使い、直接付いたブロックを1つに特定する。
    # Proc#source_location に列はないため、同じ開始行の複数ブロックと &block 渡しは曖昧として拒否する。
    def locate(block, location, name, sources, what)
      file, line = block.source_location
      where = location ? "#{location.path}:#{location.lineno}" : "#{file}:#{line}"
      unless file && location && File.file?(file) && File.readable?(file)
        raise BuildError, "#{what}: #{where}: ブロックのソースを読めないので、AST に変換できません（#{file.inspect}）"
      end
      unless File.expand_path(file) == File.expand_path(location.path)
        raise BuildError, "#{what}: #{where}: 呼び出しとブロックのソースファイルが異なります（#{location.path} と #{file}）"
      end

      program = sources.parse(file, location.lineno, what)
      calls = []
      walk(program) do |node|
        calls << node if node.is_a?(Prism::CallNode) && node.location.start_line == location.lineno
      end

      if calls.any? { |node| node.name == :invariant_ast && passed_block?(node) }
        raise BuildError, "#{what}: #{where}: &block で渡されたブロックは使えません。invariant_ast に直接ブロックを付けてください"
      end

      # Fmspec.define の直下にある一記述は許可する。それ以外の外側ブロックは、
      # send やエイリアスが実際のブロックを隠すのに使えるため、同じ行では曖昧として拒否する。
      candidates = block_candidates(program, line)
      innermost = candidates.reject do |node, _ancestors, _owner|
        candidates.any? { |other, ancestors, _other_owner| !other.equal?(node) && ancestors.include?(node) }
      end
      outer = candidates - innermost
      if innermost.length > 1 || outer.any? { |_node, _ancestors, owner| !definition_wrapper?(owner) }
        raise BuildError, "#{what}: #{file}:#{line}: 複数のブロックが同じ行で始まります。ブロックを一意に特定できません"
      end

      found = []
      walk(program) do |node|
        next unless node.is_a?(Prism::CallNode) && node.name == :invariant_ast
        next unless node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode)
        next unless node.location.start_line == location.lineno

        body = node.block
        next unless body.is_a?(Prism::BlockNode) && body.location.start_line == line

        arguments = node.arguments&.arguments || []
        first = arguments.first
        next unless first.is_a?(Prism::SymbolNode) && first.value.to_sym == name

        found << [node, body]
      end

      if found.empty?
        raise BuildError, "#{what}: #{where} に invariant_ast(#{name.inspect}) の直接付いたブロックが見つかりません。" \
                          "名前はシンボルリテラルで書き、別に定義した Proc を &block で渡さないでください"
      end
      if found.length > 1
        raise BuildError, "#{what}: #{where} に invariant_ast(#{name.inspect}) の候補が複数あります。ブロックを一意に特定できません"
      end

      found.first
    end

    def block_candidates(node, line, owner = nil, ancestors = [])
      return [] unless node

      if (node.is_a?(Prism::BlockNode) || node.is_a?(Prism::LambdaNode)) && node.location.start_line == line
        ancestors = ancestors + [node]
        found = [[node, ancestors, owner]]
      else
        found = []
      end
      child_owner = node.is_a?(Prism::CallNode) ? node : owner
      node.compact_child_nodes.each do |child|
        (child.is_a?(Array) ? child : [child]).each do |item|
          found.concat(block_candidates(item, line, child_owner, ancestors))
        end
      end
      found
    end

    def definition_wrapper?(owner)
      return false unless owner.is_a?(Prism::CallNode) && owner.name == :define

      receiver = owner.receiver
      receiver&.location&.slice == "Fmspec" || receiver&.location&.slice == "::Fmspec"
    end

    def passed_block?(node)
      arguments = node.arguments&.arguments || []
      node.block.is_a?(Prism::BlockArgumentNode) ||
        arguments.any? { |argument| argument.is_a?(Prism::BlockArgumentNode) || argument.is_a?(Prism::ForwardingArgumentsNode) }
    end

    def parse(source, file, line, what)
      result = Prism.parse(source)
      unless result.errors.empty?
        error = result.errors.first
        position = error.location
        suffix = position ? "#{position.start_line}:#{position.start_column + 1}: " : ""
        raise BuildError, "#{what}: #{file}:#{line}: 構文解析に失敗しました。#{suffix}#{error.message}"
      end

      result.value
    end

    def block_parameter(block, file, what)
      parameters = block.parameters
      parameters = parameters.parameters if parameters.is_a?(Prism::BlockParametersNode)
      unless parameters.is_a?(Prism::ParametersNode)
        return fail_parameter(block, file, what)
      end

      required = parameters.requireds
      valid = required.length == 1 && required.first.is_a?(Prism::RequiredParameterNode) &&
              parameters.optionals.empty? && parameters.rest.nil? && parameters.posts.empty? &&
              parameters.keywords.empty? && parameters.keyword_rest.nil? && parameters.block.nil?
      return required.first.name if valid

      fail_parameter(block, file, what)
    end

    def fail_parameter(block, file, what)
      raise BuildError, "#{what}: #{file}:#{block.location.start_line}:#{block.location.start_column + 1}: " \
                        "ブロックは通常の位置引数を1つ受け取ります（例: |s|）"
    end

    def walk(node, &visit)
      return unless node

      visit.call(node)
      node.compact_child_nodes.each do |child|
        (child.is_a?(Array) ? child : [child]).each { |item| walk(item, &visit) }
      end
    end

    # ブロックの AST と、実行時に渡された capture: の値だけを使って式を組み立てる。
    class Compiler
      include Functions

      BINARY = { :+ => "add", :- => "sub", :* => "mul", :/ => "div", :% => "mod",
                 :< => "lt", :<= => "le", :> => "gt", :>= => "ge" }.freeze
      COMPARISONS = %i[< <= > >=].freeze
      EXPANSIONS = [Prism::SplatNode, Prism::BlockArgumentNode, Prism::ForwardingArgumentsNode,
                    Prism::KeywordHashNode].freeze

      def initialize(builder, parameter, capture, call, file, what)
        @builder = builder
        @parameter = parameter
        @call = call
        @file = file
        @what = what
        @captures = capture_values(capture)
      end

      def convert(block)
        statements = block.body
        statements = statements.body if statements.is_a?(Prism::StatementsNode)
        unless statements.is_a?(Array) && statements.length == 1
          count = statements.is_a?(Array) ? statements.length : 0
          raise BuildError, "#{@what}: #{location(block)}: ブロックの本体は式1つにしてください（#{count} 文です）"
        end

        expression = typed(convert_node(statements.first), statements.first)
        checked(statements.first) { expression.expect(:bool, @what) }
      end

      private

      def capture_values(capture)
        unless capture.is_a?(Hash)
          fail_at(@call, "capture: は Symbol をキーにした Hash で渡します: #{capture.inspect}")
        end

        capture.each_with_object({}) do |(name, value), values|
          unless name.is_a?(Symbol)
            fail_at(@call, "capture: のキーは Symbol で渡します: #{name.inspect}")
          end
          if name == @parameter
            fail_at(@call, "capture: のキー #{name.inspect} はブロックの仮引数名と同じにできません")
          end

          values[name] = case value
                         when Integer then checked(@call) { Expr.lift(value) }
                         when true, false then checked(@call) { Expr.lift(value) }
                         when Symbol
                           unless @builder.declared_enums.any? { |type| type.labels.include?(value) }
                             fail_at(@call, "capture: の Symbol #{value.inspect} は宣言済みの Enum のラベルではありません")
                           end
                           value
                         else fail_at(@call, "capture: の値は符号付き64ビット整数、真偽値、Enum のラベルを表す Symbol に限ります: #{value.inspect}")
                         end
        end
      end

      def convert_node(node)
        case node
        when Prism::IntegerNode then checked(node) { Expr.lift(node.value) }
        when Prism::TrueNode then Expr.lift(true)
        when Prism::FalseNode then Expr.lift(false)
        when Prism::SymbolNode then Label.new(node.value.to_sym, node)
        when Prism::LocalVariableReadNode then local_variable(node)
        when Prism::ParenthesesNode then parentheses(node)
        when Prism::AndNode then logical(node, "&&")
        when Prism::OrNode then logical(node, "||")
        when Prism::CallNode then call(node)
        else unsupported(node)
        end
      end

      def parentheses(node)
        body = node.body
        body = body.body if body.is_a?(Prism::StatementsNode)
        unless body.is_a?(Array) && body.length == 1
          fail_at(node, "括弧の中は式1つにしてください")
        end

        convert_node(body.first)
      end

      def logical(node, operator)
        unless node.operator_loc&.slice == operator
          fail_at(node, "#{node.operator_loc&.slice} は使えません。#{operator} を使ってください")
        end

        left = typed(convert_node(node.left), node.left)
        right = typed(convert_node(node.right), node.right)
        checked(node) { operator == "&&" ? left & right : left | right }
      end

      def call(node)
        if node.safe_navigation?
          fail_at(node, "安全航行演算子 &. は使えません")
        end

        name = node.name
        captured = captured_reference(node)
        return captured unless captured.nil?

        reference = state_reference(node)
        return checked(node) { @builder.ast_reference(reference) } if reference

        if name == :ite && bare_receiver?(node)
          arguments(node, 3, "ite")
          condition = typed(convert_node(node.arguments.arguments[0]), node.arguments.arguments[0])
          on_true = typed(convert_node(node.arguments.arguments[1]), node.arguments.arguments[1])
          on_false = typed(convert_node(node.arguments.arguments[2]), node.arguments.arguments[2])
          return checked(node) { ite(condition, on_true, on_false) }
        end

        if %i[eq ne].include?(name) && node.receiver
          arguments(node, 1, name.to_s)
          return equality(node, name, node.receiver, node.arguments.arguments.first)
        end

        if %i[== !=].include?(name) && node.receiver
          operator_syntax!(node, name)
          arguments(node, 1, name.to_s)
          operation = name == :== ? :eq : :ne
          return equality(node, operation, node.receiver, node.arguments.arguments.first)
        end

        if BINARY.key?(name) && node.receiver
          operator_syntax!(node, name)
          arguments(node, 1, name)
          left = typed(convert_node(node.receiver), node.receiver)
          right = typed(convert_node(node.arguments.arguments.first), node.arguments.arguments.first)
          result = COMPARISONS.include?(name) ? :bool : :int
          return checked(node) { Expr.binary(BINARY.fetch(name), left, right, :int, result) }
        end

        if name == :! && node.receiver
          arguments(node, 0, "!")
          fail_at(node, "not は使えません。! を使ってください") unless node.location.slice.start_with?("!")

          operand = typed(convert_node(node.receiver), node.receiver)
          return checked(node) { operand.not_ }
        end

        unsupported(node)
      end

      def equality(node, operation, left_node, right_node)
        left = convert_node(left_node)
        right = convert_node(right_node)
        left_label = left.is_a?(Label)
        right_label = right.is_a?(Label)
        if left_label && right_label
          fail_at(node, "2つの Enum のラベルだけでは比較の型が決まりません")
        end

        if left_label || right_label
          label = left_label ? left : right
          other = left_label ? right : left
          other = typed(other, left_label ? right_node : left_node)
          unless other.kind.is_a?(Types::Enum)
            fail_at(label.node, "Enum のラベル #{label.value.inspect} は #{Types.kind_name(other.kind)} の式とは比較できません")
          end

          literal = checked(label.node) { other.kind[label.value] }
          left = literal if left_label
          right = literal if right_label
        else
          left = typed(left, left_node)
          right = typed(right, right_node)
          unless scalar?(left.kind) && scalar?(right.kind)
            fail_at(node, "比較できるのは Int、Bool、同じ Enum 型の式どうしです")
          end
        end

        checked(node) { operation == :eq ? left.eq(right) : left.ne(right) }
      end

      def state_reference(node)
        return unless node.receiver && node.call_operator_loc&.slice == "."
        return unless (node.arguments&.arguments || []).empty? && node.block.nil?

        receiver = unparenthesized(node.receiver)
        return unless receiver.is_a?(Prism::LocalVariableReadNode) && receiver.name == @parameter

        node.name
      end

      def unparenthesized(node)
        while node.is_a?(Prism::ParenthesesNode)
          body = node.body
          body = body.body if body.is_a?(Prism::StatementsNode)
          return unless body.is_a?(Array) && body.length == 1

          node = body.first
        end
        node
      end

      def captured_reference(node)
        return unless @captures.key?(node.name) && node.receiver.nil?
        return unless (node.arguments&.arguments || []).empty? && node.block.nil?

        captured_value(node.name, node)
      end

      def local_variable(node)
        return captured_value(node.name, node) if @captures.key?(node.name)

        if node.name == @parameter
          fail_at(node, "状態の仮引数 #{node.name} はそのままの式には使えません。#{node.name}.名前 と書いてください")
        end

        fail_at(node, "取り込んでいないローカル変数です: #{node.name}（capture: で渡してください）")
      end

      def captured_value(name, node)
        value = @captures.fetch(name)
        value.is_a?(Symbol) ? Label.new(value, node) : value
      end

      def typed(value, node)
        return value if value.is_a?(Expr)
        return Label.new(value, node) if value.is_a?(Symbol)

        fail_at(node, "Enum のラベル #{value.value.inspect} は比較の中でだけ使えます")
      end

      def scalar?(kind) = kind == :int || kind == :bool || kind.is_a?(Types::Enum)

      def bare_receiver?(node) = node.receiver.nil?

      def operator_syntax!(node, name)
        return if node.call_operator_loc.nil?

        fail_at(node, "#{name} は演算子構文で書いてください（例: a #{name} b）")
      end

      def arguments(node, count, operation)
        if node.block
          fail_at(node, "#{operation} にはブロックを渡せません")
        end

        arguments = node.arguments&.arguments || []
        if arguments.any? { |argument| EXPANSIONS.any? { |klass| argument.is_a?(klass) } }
          fail_at(node, "引数展開とキーワード引数は使えません")
        end
        return arguments if arguments.length == count

        fail_at(node, "#{operation} は引数を#{count}個受け取ります（#{arguments.length}個です）")
      end

      def unsupported(node)
        message = case node
                  when Prism::LocalVariableWriteNode, Prism::InstanceVariableWriteNode, Prism::ConstantWriteNode,
                       Prism::GlobalVariableWriteNode, Prism::ClassVariableWriteNode
                    "代入は使えません"
                  when Prism::ConstantReadNode, Prism::ConstantPathNode
                    "Ruby の定数参照は使えません。状態と定数は #{@parameter}.名前 と書いてください"
                  when Prism::IfNode, Prism::UnlessNode
                    "if と unless は使えません。ite(条件, 真の値, 偽の値) を使ってください"
                  when Prism::CallNode
                    "メソッド呼び出し #{node.name} は使えません"
                  else
                    "未対応の構文です: #{node.class}"
                  end
        fail_at(node, message)
      end

      def checked(node)
        yield
      rescue BuildError => e
        fail_at(node, e.message)
      end

      def fail_at(node, message)
        raise BuildError, "#{@what}: #{location(node)}: #{message}"
      end

      def location(node)
        "#{@file}:#{node.location.start_line}:#{node.location.start_column + 1}"
      end
    end
  end
end
