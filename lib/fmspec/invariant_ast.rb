# frozen_string_literal: true

require "prism"

module Fmspec
  # `invariant_ast` のブロックを、Prism の構文木から IR の式へ変換する（docs/plans/invariant_ast.md）。
  #
  # ブロックは実行しない。式の意味は対応する IR 演算で決まり、表にない構文はモデルを作る時点で
  # BuildError になる。Ruby のヘルパーを呼び出す副作用も起きない。
  #
  # 処理は2つに分かれる。Locator は、宣言に実際に渡されたブロックの構文木を、ソースの写しの中で特定する。
  # Compiler は、その構文木と、状態変数と定数の宣言だけから式を作る。ファイルと Proc を扱うのは Locator だけである。
  module InvariantAST
    # Fmspec.define が読んだソースの写し。`Model#with` と `Model#sweep` による再構築も、同じ写しから変換する。
    # ディスクの現在の内容は読み直さない。
    class Snapshot
      attr_reader :path

      # 定義ブロックのあるファイルを読む。読めなければ nil（invariant_ast を使ったときにエラーにする）。
      def self.take(file)
        return unless file && File.file?(file) && File.readable?(file)

        new(File.expand_path(file), File.binread(file))
      rescue SystemCallError, IOError
        nil
      end

      def initialize(path, source)
        @path = path
        @source = source
      end

      # 写しの構文木。最初に使うときに一度だけ解析する。
      def program
        @result ||= Prism.parse(@source)
        error = @result.errors.first
        return @result.value unless error

        position = error.location
        raise BuildError, "#{@path}:#{position.start_line}:#{position.start_column + 1}: " \
                          "構文解析に失敗しました。#{error.message}"
      end
    end

    module_function

    # `Builder#invariant_ast` から呼ぶ。ブロックの本体を Bool の式に変換する。
    # `location` は宣言の呼び出し位置で、エラーの表示にだけ使う。
    def convert(builder:, name:, block:, location:, snapshot:)
      what = "不変条件 #{name}"
      where = location ? "#{location.path}:#{location.lineno}" : block.source_location&.join(":")
      node = Locator.block_node(block, name, snapshot, "#{what}: #{where}")
      Compiler.new(builder, block.source_location.first, what).convert(node)
    end

    # ブロックの特定（docs/plans/invariant_ast.md の「ブロックの特定」）。
    #
    # 行番号だけで探すと、同じ行にある別のブロックを読みうる。そこで、ブロックの範囲（開始と終了の行と列）を
    # 命令列から得て、写しの構文木の BlockNode と完全に一致するものを探す。さらに、その BlockNode を直接持つ
    # 呼び出しが invariant_ast であることを確かめる。別に作った Proc を & で渡した呼び出しや、send、別名、
    # ラッパーのメソッドを経由した呼び出しは、ブロックを直接持つ呼び出しが invariant_ast ではないので拒否される。
    module Locator
      DIRECT = "ブロックは invariant_ast に直接付けます。別に作った Proc を & で渡すことや、" \
               "send、別名、ラッパーのメソッドを経由することはできません"

      module_function

      # 宣言に渡されたブロックの BlockNode を返す。`head` はエラーの先頭に付ける「不変条件名: 位置」。
      def block_node(block, name, snapshot, head)
        raise BuildError, "#{head}: 不変条件の名前はシンボルリテラルで書きます: #{name.inspect}" unless name.is_a?(Symbol)

        file, line = block.source_location
        unless snapshot && file && File.expand_path(file) == snapshot.path
          raise BuildError, "#{head}: ブロックのソースを読めないので、構文木に変換できません（#{file.inspect}）。" \
                            "invariant_ast のブロックは、Fmspec.define のブロックと同じファイルに書きます"
        end

        range = code_range(block)
        raise BuildError, "#{head}: ブロックの範囲を得られません（#{file}:#{line}）。#{DIRECT}" unless range

        program = begin
          snapshot.program
        rescue BuildError => e
          raise BuildError, "#{head}: #{e.message}"
        end
        found = blocks_at(program, range)
        if found.length != 1
          raise BuildError, "#{head}: 読み込んだソースに、#{file}:#{range[0]}:#{range[1] + 1} から始まる" \
                            "同じ範囲のブロックがありません。#{DIRECT}"
        end

        call, node = found.first
        direct!(call, name, head)
        node
      end

      # ブロックの範囲 [開始行, 開始列, 終了行, 終了列]。列はバイト単位で、0 から数える。
      # CRuby の命令列の内部形式から得る。Prism の BlockNode の範囲と一致することを、テストで確かめている。
      def code_range(block)
        return unless defined?(RubyVM::InstructionSequence)

        range = RubyVM::InstructionSequence.of(block)&.to_a&.dig(4, :code_location)
        range if range.is_a?(Array) && range.length == 4 && range.all?(Integer)
      rescue StandardError
        nil
      end

      def range_of(node)
        location = node.location
        [location.start_line, location.start_column, location.end_line, location.end_column]
      end

      # 範囲が一致する BlockNode と、それを直接持つノードの組。
      def blocks_at(node, range, parent = nil, found = [])
        return found unless node

        found << [parent, node] if node.is_a?(Prism::BlockNode) && range_of(node) == range
        node.compact_child_nodes.each { |child| blocks_at(child, range, node, found) }
        found
      end

      # BlockNode を直接持つ呼び出しが、受け手のない invariant_ast(:名前) であること。
      def direct!(call, name, head)
        unless call.is_a?(Prism::CallNode) && call.name == :invariant_ast && call.block.is_a?(Prism::BlockNode)
          through = call.is_a?(Prism::CallNode) ? "（#{call.name} に付いています）" : ""
          raise BuildError, "#{head}: ブロックが invariant_ast に直接付いていません#{through}。#{DIRECT}"
        end
        if call.receiver || call.safe_navigation?
          raise BuildError, "#{head}: invariant_ast は受け手を付けずに呼びます"
        end

        arguments = call.arguments&.arguments || []
        first = arguments.first
        unless arguments.length == 1 && first.is_a?(Prism::SymbolNode) && first.unescaped
          raise BuildError, "#{head}: invariant_ast の引数は、不変条件の名前のシンボルリテラル1つです"
        end
        return if first.unescaped.b == name.to_s.b

        raise BuildError, "#{head}: ソースに書いた名前（:#{first.unescaped}）が、渡された名前（#{name.inspect}）と一致しません"
      end
    end

    # 構文木を式へ変換する。受け付ける構文と型は、次のとおりである。表にないノードや呼び出しは、その場で拒否する。
    #
    # | 構文 | IR | 型の条件 |
    # |---|---|---|
    # | 整数リテラル、true、false | int、bool | 整数は符号付き64ビットの範囲内 |
    # | s.name | 状態変数なら var、定数なら const | 宣言の型。Int、Bool、Enum に限る |
    # | == と != のオペランドに書くシンボルリテラル | enum | もう一方の式から決まる Enum 型 |
    # | (式) | 内側の式 | 内側と同じ |
    # | a + b、a - b、a * b、a / b、a % b | add、sub、mul、div、mod | Int × Int → Int |
    # | a < b、a <= b、a > b、a >= b | lt、le、gt、ge | Int × Int → Bool |
    # | a == b、a != b | eq、ne | Int 同士、Bool 同士、同じ Enum 型同士 → Bool |
    # | a && b、a \|\| b、!a | all、any、not | オペランドは Bool、結果も Bool |
    # | ite(c, a, b) | ite | c は Bool、枝は同じ型 |
    class Compiler
      # Enum のラベル。比較の相手の式が持つ Enum 型から解決するまでの保留。
      Label = Struct.new(:value, :node)

      ARITHMETIC = { :+ => "add", :- => "sub", :* => "mul", :/ => "div", :% => "mod" }.freeze
      ORDERING = { :< => "lt", :<= => "le", :> => "gt", :>= => "ge" }.freeze
      EQUALITY = { :== => "eq", :!= => "ne" }.freeze
      # 1つの演算には書き方を1つだけ与える。トレーシング版の書き方は、代わりの書き方を案内して拒否する。
      TRACING = { eq: "==", ne: "!=", not_: "!" }.freeze
      SYNTAX = {
        Prism::IfNode => "if と条件演算子は使えません。ite(条件, 真の値, 偽の値) を使います",
        Prism::UnlessNode => "unless は使えません。ite(条件, 真の値, 偽の値) を使います",
        Prism::CaseNode => "case は使えません。ite(条件, 真の値, 偽の値) を使います",
        Prism::CaseMatchNode => "case/in は使えません。ite(条件, 真の値, 偽の値) を使います",
        Prism::LocalVariableWriteNode => "代入は使えません",
        Prism::InstanceVariableWriteNode => "代入は使えません",
        Prism::GlobalVariableWriteNode => "代入は使えません",
        Prism::ClassVariableWriteNode => "代入は使えません",
        Prism::ConstantWriteNode => "代入は使えません",
        Prism::ConstantReadNode => "Ruby の定数は参照できません。constant で宣言して、名前で参照します",
        Prism::ConstantPathNode => "Ruby の定数は参照できません。constant で宣言して、名前で参照します",
        Prism::LambdaNode => "入れ子のブロックは使えません",
        Prism::SelfNode => "self は使えません"
      }.freeze

      # `file` はエラーの表示にだけ使う。
      def initialize(builder, file, what)
        @builder = builder
        @file = file
        @what = what
      end

      # BlockNode を、Bool の式（IR のノード）に変換する。
      def convert(block)
        @parameter = parameter(block)
        body = block.body
        statements = body.is_a?(Prism::StatementsNode) ? body.body : [body].compact
        unless statements.length == 1
          fail_at(block, "ブロックの本体は式1つにします（文が #{statements.length} 個あります）")
        end

        value = expression(statements.first)
        checked(statements.first) { value.expect(:bool, "invariant_ast の本体") }.node
      end

      private

      def parameter(block)
        parameters = block.parameters
        locals = parameters.is_a?(Prism::BlockParametersNode) ? parameters.locals : []
        parameters = parameters.parameters if parameters.is_a?(Prism::BlockParametersNode)
        valid = parameters.is_a?(Prism::ParametersNode) && locals.empty? &&
                parameters.requireds.length == 1 && parameters.requireds.first.is_a?(Prism::RequiredParameterNode) &&
                parameters.optionals.empty? && parameters.rest.nil? && parameters.posts.empty? &&
                parameters.keywords.empty? && parameters.keyword_rest.nil? && parameters.block.nil?
        fail_at(block, "ブロックは通常の位置引数を1つ受け取ります（例: |s|）") unless valid

        parameters.requireds.first.name
      end

      # Label を残さない式。
      def expression(node)
        value = convert_node(node)
        return value if value.is_a?(Expr)

        fail_at(node, "Enum のラベル #{value.value.inspect} は、== と != のオペランドにだけ書けます")
      end

      # 式か、型が決まる前の Enum のラベル。
      def convert_node(node)
        case node
        when Prism::IntegerNode then checked(node) { Expr.lift(node.value) }
        when Prism::TrueNode then Expr.lift(true)
        when Prism::FalseNode then Expr.lift(false)
        when Prism::SymbolNode then label(node)
        when Prism::ParenthesesNode then parentheses(node)
        when Prism::AndNode then logical(node, "&&")
        when Prism::OrNode then logical(node, "||")
        when Prism::CallNode then call(node)
        when Prism::LocalVariableReadNode then local(node)
        else fail_at(node, SYNTAX[node.class] || "invariant_ast の式に使えない構文です（#{node.class.name.split('::').last}）")
        end
      end

      def label(node)
        fail_at(node, "式を埋め込んだシンボルは使えません") unless node.unescaped

        Label.new(node.unescaped.to_sym, node)
      end

      def local(node)
        if node.name == @parameter
          fail_at(node, "#{node.name} は記号的な状態です。#{node.name}.名前 で状態変数と定数を参照します")
        end

        fail_at(node, "ローカル変数 #{node.name} は参照できません。constant で宣言して、#{@parameter}.名前 で参照します")
      end

      def parentheses(node)
        body = node.body
        statements = body.is_a?(Prism::StatementsNode) ? body.body : [body].compact
        fail_at(node, "括弧の中は式1つにします") unless statements.length == 1

        convert_node(statements.first)
      end

      def logical(node, operator)
        written = node.operator_loc.slice
        fail_at(node, "#{written} は使えません。#{operator} を使います") unless written == operator

        left = operand(node.left, :bool, operator)
        right = operand(node.right, :bool, operator)
        operator == "&&" ? left & right : left | right
      end

      def call(node)
        fail_at(node, "&. は使えません") if node.safe_navigation?

        name = node.name
        return reference(node) if state_reference?(node)
        return conditional(node) if name == :ite && node.receiver.nil?
        return negation(node) if name == :! && node.receiver
        return equality(node) if EQUALITY.key?(name) && node.receiver
        return arithmetic(node) if (ARITHMETIC.key?(name) || ORDERING.key?(name)) && node.receiver

        if TRACING.key?(name) && node.receiver
          fail_at(node, "#{name} は使えません。#{TRACING.fetch(name)} を使います")
        end
        fail_at(node, "状態の参照 #{@parameter}.#{name} には、引数もブロックも付けられません") if state?(node.receiver)

        fail_at(node, "メソッド呼び出し #{name} は使えません。使えるのは、整数の演算（+ - * / %）、" \
                      "比較（< <= > >= == !=）、&&、||、!、ite です")
      end

      def state?(node) = node.is_a?(Prism::LocalVariableReadNode) && node.name == @parameter

      # `s.name` の形。引数もブロックもない。
      def state_reference?(node)
        state?(node.receiver) && node.call_operator_loc&.slice == "." &&
          node.arguments.nil? && node.opening_loc.nil? && node.block.nil?
      end

      def reference(node)
        checked(node) { @builder.ast_reference(node.name) }
      end

      def conditional(node)
        condition, on_true, on_false = arguments(node, 3)
        c = expression(condition)
        a = expression(on_true)
        b = expression(on_false)
        checked(node) { Fmspec.ite(c, a, b) }
      end

      def negation(node)
        fail_at(node, "not は使えません。! を使います") unless node.message_loc&.slice == "!"
        fail_at(node, "! は前置の演算子として書きます（例: !a）") if node.call_operator_loc

        arguments(node, 0)
        operand(node.receiver, :bool, "!").not_
      end

      def equality(node)
        operator!(node)
        left = convert_node(node.receiver)
        right = convert_node(arguments(node, 1).first)
        fail_at(node, "両側が Enum のラベルでは、比べる型が決まりません") if left.is_a?(Label) && right.is_a?(Label)

        left = resolve(left, right) if left.is_a?(Label)
        right = resolve(right, left) if right.is_a?(Label)
        checked(node) { node.name == :== ? left.eq(right) : left.ne(right) }
      end

      # Enum のラベルを、比較の相手の式が持つ Enum 型のリテラルにする。
      def resolve(label, other)
        unless other.kind.is_a?(Types::Enum)
          fail_at(label.node, "Enum のラベル #{label.value.inspect} は、#{Types.kind_name(other.kind)} の式とは比べられません")
        end

        checked(label.node) { other.kind[label.value] }
      end

      def arithmetic(node)
        operator!(node)
        name = node.name
        left = operand(node.receiver, :int, name)
        right = operand(arguments(node, 1).first, :int, name)
        if ARITHMETIC.key?(name)
          Expr.binary(ARITHMETIC.fetch(name), left, right, :int, :int)
        else
          Expr.binary(ORDERING.fetch(name), left, right, :int, :bool)
        end
      end

      # 型を確かめたオペランド。型の誤りは、書いた演算子の名前で、オペランドの位置に報告する。
      def operand(node, kind, operator)
        value = expression(node)
        checked(node) { value.expect(kind, operator.to_s) }
      end

      # 演算子は演算子の構文で書く。`s.n.+(1)` のようなメソッド呼び出しの形は受け付けない。
      def operator!(node)
        return if node.call_operator_loc.nil?

        fail_at(node, "#{node.name} は演算子として書きます（例: a #{node.name} b）")
      end

      def arguments(node, count)
        fail_at(node, "#{node.name} にはブロックを付けられません") if node.block

        list = node.arguments&.arguments || []
        if list.any? { |argument| argument.is_a?(Prism::SplatNode) || argument.is_a?(Prism::KeywordHashNode) }
          fail_at(node, "引数展開とキーワード引数は使えません")
        end
        return list if list.length == count

        fail_at(node, "#{node.name} の引数は#{count}個です（#{list.length}個あります）")
      end

      # 再利用する式の API が返す型エラーに、構文木の位置を添える。
      def checked(node)
        yield
      rescue BuildError => e
        raise if e.message.start_with?("#{@what}: #{@file}:")

        fail_at(node, e.message)
      end

      def fail_at(node, message)
        location = node.location
        raise BuildError, "#{@what}: #{@file}:#{location.start_line}:#{location.start_column + 1}: #{message}"
      end
    end
  end
end
