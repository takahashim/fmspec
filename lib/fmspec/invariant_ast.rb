# frozen_string_literal: true

# 実行中の Ruby に組み込みの Prism と同じ版の prism gem を使う。VM の節点の番号（choose の名前の解決に使う）と、
# 写しの構文木の番号は、同じ版でそろえる。版が違うと番号がずれうるので、新しい版の gem が入っていても、
# 組み込みと同じ版（デフォルト gem）を優先する。見つからないか、別の版を読み込み済みなら、そのまま require する
# （番号が合わなければ、choose が BuildError にする）。
begin
  builtin = Gem::Specification.find_all_by_name("prism").find(&:default_gem?)
  gem "prism", "= #{builtin.version}" if builtin
rescue Gem::LoadError
  nil
end
require "prism"

module Fmspec
  # 式ブロック（`invariant`、`guard` などのブロック）を、Prism の構文木から IR の式へ変換する（git の履歴の docs/plans/invariant_ast.md）。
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

      # 定義ブロックのあるファイルを読む。読めなければ nil（invariant を使ったときにエラーにする）。
      # `anchor` は定義ブロックで、VM の節点の番号と写しの構文木の番号が一致するかを確かめるのに使う（`numbered?`）。
      def self.take(file, anchor: nil)
        return unless file && File.file?(file) && File.readable?(file)

        new(File.expand_path(file), File.binread(file), anchor_misc(anchor))
      rescue SystemCallError, IOError
        nil
      end

      # 定義ブロックの命令列の内部形式の misc（節点の番号と範囲）。CRuby でなければ nil（`numbered?` は偽になる）。
      def self.anchor_misc(anchor)
        return unless anchor && defined?(RubyVM::InstructionSequence)

        RubyVM::InstructionSequence.of(anchor)&.to_a&.dig(4)
      rescue StandardError
        nil
      end

      def initialize(path, source, anchor = nil)
        @path = path
        @source = source
        @anchor = anchor
      end

      # VM が実行時に使う節点の番号（`node_id_for_backtrace_location`）が、写しの構文木の番号と同じ付け方か。
      # VM は Ruby に組み込みの Prism で、写しは prism gem で解析するので、版が違えば番号がずれうる。
      # 定義ブロックの命令列の番号が、写しで同じ位置（行と列）の BlockNode を指すことで確かめる。
      def numbered?
        return @numbered if defined?(@numbered)

        misc = @anchor
        block = misc && misc[:parser] == :prism ? node(misc[:node_id]) : nil
        location = block.is_a?(Prism::BlockNode) ? block.location : nil
        @numbered = !location.nil? &&
                    [location.start_line, location.start_column, location.end_line, location.end_column] == misc[:code_location]
      end

      # 写しの構文木の、番号 `id` の節点。なければ nil。
      def node(id)
        @nodes ||= {}.tap do |nodes|
          stack = [program]
          until stack.empty?
            current = stack.pop
            nodes[current.node_id] = current
            stack.concat(current.compact_child_nodes)
          end
        end
        @nodes[id]
      end

      # 写しの構文木。最初に使うときに一度だけ解析する。
      def program
        @result ||= Prism.parse(@source)
        error = @result.errors.first
        return @result.value unless error

        position = error.location
        raise BuildError, Fmspec::Messages.t(:"invariant_ast.failed_to_parse", path: @path, position: position.start_line, position3: position.start_column + 1, error: error.message)
      end
    end

    module_function

    # 宣言の記録を、中核の検査でIRと照らす。宣言の記録から、その結果（"verified"）への Hash を返す。
    # 対応しない記録や、中核が対応を定めていない構文として扱った記録があれば、内部エラーにする。
    # `instances` はプロセスごとのインスタンスの数の記録、`definitions` は展開した define の定義の射影。
    def verify!(records, ir, instances: [], definitions: [])
      # 詳細化の写像は、写像の式を不変条件として並べた具体モデルのIR（Refinement#check_ast）と照らすので、
      # 不変条件の記録として渡す。
      declarations = records.map { |record| record["kind"] == "map" ? record.merge("kind" => "invariant") : record }
      document = { "declarations" => declarations, "instances" => instances, "definitions" => definitions }
      # 式ブロックを持つ宣言は、fmspec/dsl だけを読み込んだときも、IRを作る前に対応を確かめる。
      Fmspec.require_native(Fmspec::Messages.t(:"invariant_ast.checking_that_the_syntax_trees_of"))
      body = JSON.parse(Fmspec::Native.check_invariant_ast(JSON.generate(document), JSON.generate(ir)))
      raise InternalError, Fmspec::Messages.t(:"invariant_ast.cannot_check_the_invariant_correspondence", body: body['error']) if body.key?("error")

      records.zip(body.fetch("results")).to_h do |record, status|
        key, what = case record["kind"]
                    when "terminal" then [:terminal, Fmspec::Messages.t(:"invariant_ast.terminal_condition")]
                    when "initial" then [:initial, Fmspec::Messages.t(:"invariant_ast.initial_condition")]
                    when "holds", "reachable" then [record["name"], Fmspec::Messages.t(:"invariant_ast.invariant", record: record['name'])]
                    when "trigger", "response" then [[record["kind"].to_sym, record["name"]],
                                                     Fmspec::Messages.t(:"invariant_ast.of_bounded_response", record: record['name'], record3: record['kind'])]
                    when "guard" then [[:guard, record["name"]], Fmspec::Messages.t(:"invariant_ast.guard_of_action", record: record['name'])]
                    when "update" then [[:update, record["name"], record["target"]],
                                        Fmspec::Messages.t(:"invariant_ast.update_of_in_action", record: record['name'], record3: record['target'])]
                    when "output" then [[:output, record["name"]], Fmspec::Messages.t(:"invariant_ast.output_of_action", record: record['name'])]
                    when "goto" then [[:goto, record["name"]], Fmspec::Messages.t(:"invariant_ast.goto_of_action", record: record['name'])]
                    when "domain" then [[:domain, record["name"], record["index"]],
                                        Fmspec::Messages.t(:"invariant_ast.domain_of_parameter_of_action", record: record['name'], record3: record['index'])]
                    when "choice" then [[:choice, record["name"], record["index"]],
                                        Fmspec::Messages.t(:"invariant_ast.domain_of_choice_of_action", record: record['name'], record3: record['index'])]
                    when "contract" then [[:contract, record["name"]], Fmspec::Messages.t(:"invariant_ast.transition_contract", record: record['name'])]
                    when "map" then [record["name"], Fmspec::Messages.t(:"invariant_ast.mapping", record: record['name'])]
                    when "function" then [[:function, record["name"]], Fmspec::Messages.t(:"invariant_ast.recursive_definition", record: record['name'])]
                    else [record.fetch("name"), Fmspec::Messages.t(:"invariant_ast.invariant", record: record['name'])]
                    end
        if status == "mismatch"
          raise InternalError, Fmspec::Messages.t(:"invariant_ast.the_ir_built_from_the_syntax", what: what)
        end
        # 変換器が受け付けた構文は、すべて中核が対応を定めている。対応を定めていない構文として扱われたなら、変換器と
        # 中核の受理文法がずれているので、確かめていない式をモデルに入れずに止める。
        if status == "unsupported"
          raise InternalError, Fmspec::Messages.t(:"invariant_ast.the_core_treated_this_as_a", what: what)
        end

        [key, status]
      end
    end

    # `Builder#invariant`、`Builder#terminal`、`Builder#initially` から呼ぶ。ブロックの本体を Bool の式に変換し、
    # [式, ブロックの射影] を返す。射影は、変換した BlockNode そのものを写したもので、変換と対応の検査
    # （中核の ast_check）に渡す。`location` は宣言の呼び出し位置で、エラーの表示にだけ使う。
    # `method` は、ブロックを直接持つ呼び出しのメソッド名（:invariant、:terminal、:initially、:trigger、
    # :response、:map）。`what` はエラーの表示に使う宣言の説明（省略すれば `method` から決める）。
    # `kind` は式の型で、詳細化の写像では抽象モデルの状態変数の型にする。
    def convert(builder:, name:, block:, location:, snapshot:, method: :invariant, what: nil, kind: :bool)
      what ||= { terminal: Fmspec::Messages.t(:"invariant_ast.terminal_condition"), initially: Fmspec::Messages.t(:"invariant_ast.initial_condition") }.fetch(method, Fmspec::Messages.t(:"invariant_ast.invariant_2", name: name))
      where = location ? "#{location.path}:#{location.lineno}" : block.source_location&.join(":")
      node = Locator.block_node(block, name, snapshot, "#{what}: #{where}", method: method)
      chain = Locator.enclosing_block(snapshot.program, node)
      compiler = Compiler.new(builder, block.source_location.first, what, build_time: BuildTime.new(block, snapshot.program))
      expr = kind == :bool ? compiler.convert(node) : compiler.convert_value(node, kind).node
      [expr, Projection.node(node), compiler.values]
    end

    # `ActionBuilder` の guard、update、returns、accept_if から呼ぶ。操作のブロックの中の式ブロックを
    # `kind` の式（nil なら式から型を決める）に変換し、[式, ブロックの射影, 外側の名前の記録, 構築時の値] を返す。
    # ブロックは引数を取らず、操作のブロックの引数（状態と公開引数）と、内部選択を代入した局所変数を、外側の名前のまま参照する。
    #
    # `method` はブロックを直接持つ呼び出しのメソッド名、`what` はエラーの表示に使う式の説明、`name` は update の
    # 更新先の状態変数の名前。`args` は公開引数の式（位置の順）、`choices` は内部選択の名前から式への Hash で、
    # 呼んだ時点のもの。外側の名前の記録 {"parameters" => [状態, 公開引数...], "choices" => [内部選択の局所変数...]} は、
    # 中核の対応の検査に渡す。
    # `contract` は ensures のときに渡し、{output: 出力の型（なければ nil）} とする。
    #
    # `process` はプロセスのステップの中の式ブロックのときに渡し、{"name", "instance", "locals"} とする。
    # 式ブロックは step のブロックに書き、process のブロックの引数（インスタンスの番号）を整数として参照できる。
    # 外側の名前の記録の "process" に、プロセスの情報とブロックの引数の名前（なければ空）を添える。
    #
    # `lets` は expr で定義した名前から、本体の式の構文木への Hash で、呼んだ時点のもの。式ブロックが expr の
    # 名前を参照すると、その位置で本体の式を変換する。expr のときは、式の代わりに本体の式の構文木を返し、
    # 返す値の最後に定義する名前を添える（ほかは nil）。
    def convert_in_action(builder:, block:, location:, snapshot:, args:, choices:, method:, what:, name: nil, kind: :bool,
                          contract: nil, process: nil, lets: {}, owner: :action)
      where = location ? "#{location.path}:#{location.lineno}" : block.source_location&.join(":")
      head = "#{what}: #{where}"
      node, chain = Locator.block_node(block, name, snapshot, head, method: method, outer: true)
      scope = Locator.action_scope(chain, head, method, owner: owner, step: !process.nil?)
      parameter = scope.delete("process_parameter")
      let_names = scope.delete("lets")
      defined = method == :expr ? Locator.let_name!(chain.last.last, node, head) : nil
      state, *params = scope.fetch("parameters")
      unless params.length == args.length
        raise BuildError, Fmspec::Messages.t(:"invariant_ast.the_block_of_the_action_takes", head: head, args: args.length)
      end

      names = params.map(&:to_sym).zip(args).to_h
      locals = scope.fetch("choices").select { |name| choices.key?(name.to_sym) }
      locals.each { |name| names[name.to_sym] = choices.fetch(name.to_sym) }
      bodies = let_names.map(&:to_sym).select { |name| lets.key?(name) }.to_h { |name| [name, lets.fetch(name)] }
      if process
        names[parameter.to_sym] = Expr.lift(process.fetch("instance")) if parameter
        scope = scope.merge("process" => process.merge("parameter" => parameter.to_s))
      end
      compiler = Compiler.new(builder, block.source_location.first, what, state: state.to_sym, outer: names,
                                                                          contract: contract, lets: bodies,
                                                                          build_time: BuildTime.new(block, snapshot.program))
      value = defined ? compiler.let_body(node) : compiler.convert_value(node, kind)
      [value, Projection.node(node), scope.merge("choices" => locals), compiler.values, defined]
    end

    # `Builder#domain` が返す、動的ドメインのブロックと呼び出し位置。ブロックは、操作を組み立てるときに変換する。
    Domain = Struct.new(:block, :location)

    # 操作のブロックの中の `ActionBuilder#domain` が返す、内部選択のドメインの式とブロックの射影。choose が受け取る。
    ChoiceDomain = Struct.new(:expr, :projection)

    # `ActionBuilder` が domain のブロックを変換する。ブロックは |状態, 前の公開引数...| を受け取る。
    # `args` は前の公開引数の式（位置の順）。[式, ブロックの射影, 構築時の値] を返す。
    def convert_domain(builder:, block:, location:, snapshot:, args:, what:)
      where = location ? "#{location.path}:#{location.lineno}" : block.source_location&.join(":")
      node = Locator.block_node(block, nil, snapshot, "#{what}: #{where}", method: :domain)
      chain = Locator.enclosing_block(snapshot.program, node)
      compiler = Compiler.new(builder, block.source_location.first, what, domain: args,
                                                                          build_time: BuildTime.new(block, snapshot.program))
      value = compiler.convert_value(node, nil)
      [value, Projection.node(node), compiler.values]
    end

    # 構築時の値（git の履歴の docs/plans/action_ast_rewrite.md）。式ブロックを作った時点の Ruby の局所変数を読む。
    #
    # 値はリテラルとして式に埋め込み、宣言の記録に添える。中核は、IRがそのリテラルであることを確かめる。
    # 値そのものが正しいことは、定数の値と同じく、Ruby の側の信頼に残る。読んだ値が、名前を定義した1回の代入の
    # 値であるように、ローカル変数は、それを宣言したスコープ（ブロック、メソッド、ファイル）の文として1回だけ代入した
    # ものか、そのスコープの引数で、ほかに代入していないものだけを読む。代入は、内側のブロックの中のものも数える。
    # 条件や繰り返しの中の代入は、実行されたとは限らない（実行されなければ値は nil になる）ので受け付けない。
    class BuildTime
      # `program` は、式ブロックのあるファイルの構文木。
      def initialize(block, program)
        @binding = block.binding
        @program = program
      end

      # 番号付きのブロックの引数（`_1`）は、ローカル変数として問い合わせると NameError になるので、偽とする。
      def defined?(name)
        @binding.local_variable_defined?(name)
      rescue NameError
        false
      end

      def value(name) = @binding.local_variable_get(name)

      # Ruby の定数 `name` が、式ブロックの位置から参照できるか。名前は Prism の定数の節点の名前である。
      def constant?(name) = @binding.eval("defined?(#{name})") == "constant"

      def constant_value(name) = @binding.eval(name.to_s)

      # ローカル変数を読む節点 `node` について、その値を埋め込めない理由を返す。埋め込めるなら nil。理由は
      # :reassigned（2回以上代入している）、:unassigned（代入がない）、:conditional（代入が実行されたとは限らない）。
      def assignment_problem(node)
        scope = Locator.scopes(@program, node).fetch(-1 - node.depth)
        writes = Locator.writes_in(scope, node.name)
        parameter = Locator.parameter_names(scope).include?(node.name)
        if writes.length + (parameter ? 1 : 0) > 1
          :reassigned
        elsif parameter
          nil
        elsif writes.empty?
          :unassigned
        elsif !writes.first.is_a?(Prism::LocalVariableWriteNode) || !Locator.statement_of?(scope, writes.first)
          :conditional
        end
      end
    end

    # 構築時の値の Hash（名前からリテラルの射影へ）を、宣言の記録の "values" の列にする。
    def value_records(values)
      values.map { |name, value| { "name" => name, "value" => value } }
    end

    # `define` の定義（crates/fmspec-core/src/ir/ast_expand.rs）。`index` は宣言した順の番号で、本体からは
    # それより前の定義だけを呼べる。`body` は本体の式の構文木。`used` は、式ブロックの中で展開したか。
    # `build_time` は定義の位置の構築時の値（[`BuildTime`]）、`values` は本体が読んだ構築時の値（名前からリテラルの
    # 射影へ）で、展開するたびに同じ値を読む。
    Definition = Struct.new(:name, :index, :parameters, :body, :used, :build_time, :values) do
      # 中核に渡す定義の記録 {"name", "parameters", "body", "values"}。本体は、展開したときに変換できたので写せる。
      # 中核は、展開するときに、本体の構築時の値の参照を "values" の値のリテラルにしてから、引数を代入する。
      # 本体の射影は変わらないので一度だけ作る。値の記録は、展開で読んだ値が増えうるので毎回作る。
      def projection
        @body_projection ||= Projection.node(body)
        { "name" => name.to_s, "parameters" => parameters.map(&:to_s), "body" => @body_projection,
          "values" => InvariantAST.value_records(values) }
      end
    end

    # 再帰的な定義（docs/plans/recursive_define.md）。展開せず、IR の関数 `ir` になる。`types` は引数の名前から型へ
    # （定義の引数の順）、`returns` は戻り値の型。`record` は中核に渡す宣言の記録
    # {"kind" => "function", "name", "parameters", "body", "values"} で、`body` は関数のブロック全体の射影
    # {"block": {"parameters", "body": [...]}}（中核は fn_body で、本体の途中の値と `decreases(減少量) { 式 }` を読む）、
    # `values` は本体と減少量が読んだ構築時の値。
    Function = Struct.new(:name, :index, :types, :returns, :ir, :record) do
      def parameters = types.keys
    end

    # `Builder#define` から呼ぶ。ブロックを特定し、引数と本体を確かめて、定義を返す。本体の式は、使う位置で変換する。
    #
    # 本体は閉じている。参照できるのは、定義の引数、本体の中のブロックの引数、`const(:名前)` で書く定数と、
    # 定義の位置の構築時の値（外側のローカル変数と Ruby の定数）だけである。本体の中のブロックの引数は、定義の引数とも、
    # 外側のローカル変数とも重ならない（展開するときに、構築時の値の参照と取り違えないため）。
    def define(builder:, name:, block:, location:, snapshot:, index:)
      where = location ? "#{location.path}:#{location.lineno}" : block.source_location&.join(":")
      what = Fmspec::Messages.t(:"invariant_ast.definition", name: name)
      node = Locator.block_node(block, name, snapshot, "#{what}: #{where}", method: :define)
      fail_at = lambda do |at, message|
        position = at.location
        raise BuildError, "#{what}: #{block.source_location.first}:#{position.start_line}:#{position.start_column + 1}: #{message}"
      end
      if Compiler::FUNCTIONS.key?(name) || name == Compiler::DECREASES
        fail_at.(node, Fmspec::Messages.t(:"invariant_ast.is_the_name_of_an_expression", name: name))
      end
      fail_at.(node, Fmspec::Messages.t(:"invariant_ast.is_a_type_name_so_it", name: name)) if Compiler::TYPE_NAMES.include?(name)
      fail_at.(node, Fmspec::Messages.t(:"invariant_ast.is_already_defined", name: name)) if builder.ast_definition(name)

      parameters = definition_parameters(node) or
        fail_at.(node, Fmspec::Messages.t(:"invariant_ast.the_block_of_a_definition_takes"))
      body = node.body
      statements = body.is_a?(Prism::StatementsNode) ? body.body : [body].compact
      fail_at.(node, Fmspec::Messages.t(:"invariant_ast.the_body_of_a_definition_is", statements: statements.length)) unless statements.length == 1

      build_time = BuildTime.new(block, snapshot.program)
      closed!(statements.first, parameters, parameters, fail_at, build_time: build_time, expanded: true)
      Definition.new(name, index, parameters, statements.first, false, build_time, {})
    end

    # `Builder#define` から、引数の型と戻り値の型を書いた定義について呼ぶ。ブロックを特定し、本体
    # `decreases(減少量) { 式 }`（減少量を省いた定義では式だけ）を変換して、再帰的な定義を返す。`types` は引数の名前から型へ、`returns` は戻り値の型。
    #
    # 本体と減少量は閉じている。参照できるのは、定義の引数、本体の中のブロックの引数、`const(:名前)` で書く定数と、
    # 外側のローカル変数と Ruby の定数の構築時の値だけである。
    # 本体からは、自分自身とそれより前の定義を、減少量からは、それより前の定義だけを呼べる。
    def function(builder:, name:, types:, returns:, block:, location:, snapshot:, index:)
      where = location ? "#{location.path}:#{location.lineno}" : block.source_location&.join(":")
      what = Fmspec::Messages.t(:"invariant_ast.function", name: name)
      node = Locator.block_node(block, name, snapshot, "#{what}: #{where}", method: :function)
      fail_at = lambda do |at, message|
        position = at.location
        raise BuildError, "#{what}: #{block.source_location.first}:#{position.start_line}:#{position.start_column + 1}: #{message}"
      end
      if Compiler::FUNCTIONS.key?(name) || name == Compiler::DECREASES
        fail_at.(node, Fmspec::Messages.t(:"invariant_ast.is_the_name_of_an_expression", name: name))
      end
      fail_at.(node, Fmspec::Messages.t(:"invariant_ast.is_a_type_name_so_it", name: name)) if Compiler::TYPE_NAMES.include?(name)
      fail_at.(node, Fmspec::Messages.t(:"invariant_ast.is_already_defined", name: name)) if builder.ast_definition(name)

      parameters = definition_parameters(node) or
        fail_at.(node, Fmspec::Messages.t(:"invariant_ast.the_block_of_a_definition_takes"))
      unless parameters == types.keys
        fail_at.(node, Fmspec::Messages.t(:"invariant_ast.the_block_parameters_must_have_the", types: types.keys.join(', ')))
      end
      # 量化の束縛変数は、IR で _数字 の名前の局所変数になる。引数の局所変数と重ならないようにする。
      if (fresh = parameters.find { |parameter| parameter.match?(/\A_\d+\z/) })
        fail_at.(node, Fmspec::Messages.t(:"invariant_ast.the_parameter_name_clashes_with_a", fresh: fresh))
      end
      fail_at.(node, Fmspec::Messages.t(:"invariant_ast.write_an_expression_as_the_body")) if node.body.nil?

      build_time = BuildTime.new(block, snapshot.program)
      closed!(node.body, parameters, parameters, fail_at, build_time: build_time)
      compiler = Compiler.new(builder, block.source_location.first, what, build_time: build_time)
      measure, body = compiler.function_body(node, name, index, types, returns)
      ir = { "name" => name.to_s,
             "params" => types.map { |parameter, type| { "name" => parameter.to_s, "type" => type.to_ir } },
             "returns" => returns.to_ir, "decreases" => measure.node, "body" => body.node }
      record = { "kind" => "function", "name" => name.to_s, "parameters" => parameters.map(&:to_s),
                 "body" => Projection.node(node), "values" => value_records(compiler.values) }
      Function.new(name, index, types, returns, ir, record)
    end

    # 定義のブロックの引数の名前。通常の位置引数でなければ nil。
    def definition_parameters(node)
      list = node.parameters
      return [] if list.nil?
      return unless list.is_a?(Prism::BlockParametersNode) && list.locals.empty?

      list = list.parameters
      return [] if list.nil?
      return unless list.optionals.empty? && list.rest.nil? && list.posts.empty? && list.keywords.empty? &&
                    list.keyword_rest.nil? && list.block.nil? && list.requireds.all?(Prism::RequiredParameterNode)

      list.requireds.map(&:name)
    end

    # 本体が、名前の列 `scope` のもとで閉じていること。`parameters` は定義の引数の名前。
    #
    # 引数でもブロックの引数でもないローカル変数と Ruby の定数は、`build_time` の構築時の値として変換器が読むので、
    # ここでは拒否しない。`expanded`（展開する定義）なら、本体の中のブロックの引数が外側のローカル変数と重なることも
    # 拒否する。
    def closed!(node, scope, parameters, fail_at, build_time:, expanded: false)
      case node
      when Prism::LocalVariableReadNode
        name = node.name
        return if scope.include?(name) || build_time&.defined?(name)

        if name.match?(/\A_\d\z/)
          fail_at.(node, Fmspec::Messages.t(:"invariant_ast.numbered_block_parameters_cannot_be_used", name: name))
        end
        fail_at.(node, Fmspec::Messages.t(:"invariant_ast.a_definition_body_can_reference_only", name: name))
      when Prism::BlockNode
        names = definition_parameters(node) || []
        names.each do |name|
          fail_at.(node, Fmspec::Messages.t(:"invariant_ast.the_block_parameter_clashes_with_a", name: name)) if parameters.include?(name)
          if expanded && build_time.defined?(name)
            fail_at.(node, Fmspec::Messages.t(:"invariant_ast.the_block_parameter_clashes_with_an", name: name))
          end
        end
        closed!(node.body, scope + names, parameters, fail_at, build_time: build_time, expanded: expanded) if node.body
      when Prism::StatementsNode
        # 本体の途中の代入 `名前 = 式` の名前は、後の文から参照できる。
        node.body.each do |statement|
          closed!(statement, scope, parameters, fail_at, build_time: build_time, expanded: expanded)
          scope += [statement.name] if statement.is_a?(Prism::LocalVariableWriteNode)
        end
      else
        node.compact_child_nodes.each do |child|
          closed!(child, scope, parameters, fail_at, build_time: build_time, expanded: expanded)
        end
      end
    end

    # 定義の展開を、射影の上で行う（中核の `expands` と同じ形）。変換器は構文木の上で展開するので、ここでは
    # 代入で名前が捕まらないこと（中核の `hygienic`）を確かめるためにだけ使う。
    module Expansion
      # 定義 `definition` の本体のブロックの引数 `name` が、代入で名前を捕まえる。
      class Capture < StandardError
        attr_reader :definition, :name

        def initialize(definition, name)
          @definition = definition
          @name = name
          super("#{definition}: #{name}")
        end
      end

      module_function

      # `tree` の中の、定義 `defs`（定義の記録の列）の呼び出しを展開した木。名前が捕まるなら Capture。
      def expand(tree, defs)
        found = def_call(tree, defs)
        return map(tree) { |child| expand(child, defs) } unless found

        index, args = found
        definition = defs[index]
        parameters = definition.fetch("parameters")
        body = expand(definition.fetch("body"), defs.first(index))
        values = args.map { |arg| expand(arg, defs) }
        binders(body).each do |name|
          if parameters.include?(name) || values.any? { |value| mentions?(value, name) }
            raise Capture.new(definition.fetch("name"), name)
          end
        end
        substitute(body, parameters.zip(values).to_h)
      end

      # 受け手もブロックもない、定義の呼び出しなら [定義の位置, 引数の列]。
      def def_call(tree, defs)
        call = tree.is_a?(Hash) && tree.size == 1 && tree["call"]
        return unless call.is_a?(Hash) && call["receiver"].nil? && call["block"].nil? && call["safe_navigation"] == false

        index = defs.index { |definition| definition.fetch("name") == call["name"] }
        index && [index, call.fetch("arguments")]
      end

      def map(tree, &)
        case tree
        when Array then tree.map(&)
        when Hash then tree.transform_values(&)
        else tree
        end
      end

      def children(tree)
        case tree
        when Array then tree
        when Hash then tree.values
        else []
        end
      end

      def binders(tree)
        block = tree.is_a?(Hash) && tree.size == 1 && tree["block"]
        own = block.is_a?(Hash) ? block.fetch("parameters") : []
        own + children(tree).flat_map { |child| binders(child) }
      end

      def mentions?(tree, name)
        return true if tree.is_a?(Hash) && tree.size == 1 && tree["local"] == name

        children(tree).any? { |child| mentions?(child, name) }
      end

      def substitute(tree, values)
        local = tree.is_a?(Hash) && tree.size == 1 && tree["local"]
        return values.fetch(local) if local.is_a?(String) && values.key?(local)

        map(tree) { |child| substitute(child, values) }
      end
    end

    # Prism の構文木を、中核の受理文法（crates/fmspec-core/src/ir/ast.rs の冒頭）のJSONに機械的に写す。
    #
    # ここは信頼基盤に含まれるので、意味の判断（どのメソッドがどの演算か、名前が状態か定数か）を含めない。
    # 節点の種類と子を、そのまま写す。変換器が受理した構文木だけを写すので、表にない節点は内部の誤りとして拒否する。
    # 意味を変えない書き方の違い（&& と and、. と ::）は写さない。演算子の優先順位は、木の形にすでに表れている。
    module Projection
      module_function

      def node(node)
        case node
        when Prism::BlockNode then { "block" => { "parameters" => parameters(node), "body" => statements(node.body) } }
        when Prism::IntegerNode then { "integer" => node.value }
        when Prism::TrueNode then { "true" => {} }
        when Prism::FalseNode then { "false" => {} }
        when Prism::NilNode then { "nil" => {} }
        when Prism::SymbolNode then { "symbol" => node.unescaped }
        when Prism::ArrayNode then { "array" => node.elements.map { |element| node(element) } }
        when Prism::HashNode then { "hash" => node.elements.map { |element| assoc(element) } }
        when Prism::ConstantReadNode then { "constant" => node.name.to_s }
        when Prism::ParenthesesNode then { "parentheses" => statements(node.body) }
        # 終端を含む範囲 a..b だけを "range" と写す。終端を含まない a...b は別の種類にする（中核は受理しない）。
        when Prism::RangeNode then { (node.exclude_end? ? "exclusive_range" : "range") => [node(node.left), node(node.right)] }
        when Prism::AndNode then { "and" => [node(node.left), node(node.right)] }
        when Prism::OrNode then { "or" => [node(node.left), node(node.right)] }
        # if/elsif/else と条件演算子は、同じ IfNode になる。elsif は、偽の枝の IfNode である。
        when Prism::IfNode then { "if" => [node(node.predicate), *(Conditional.branches(node) or unexpected(node)).map { |branch| node(branch) }] }
        when Prism::LocalVariableReadNode then { "local" => node.name.to_s }
        # 本体の途中の代入 `名前 = 式`。depth は、代入先の変数を宣言したスコープまでの深さ（0 なら、そのブロックの変数）。
        when Prism::LocalVariableWriteNode
          { "write" => { "name" => node.name.to_s, "depth" => node.depth, "value" => node(node.value) } }
        when Prism::CallNode then { "call" => call(node) }
        else unexpected(node)
        end
      end

      def call(node)
        block = node.block
        unexpected(block) if block && !block.is_a?(Prism::BlockNode)
        {
          "receiver" => node.receiver && node(node.receiver),
          "name" => node.name.to_s,
          "arguments" => (node.arguments&.arguments || []).map { |argument| node(argument) },
          "block" => block && node(block),
          "safe_navigation" => node.safe_navigation?
        }
      end

      # Hash の要素。キーと値の組だけを写す（引数展開 ** は変換器が拒否する）。
      def assoc(element)
        unexpected(element) unless element.is_a?(Prism::AssocNode)

        [node(element.key), node(element.value)]
      end

      def parameters(block)
        list = block.parameters
        return [] if list.nil?

        list = list.parameters if list.is_a?(Prism::BlockParametersNode)
        unexpected(block) unless list.is_a?(Prism::ParametersNode)
        unless list.optionals.empty? && list.rest.nil? && list.posts.empty? && list.keywords.empty? &&
               list.keyword_rest.nil? && list.block.nil? && list.requireds.all?(Prism::RequiredParameterNode)
          unexpected(block)
        end
        list.requireds.map { |required| required.name.to_s }
      end

      def statements(body)
        case body
        when nil then []
        when Prism::StatementsNode then body.body.map { |statement| node(statement) }
        else [node(body)]
        end
      end

      def unexpected(node)
        raise InternalError, Fmspec::Messages.t(:"invariant_ast.invariant_cannot_project_the_syntax_tree", node: node.class.name.split('::').last)
      end
    end

    # 式として書いた if と条件演算子の枝。射影と変換器が同じ枝を読む。
    module Conditional
      module_function

      # 真の枝と偽の枝の式。枝が式1つでなければ nil。elsif なら、偽の枝はその IfNode である。
      def branches(node)
        otherwise = node.subsequent
        otherwise = single(otherwise.statements) if otherwise.is_a?(Prism::ElseNode)
        on_true = single(node.statements)
        [on_true, otherwise] if on_true && otherwise
      end

      def single(statements)
        statements.body.first if statements.is_a?(Prism::StatementsNode) && statements.body.length == 1
      end
    end

    # ブロックの特定（git の履歴の docs/plans/invariant_ast.md の「ブロックの特定」）。
    #
    # 行番号だけで探すと、同じ行にある別のブロックを読みうる。そこで、ブロックの範囲（開始と終了の行と列）を
    # 命令列から得て、写しの構文木の BlockNode と完全に一致するものを探す。さらに、その BlockNode を直接持つ
    # 呼び出しが invariant（終端条件なら terminal、初期条件なら initially）であることを確かめる。別に作った Proc を & で渡した
    # 呼び出しや、send、別名、ラッパーのメソッドを経由した呼び出しは、ブロックを直接持つ呼び出しがそのメソッドでは
    # ないので拒否される。
    module Locator
      DIRECT = Fmspec::Messages.lazy(:"invariant_ast.attach_the_block_directly_to_the")

      module_function

      # 宣言に渡されたブロックの BlockNode を返す。`head` はエラーの先頭に付ける「不変条件名: 位置」。
      # `outer` なら、[BlockNode, 外側のブロックの列] を返す。外側のブロックの列は、BlockNode を含む BlockNode と
      # それを直接持つ呼び出しの組を、外側から順に並べたもの。
      def block_node(block, name, snapshot, head, method: :invariant, outer: false)
        if NAMED.key?(method) && !name.is_a?(Symbol)
          raise BuildError, Fmspec::Messages.t(:"invariant_ast.must_be_a_symbol_literal", head: head, fetch: NAMED.fetch(method), name: name.inspect)
        end

        file, line = block.source_location
        unless snapshot && file && File.expand_path(file) == snapshot.path
          raise BuildError, Fmspec::Messages.t(:"invariant_ast.cannot_read_the_source_of_the", head: head, file: file.inspect)
        end

        range = code_range(block)
        raise BuildError, Fmspec::Messages.t(:"invariant_ast.cannot_get_the_range_of_the", head: head, file: file, line: line, direct: DIRECT) unless range

        program = begin
          snapshot.program
        rescue BuildError => e
          raise BuildError, "#{head}: #{e.message}"
        end
        found = blocks_at(program, range)
        if found.length != 1
          raise BuildError, Fmspec::Messages.t(:"invariant_ast.the_loaded_source_has_no_block", head: head, file: file, range: range[0], range3: range[1] + 1, direct: DIRECT)
        end

        call, node = found.first
        direct!(call, name, head, method)
        return node unless outer

        [node, enclosing_block(program, node)]
      end

      # `node` を含む BlockNode と、それを直接持つ呼び出しの組の列（外側から順に）。
      def enclosing_block(root, node, parent = nil, chain = [])
        return chain if root.equal?(node)
        return unless root

        chain += [[parent, root]] if root.is_a?(Prism::BlockNode)
        root.compact_child_nodes.each do |child|
          found = enclosing_block(child, node, root, chain)
          return found if found
        end
        nil
      end

      # 局所変数への書き込み。
      WRITES = [Prism::LocalVariableWriteNode, Prism::LocalVariableOperatorWriteNode, Prism::LocalVariableAndWriteNode,
                Prism::LocalVariableOrWriteNode, Prism::LocalVariableTargetNode].freeze

      # ローカル変数のスコープを作る節点。ブロックとラムダは外側のローカル変数を参照でき、ほかは参照できない。
      SCOPES = [Prism::ProgramNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode,
                Prism::BlockNode, Prism::LambdaNode].freeze
      INNER_SCOPES = [Prism::BlockNode, Prism::LambdaNode].freeze

      # `root` から `node` までの、スコープを作る節点の列（外側から）。ローカル変数を読む節点の depth は、
      # この列の末尾から数えた、変数を宣言したスコープの位置である。
      def scopes(root, node, chain = [])
        chain += [root] if SCOPES.any? { |kind| root.is_a?(kind) }
        return chain if root.equal?(node)

        root.compact_child_nodes.each do |child|
          found = scopes(child, node, chain)
          return found if found
        end
        nil
      end

      # スコープ `scope` で宣言したローカル変数 `name` への書き込みの節点。内側のブロックとラムダの中の書き込みも、
      # 同じ変数を指すもの（depth が入れ子の深さと等しいもの）を含める。
      def writes_in(scope, name, node = scope, depth = 0, found = [])
        node.compact_child_nodes.each do |child|
          next if SCOPES.any? { |kind| child.is_a?(kind) } && !INNER_SCOPES.any? { |kind| child.is_a?(kind) }

          if WRITES.any? { |kind| child.is_a?(kind) } && child.name == name && child.depth == depth
            found << child
          end
          inner = INNER_SCOPES.any? { |kind| child.is_a?(kind) } ? depth + 1 : depth
          writes_in(scope, name, child, inner, found)
        end
        found
      end

      # スコープの引数の名前（ブロックの局所変数 |x; y| の y は除く）。
      def parameter_names(scope)
        names = []
        walk(scope.respond_to?(:parameters) ? scope.parameters : nil) do |node|
          names << node.name if node.class.name.end_with?("ParameterNode") && node.respond_to?(:name) && node.name
        end
        names
      end

      # 節点 `node` が、スコープ `scope` の本体の文として直接書かれているか。
      def statement_of?(scope, node)
        body = scope.is_a?(Prism::ProgramNode) ? scope.statements : scope.body
        body = body.statements if body.is_a?(Prism::BeginNode)
        body.is_a?(Prism::StatementsNode) && body.body.any? { |statement| statement.equal?(node) }
      end

      # 名前を引数に取る宣言のメソッドと、その名前の説明。
      NAMED = { invariant: Fmspec::Messages.lazy(:"invariant_ast.the_name_of_the_invariant"), update: Fmspec::Messages.lazy(:"invariant_ast.the_name_of_the_state_variable"), ensures: Fmspec::Messages.lazy(:"invariant_ast.the_name_of_the_transition_contract"),
                define: Fmspec::Messages.lazy(:"invariant_ast.the_name_of_the_definition"), function: Fmspec::Messages.lazy(:"invariant_ast.the_name_of_the_function"), goto: Fmspec::Messages.lazy(:"invariant_ast.the_name_of_the_destination_step"), map: Fmspec::Messages.lazy(:"invariant_ast.the_name_of_the_state_variable_2") }.freeze
      # on_accept と on_reject のブロックの中にも書ける、操作の式ブロックのメソッド。
      BRANCHED = %i[update returns].freeze

      # 操作の式ブロック（guard など）を含む操作のブロックの、外側の名前。引数（状態と公開引数）は書き換えられておらず、
      # 内部選択の局所変数は `名前 = choose(...)` の1回だけ代入されていること。
      # `chain` は、式ブロックを含むブロックの列（[`enclosing_block`]）。
      # `owner` は式ブロックを直接書くブロックのメソッド名（:action、:step、:on_crash）。
      # プロセスのステップかクラッシュの遷移（`step`）なら、それを含む process のブロックの引数の名前を
      # "process_parameter" に返す（引数がなければ nil）。
      def action_scope(chain, head, method, owner: :action, step: false)
        index = chain.length - 1
        call, block = chain[index]
        if BRANCHED.include?(method) && receiverless?(call, block, :on_accept, :on_reject) && chain.length >= 2
          index -= 1
          call, block = chain[index]
        end
        unless receiverless?(call, block, owner)
          where = BRANCHED.include?(method) ? Fmspec::Messages.t(:"invariant_ast.the_block_of_or_the_on", owner: owner) : Fmspec::Messages.t(:"invariant_ast.the_block_of", owner: owner)
          raise BuildError, Fmspec::Messages.t(:"invariant_ast.write_directly_in_it_cannot_be", head: head, method: method, where: where)
        end

        parameters = Projection.parameters(block)
        raise BuildError, Fmspec::Messages.t(:"invariant_ast.the_action_block_has_no_parameters", head: head) if parameters.empty?

        writes = Hash.new { |hash, key| hash[key] = [] }
        walk(block) { |node| writes[node.name.to_s] << node if WRITES.any? { |kind| node.is_a?(kind) } }
        parameters.each do |name|
          raise BuildError, Fmspec::Messages.t(:"invariant_ast.assigns_to_the_action_block_parameter", head: head, name: name) if writes.key?(name)
        end
        choices = writes.select { |_name, nodes| nodes.length == 1 && choice_write?(nodes.first) }.keys
        lets = writes.select { |_name, nodes| nodes.any? { |node| let_write?(node) } }
        lets.each do |name, nodes|
          raise BuildError, Fmspec::Messages.t(:"invariant_ast.assigns_more_than_once_to_defined", head: head, name: name) if nodes.length > 1
        end
        scope = { "parameters" => parameters, "choices" => choices, "lets" => lets.keys }
        scope["process_parameter"] = process_parameter(chain.first(index), head) if step
        scope
      end

      # step を含む process のブロックの引数（インスタンスの番号）の名前。引数がなければ nil。
      # 引数は、process のブロックの中で書き換えられていないこと。
      def process_parameter(outer, head)
        call, block = outer.reverse.find { |c, b| receiverless?(c, b, :process) }
        raise BuildError, Fmspec::Messages.t(:"invariant_ast.the_step_block_is_not_inside", head: head) unless call

        name = Projection.parameters(block).first
        return unless name

        walk(block) do |node|
          if WRITES.any? { |kind| node.is_a?(kind) } && node.name.to_s == name
            raise BuildError, Fmspec::Messages.t(:"invariant_ast.assigns_to_the_process_block_parameter", head: head, name: name)
          end
        end
        name
      end

      # `block` を直接持つ、受け手のない `names` のどれかの呼び出しか。
      def receiverless?(call, block, *names)
        call.is_a?(Prism::CallNode) && names.include?(call.name) && call.receiver.nil? && call.block.equal?(block)
      end

      def let_write?(node)
        value = node.is_a?(Prism::LocalVariableWriteNode) && node.value
        value.is_a?(Prism::CallNode) && value.name == :expr && value.receiver.nil?
      end

      # expr のブロック `block` を値とする、操作のブロック `owner` の文 `名前 = expr { 式 }` の名前。
      # 式は、ブロック（量化や繰り返し）を含まず、自分の名前を参照しない。
      def let_name!(owner, block, head)
        statements = owner.body.is_a?(Prism::StatementsNode) ? owner.body.body : []
        write = statements.find { |statement| let_write?(statement) && statement.value.block.equal?(block) }
        raise BuildError, Fmspec::Messages.t(:"invariant_ast.write_expr_in_the_action_block", head: head) unless write

        walk(block.body) do |node|
          raise BuildError, Fmspec::Messages.t(:"invariant_ast.the_expression_of_expr_cannot_contain", head: head) if node.is_a?(Prism::BlockNode)
          if node.is_a?(Prism::LocalVariableReadNode) && node.name == write.name
            raise BuildError, Fmspec::Messages.t(:"invariant_ast.the_expression_of_expr_cannot_reference", head: head, write: write.name)
          end
        end
        # 中核は、操作の記録のどこかのブロックの引数が expr の式の読む名前を束縛すると、代入で名前が捕まるとして
        # 対応を定めない（let_expands の衛生条件）。expr より前に書いたブロックも含めて、操作のブロック全体で拒否する。
        reads = []
        walk(block.body) { |node| reads << node.name if node.is_a?(Prism::LocalVariableReadNode) }
        walk(owner.body) do |node|
          next unless node.is_a?(Prism::RequiredParameterNode) && reads.include?(node.name)

          raise BuildError, Fmspec::Messages.t(:"invariant_ast.the_block_parameter_inside_the_action", head: head, node: node.name, write: write.name)
        end
        write.name
      end

      def choice_write?(node)
        value = node.is_a?(Prism::LocalVariableWriteNode) && node.value
        value.is_a?(Prism::CallNode) && value.name == :choose && value.receiver.nil?
      end

      # `choose` を呼んだ位置 `location` の、代入先の局所変数の名前と、呼び出しの節点。
      #
      # 実行時の節点の番号（`node_id_for_backtrace_location`）で、写しの Prism の構文木の節点を探す。番号が Prism の
      # 節点と一致するのは、Ruby のコードを Prism でコンパイルしたときだけなので、そうでなければ拒否する。
      # 節点は、`owner` のブロックの直下の文 `名前 = choose(...)` の右辺でなければならない。
      def choice_name(snapshot, location, owner, head)
        unless RUBY_DESCRIPTION.include?("+PRISM")
          raise BuildError, Fmspec::Messages.t(:"invariant_ast.choose_can_be_used_only_when", head: head)
        end
        id = begin
          location && RubyVM::AbstractSyntaxTree.node_id_for_backtrace_location(location)
        rescue ArgumentError, RuntimeError
          nil
        end
        unless id && snapshot && File.expand_path(location.path) == snapshot.path
          raise BuildError, Fmspec::Messages.t(:"invariant_ast.cannot_read_the_call_position_of", head: head)
        end

        program = begin
          snapshot.program
        rescue BuildError => e
          raise BuildError, "#{head}: #{e.message}"
        end
        unless snapshot.numbered?
          raise BuildError, Fmspec::Messages.t(:"invariant_ast.node_numbers_of_the_syntax_tree", head: head, prism_version: Prism::VERSION)
        end
        call = snapshot.node(id)
        unless call.is_a?(Prism::CallNode) && call.name == :choose &&
               (call.location.start_line..call.location.end_line).cover?(location.lineno)
          raise InternalError, Fmspec::Messages.t(:"invariant_ast.cannot_identify_the_choose_call_in", head: head)
        end

        parent, block = enclosing_block(program, call)&.last
        statements = block&.body.is_a?(Prism::StatementsNode) ? block.body.body : []
        write = statements.find { |statement| statement.is_a?(Prism::LocalVariableWriteNode) && statement.value.equal?(call) }
        unless write && receiverless?(parent, block, owner)
          raise BuildError, Fmspec::Messages.t(:"invariant_ast.write_choose_directly_in_the_block", head: head, owner: owner)
        end
        [write.name, call]
      end

      def walk(node, &visit)
        return unless node

        yield node
        node.compact_child_nodes.each { |child| walk(child, &visit) }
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

      # BlockNode を直接持つ呼び出しが、受け手のない `method` の呼び出しであること。invariant と update は
      # 名前のシンボルリテラル1つを引数に取り、returns は型を、trigger と response は操作の名前を、holds は
      # 名前と段階を引数に取れる。
      # ほかは引数を取らない。
      def direct!(call, name, head, method)
        unless call.is_a?(Prism::CallNode) && call.name == method && call.block.is_a?(Prism::BlockNode)
          through = call.is_a?(Prism::CallNode) ? Fmspec::Messages.t(:"invariant_ast.it_is_attached_to", name: call.name) : ""
          raise BuildError, Fmspec::Messages.t(:"invariant_ast.the_block_is_not_attached_directly", head: head, method: method, through: through, direct: DIRECT)
        end
        if call.receiver || call.safe_navigation?
          raise BuildError, Fmspec::Messages.t(:"invariant_ast.call_without_a_receiver", head: head, method: method)
        end
        # returns の引数は出力の型で、trigger と response の引数は操作の名前で、holds の引数は名前と段階で、
        # Ruby の式として評価する
        # （構文木の変換の対象ではない）。
        return if %i[returns trigger response holds reachable].include?(method)

        unless NAMED.key?(method)
          raise BuildError, Fmspec::Messages.t(:"invariant_ast.takes_no_arguments", head: head, method: method) if call.arguments

          return
        end

        arguments = call.arguments&.arguments || []
        # 関数の引数と戻り値の型は、キーワード引数に書き、Ruby の式として評価する（構文木の変換の対象ではない）。
        arguments = arguments[0, 1] if method == :function && arguments.length == 2 && arguments[1].is_a?(Prism::KeywordHashNode)
        first = arguments.first
        unless arguments.length == 1 && first.is_a?(Prism::SymbolNode) && first.unescaped
          raise BuildError, Fmspec::Messages.t(:"invariant_ast.takes_a_single_symbol_literal", head: head, method: method, fetch: NAMED.fetch(method))
        end
        return if first.unescaped.b == name.to_s.b

        raise BuildError, Fmspec::Messages.t(:"invariant_ast.the_name_written_in_the_source", head: head, unescaped: first.unescaped, name: name.inspect)
      end
    end

    # 構文木を式へ変換する。受け付ける構文は、次の表のものに限る。表にないノードや呼び出しは、その場で拒否する。
    #
    # | 構文 | IR | 型の条件 |
    # |---|---|---|
    # | 整数リテラル、true、false | int、bool | 整数は符号付き64ビットの範囲内 |
    # | s.name | 状態変数なら var、定数なら const | 宣言の型 |
    # | s.プロセス[番号].name | var、または pc との比較 | 番号は整数リテラル、プロセスのブロックの引数、整数の構築時の値。name は pc、done、crashed、crashes、ローカル変数 |
    # | 量化の束縛変数 | local | たどる値の型 |
    # | (式) | 内側の式 | 内側と同じ |
    # | a + b、a - b、a * b、a / b、a % b | add、sub、mul、div、mod | Int × Int → Int |
    # | a < b、a <= b、a > b、a >= b | lt、le、gt、ge | Int × Int → Bool |
    # | a == b、a != b | eq、ne | 同じ型同士 → Bool |
    # | a && b、a \|\| b、!a | all、any、not | オペランドは Bool、結果も Bool |
    # | if c then a else b end、c ? a : b | ite | c は Bool、枝は同じ型。else は必ず書く。elsif は偽の枝の if |
    # | implies(a, b) | implies | オペランドは Bool、結果も Bool |
    # | x[k] | get、at、field、nth | Map はキーの式、List は位置の式、Record はシンボルリテラル、Tuple は整数リテラル |
    # | o.some?、o.none? | is_some、is_none | Option → Bool |
    # | c.include?(x) | contains | Set か List と、その要素 → Bool |
    # | c.empty? | is_empty | Set、Map、List → Bool |
    # | some(x) | some | x の型の Option |
    # | min(a, b)、max(a, b) | ite と le、ge | Int × Int → Int |
    # | c.size、l.first、l.last、l.pop、l.shift、o.unwrap、m.keys | size、first、last、pop、shift、unwrap、keys | 式の API と同じ |
    # | s.add(x)、l.push(x)、c.delete(x)、m.key?(k)、m.put(k, v) | insert、push、remove か delete、has_key、put | 式の API と同じ |
    # | a.union(b)、intersection、difference、subset? | union、intersection、difference、subset | Set × Set |
    # | forall(範囲) { \|x\| 式 }、exists(範囲) { \|x\| 式 } | forall、exists | 範囲は Enum の名前のシンボルリテラルか、Set、Map、List の式 |
    # | s.プロセス.all? { \|w, i\| 式 }、any?、count | all、any、ite の和 | インスタンスの数だけ本体を並べる。下の説明を参照 |
    # | { a: x, ... } | record | フィールドの名前と数が型と同じ。IR のフィールドは型の順に並ぶ |
    # | Set[a, ...] | set | 受け手は定数 Set だけ。要素は書いた順に並ぶ |
    # | nil | none | 値のない Option |
    # | 名前(a, ...) | define の定義の本体の式 | 本体の引数の参照を、呼び出しの引数の式として変換する |
    # | 名前(a, ...)（再帰的な定義） | call | 引数は定義の引数の型、結果は戻り値の型 |
    # | const(:名前) | const | 宣言の型 |
    #
    # シンボルリテラル（Enum のラベル）、配列リテラル（Tuple の値）、Hash リテラル（Record の値）、Set[...]（Set の値）、
    # nil（値のない Option）は、それだけでは型が決まらない。
    # 相手から型が決まる場所（== と != のオペランド、Map の添字、include? の引数、もう一方が式の if の枝、更新式と出力）にだけ書ける。
    #
    # プロセスのインスタンスは、IR では別々の状態変数なので、束縛変数を添字にして引けない。
    # `s.プロセス.all? { |w, i| 式 }` は、変換時にインスタンスの数だけ本体を並べる。`w.name` はそのインスタンスの状態に、
    # `i`（省略できる）はインスタンスの番号の整数リテラルになる。意味は並べた式そのもので、番号順に評価し、
    # 値が決まれば打ち切る。`count` は、本体が真のインスタンスの数（ite(本体, 1, 0) の和）である。
    class Compiler
      # 型が決まる前のリテラル。Enum のラベルと、Tuple の値。
      Label = Struct.new(:value, :node)
      TupleLiteral = Struct.new(:items, :node)
      # Hash で書いた Record の値（フィールドの名前から値へ）と、Set[...] で書いた Set の値。
      RecordLiteral = Struct.new(:fields, :node)
      SetLiteral = Struct.new(:items, :node)
      # キーがシンボルでない組を含む Hash で書いた Map の値（[キー, 値] の配列）。
      MapLiteral = Struct.new(:pairs, :node)
      # nil で書いた、値のない Option と、型の決まらないリテラルを包んだ some(...)（`some(:alice)` など）。
      Nothing = Struct.new(:node)
      SomeLiteral = Struct.new(:value, :node)
      # 両方の枝が型の決まらないリテラルの if。型が決まる場所で、枝をその型で読む。
      Branches = Struct.new(:condition, :on_true, :on_false, :node)

      ARITHMETIC = { :+ => "add", :- => "sub", :* => "mul", :/ => "div", :% => "mod" }.freeze
      ORDERING = { :< => "lt", :<= => "le", :> => "gt", :>= => "ge" }.freeze
      EQUALITY = { :== => "eq", :!= => "ne" }.freeze
      # 受け手のない呼び出しで書く関数。
      # 量化の範囲に書く型の名前。定義の名前にはできない。
      TYPE_NAMES = %i[int bool option].freeze
      FUNCTIONS = { implies: :implication, some: :some, forall: :quantifier, exists: :quantifier,
                    all: :junction, any: :junction,
                    min: :extremum, max: :extremum, const: :constant_reference }.freeze
      # 再帰的な定義の本体の最も外側にだけ書ける呼び出し。定義の名前にはできない。
      DECREASES = :decreases
      # プロセスのインスタンスをたどる書き方。
      ITERATIONS = %i[all? any? count].freeze
      # 式を受け手にする、引数のない述語。
      PREDICATES = %i[some? none? empty?].freeze
      # 式を受け手にする、引数のない複合型のメソッド。
      ACCESSORS = %i[size first last pop shift unwrap keys].freeze
      # 式を受け手にする、引数を取る複合型のメソッドと、引数の数。
      COLLECTION_METHODS = { add: 1, push: 1, delete: 1, key?: 1, union: 1, intersection: 1, difference: 1, subset?: 1,
                             put: 2 }.freeze
      # 1つの演算には書き方を1つだけ与える。ほかの書き方は、代わりの書き方を案内して拒否する。
      TRACING = { eq: "==", ne: "!=", not_: "!", implies: "implies(a, b)", all?: Fmspec::Messages.lazy(:"invariant_ast.forall_range_x"),
                  any?: Fmspec::Messages.lazy(:"invariant_ast.exists_range_x") }.freeze
      SYNTAX = {
        Prism::UnlessNode => Fmspec::Messages.lazy(:"invariant_ast.unless_cannot_be_used_use_if"),
        Prism::CaseNode => Fmspec::Messages.lazy(:"invariant_ast.case_cannot_be_used_use_if"),
        Prism::CaseMatchNode => Fmspec::Messages.lazy(:"invariant_ast.case_in_cannot_be_used_use"),
        Prism::LocalVariableWriteNode => Fmspec::Messages.lazy(:"invariant_ast.assignment_cannot_be_used"),
        Prism::InstanceVariableWriteNode => Fmspec::Messages.lazy(:"invariant_ast.assignment_cannot_be_used"),
        Prism::GlobalVariableWriteNode => Fmspec::Messages.lazy(:"invariant_ast.assignment_cannot_be_used"),
        Prism::ClassVariableWriteNode => Fmspec::Messages.lazy(:"invariant_ast.assignment_cannot_be_used"),
        Prism::ConstantWriteNode => Fmspec::Messages.lazy(:"invariant_ast.assignment_cannot_be_used"),
        Prism::ConstantReadNode => Fmspec::Messages.lazy(:"invariant_ast.ruby_constants_cannot_be_referenced_declare"),
        Prism::ConstantPathNode => Fmspec::Messages.lazy(:"invariant_ast.ruby_constants_cannot_be_referenced_in"),
        Prism::LambdaNode => Fmspec::Messages.lazy(:"invariant_ast.lambda_cannot_be_used"),
        Prism::SelfNode => Fmspec::Messages.lazy(:"invariant_ast.self_cannot_be_used")
      }.freeze
      VOCABULARY = Fmspec::Messages.lazy(:"invariant_ast.available_integer_operations_comparisons_if_and")

      # `file` はエラーの表示にだけ使う。
      # `state` と `outer` は、操作の中の式ブロック（guard）のときに渡す。ブロックは引数を取らず、
      # 状態は外側の名前 `state` で、公開引数と内部選択は `outer`（名前から式へ）で参照する。
      # `contract` は遷移契約（ensures）のときに渡す {output: 出力の型か nil}。ブロックは遷移後の状態と、
      # 出力があれば出力を引数に取る。
      # `build_time` は構築時の値（[`BuildTime`]）。読んだ値は `values` に残す。
      # `lets` は、expr で定義した名前から本体の式の構文木へ。参照した位置で、操作のブロックの環境で変換する。
      def initialize(builder, file, what, state: nil, outer: {}, contract: nil, build_time: nil, lets: {}, domain: nil)
        @builder = builder
        # domain のときの、前の公開引数の式（位置の順）。ブロックの2つ目以降の引数が指す。
        @domain = domain
        @lets = lets
        # 本体の途中の代入の名前から、[右辺の構文木, 代入した位置の環境] へ。参照した位置で、右辺をその環境で変換する。
        @locals = {}
        @build_time = build_time
        # 読んだ構築時の値。名前から、リテラルの射影へ。
        @values = {}
        @contract = contract
        @file = file
        @what = what
        @state = state
        # 外側の名前（操作の公開引数と内部選択）。名前から式へ。
        @outer = outer.dup
        # 量化の束縛変数と、インスタンスの番号。名前から式へ。
        @bound = {}
        # 作っているIRで、いま中にいる量化の束縛変数の名前。定義の引数や expr の本体は、呼び出し側の環境で変換するが、
        # IRでは定義の本体の量化の中に入るので、名前の環境（@bound など）とは別に、IRの入れ子で数える。
        @open = []
        # プロセスのインスタンスを指す変数。名前から [プロセス名, 番号] へ。
        @instances = {}
        # 定義の本体を変換している間の、定義の引数。名前から [引数の構文木, 呼び出し側の環境] へ。
        @arguments = nil
        # 定義の本体を変換している間の、その定義の番号。本体からは、それより前の定義だけを呼べる。
        @limit = nil
        # 再帰的な定義の本体を変換している間の、その定義 [名前, 番号, 引数の型, 戻り値の型]。本体から自分自身を呼べる。
        @function = nil
        # 減少量を省いた定義の本体を変換している間の、その定義 [名前, 番号]。本体から自分自身を呼べない。
        @unmeasured = nil
      end

      # 読んだ構築時の値。名前（文字列）から、リテラルの射影（中核の受理文法のJSON）へ。
      attr_reader :values

      # BlockNode を、Bool の式（IR のノード）に変換する。
      def convert(block)
        convert_value(block).node
      end

      # BlockNode を、`kind` の式に変換する。`kind` が nil なら、式から型を決める。
      def convert_value(block, kind = :bool)
        body = prepare(block, locals: true)
        return expression(body) if kind.nil?
        return typed(body, kind, Fmspec::Messages.t(:"invariant_ast.body_of", what: @what)) unless kind == :bool

        value = expression(body)
        checked(block) { value.expect(:bool, Fmspec::Messages.t(:"invariant_ast.body_of", what: @what)) }
      end

      # 再帰的な定義のブロック `block` の本体 `decreases(減少量) { 式 }` を、[減少量の Int の式, 戻り値の型の式] に変換する。
      # 本体が `decreases` の呼び出しでなければ、減少量を省いた定義として、本体の式を変換し、減少量を 0 にする
      # （`decreases(0) { 式 }` と同じIR）。減少量を省いた定義は、自分自身を呼べない。
      # 引数は、IR の同じ名前の局所変数になる。
      def function_body(block, name, index, types, returns)
        @parameter = nil
        types.each { |parameter, type| @bound[parameter] = Expr.new({ "local" => parameter.to_s }, type.kind) }
        @open = types.keys
        call = body_of(block, locals: true)
        if parenthesized_decreases?(call)
          fail_at(call, Fmspec::Messages.t(:"invariant_ast.write_decreases_measure_as_the_body"))
        end
        unless call.is_a?(Prism::CallNode) && call.name == :decreases && call.receiver.nil?
          @limit = index + 1
          @unmeasured = [name, index]
          return [Expr.lift(0), typed(call, returns.kind, Fmspec::Messages.t(:"invariant_ast.body_of_definition", name: name))]
        end
        unless @locals.empty?
          fail_at(call, Fmspec::Messages.t(:"invariant_ast.no_assignment_may_precede_decreases_write"))
        end
        inner = call.block
        fail_at(call, Fmspec::Messages.t(:"invariant_ast.attach_the_block_of_the_body")) unless inner.is_a?(Prism::BlockNode)
        fail_at(inner, Fmspec::Messages.t(:"invariant_ast.the_decreases_block_takes_no_parameters")) unless inner.parameters.nil?

        measure = arguments(call, 1, block: true).first
        @function = [name, index, types, returns]
        @limit = index
        measure = checked(measure) { expression(measure).expect(:int, Fmspec::Messages.t(:"invariant_ast.measure_of_definition", name: name)) }
        @limit = index + 1
        [measure, typed(body_of(inner, locals: true), returns.kind, Fmspec::Messages.t(:"invariant_ast.body_of_definition", name: name))]
      end

      # 括弧で囲んだ `(decreases(...) { ... })`。
      def parenthesized_decreases?(node)
        return false unless node.is_a?(Prism::ParenthesesNode)

        inner = node
        while inner.is_a?(Prism::ParenthesesNode) || (inner.is_a?(Prism::StatementsNode) && inner.body.length == 1)
          inner = inner.is_a?(Prism::ParenthesesNode) ? inner.body : inner.body.first
        end
        inner.is_a?(Prism::CallNode) && inner.name == :decreases && inner.receiver.nil?
      end

      # expr の BlockNode の本体の式を確かめ、その構文木を返す。式の型は、参照した位置で相手から決まる。
      def let_body(block)
        body = prepare(block, locals: Fmspec::Messages.t(:"invariant_ast.name_intermediate_values_of_expr_by"))
        convert_node(body)
        body
      end

      private

      # ブロックの引数を読み、本体のただ1つの式を返す。
      def prepare(block, locals:)
        if @state && @contract
          @parameter = @state
          count = @contract[:output] ? 1..2 : 1..1
          names = parameters(block, count) do
            @contract[:output] ? Fmspec::Messages.t(:"invariant_ast.the_block_takes_the_next_state") : Fmspec::Messages.t(:"invariant_ast.the_block_takes_the_next_state_2")
          end
          fresh!(block, names)
          @next, @out = names
        elsif @domain
          names = parameters(block, 1..(@domain.length + 1)) do
            Fmspec::Messages.t(:"invariant_ast.the_block_of_a_domain_takes")
          end
          @parameter = names.first
          names.drop(1).each_with_index { |name, i| @outer[name] = @domain.fetch(i) }
        elsif @state
          unless block.parameters.nil?
            fail_at(block, Fmspec::Messages.t(:"invariant_ast.the_block_of_takes_no_parameters", what: @what))
          end
          @parameter = @state
        else
          @parameter = parameter(block)
        end
        body_of(block, locals: locals)
      end

      # ブロックの、ただ1つの通常の位置引数の名前。
      def parameter(block)
        parameters(block, 1..1) { Fmspec::Messages.t(:"invariant_ast.the_block_takes_one_ordinary_positional") }.first
      end

      # ブロックの通常の位置引数の名前。数は `count` の範囲に収まること。
      def parameters(block, count)
        list = block.parameters
        locals = list.is_a?(Prism::BlockParametersNode) ? list.locals : []
        list = list.parameters if list.is_a?(Prism::BlockParametersNode)
        valid = list.is_a?(Prism::ParametersNode) && locals.empty? && count.cover?(list.requireds.length) &&
                list.requireds.all? { |required| required.is_a?(Prism::RequiredParameterNode) } &&
                list.optionals.empty? && list.rest.nil? && list.posts.empty? &&
                list.keywords.empty? && list.keyword_rest.nil? && list.block.nil?
        fail_at(block, yield) unless valid

        list.requireds.map(&:name)
      end

      # 新しく束縛する名前が、外側の名前と重ならないこと。
      def fresh!(block, names)
        names.each do |name|
          if name == @parameter || @bound.key?(name) || @instances.key?(name) || @outer.key?(name) ||
             @lets.key?(name) || @locals&.key?(name) || name == @next || name == @out || names.count(name) > 1
            fail_at(block, Fmspec::Messages.t(:"invariant_ast.the_bound_variable_clashes_with_an", name: name))
          end
          # 本体の途中の値は、参照した位置に右辺を代入して中核と照らす。右辺が参照する名前を束縛すると、代入した右辺の
          # 名前が束縛変数に捕まるので、拒否する（中核の localized の衛生条件）。
          local = @locals&.find { |_, (value, _)| reads?(value, name) }&.first
          if local
            fail_at(block, Fmspec::Messages.t(:"invariant_ast.the_bound_variable_clashes_with_a", name: name, local: local))
          end
        end
      end

      # 式 `node` が、ローカル変数 `name` を読むか。
      def reads?(node, name)
        Locator.walk(node) { |child| return true if child.is_a?(Prism::LocalVariableReadNode) && child.name == name }
        false
      end

      # ブロックの本体の式。`locals` が true なら、最後の式の前に `名前 = 式` の代入を書ける（本体の途中の値の名前）。
      # 文字列なら、代入を書けない位置で、本体が式1つでないときの案内である。
      def body_of(block, locals: false)
        body = block.body
        statements = body.is_a?(Prism::StatementsNode) ? body.body : [body].compact
        return statements.first if statements.length == 1
        unless locals == true && statements.length > 1 && statements[...-1].all?(Prism::LocalVariableWriteNode)
          hint = case locals
                 when true then Fmspec::Messages.t(:"invariant_ast.name_an_intermediate_value_with_an")
                 when String then locals
                 end
          fail_at(block, [Fmspec::Messages.t(:"invariant_ast.the_body_of_the_block_is", statements: statements.length), hint].compact.join(Fmspec::Messages.t(:"common.sentence_separator")))
        end

        *writes, last = statements
        writes.each { |write| local_write(write) }
        fail_at(last, Fmspec::Messages.t(:"invariant_ast.end_the_body_with_an_expression")) if last.is_a?(Prism::LocalVariableWriteNode)
        last
      end

      # 本体の途中の代入 `名前 = 式`。右辺は、代入した位置の環境で、参照した位置ごとに変換する。
      def local_write(node)
        name = node.name
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.cannot_assign_to_the_outer_local", name: name)) unless node.depth.zero?
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.is_already_assigned_in_this_body", name: name)) if @locals.key?(name)
        if FUNCTIONS.key?(name) || name == DECREASES || @builder.ast_definition(name)
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.is_the_name_of_a_function", name: name))
        end
        if name == @parameter || name == @next || name == @out || [@bound, @outer, @lets, @instances, @arguments].any? { |names| names&.key?(name) }
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.clashes_with_a_block_parameter_or", name: name))
        end
        Locator.walk(node.value) do |child|
          fail_at(child, Fmspec::Messages.t(:"invariant_ast.the_right_hand_side_of_an")) if child.is_a?(Prism::BlockNode)
          if child.is_a?(Prism::LocalVariableReadNode) && child.name == name
            fail_at(child, Fmspec::Messages.t(:"invariant_ast.the_right_hand_side_of_an_2", name: name))
          end
        end
        env = environment
        within(env) { convert_node(node.value) }
        @locals = @locals.merge(name => [node.value, env])
      end

      # 型の決まった式。
      def expression(node)
        value = convert_node(node)
        return value if value.is_a?(Expr)

        fail_at(node, Fmspec::Messages.t(:"invariant_ast.can_be_written_only_where_the", describe: describe(value)))
      end

      # `kind` の式。型の決まらないリテラルは、`kind` で読む。
      def typed(node, kind, what)
        value = convert_node(node)
        elaborate(value, kind).then { |expr| checked(node) { expr.expect(kind, what) } }
      end

      # 型の決まらないリテラルを、`kind` の式にする。
      def elaborate(value, kind)
        return value if value.is_a?(Expr)
        if value.is_a?(Branches)
          on_true = elaborate(value.on_true, kind)
          on_false = elaborate(value.on_false, kind)
          return checked(value.node) { Functions.ite(value.condition, on_true, on_false) }
        end

        if value.is_a?(Label) && kind.is_a?(Types::OptionKind)
          fail_at(value.node, Fmspec::Messages.t(:"invariant_ast.the_enum_label_cannot_be_compared", value: value.value.inspect, kind_name: Types.kind_name(kind), value3: value.value.inspect))
        end
        if value.is_a?(Label) && !kind.is_a?(Types::Enum)
          fail_at(value.node, Fmspec::Messages.t(:"invariant_ast.the_enum_label_cannot_be_compared_2", value: value.value.inspect, kind_name: Types.kind_name(kind)))
        end
        if value.is_a?(TupleLiteral) && !kind.is_a?(Types::TupleKind) && !kind.is_a?(Types::ListOf)
          fail_at(value.node, Fmspec::Messages.t(:"invariant_ast.a_value_written_as_an_array", kind_name: Types.kind_name(kind)))
        end
        if value.is_a?(RecordLiteral) && !kind.is_a?(Types::RecordKind) && !kind.is_a?(Types::MapOf)
          fail_at(value.node, Fmspec::Messages.t(:"invariant_ast.a_value_written_as_a_hash", kind_name: Types.kind_name(kind)))
        end
        if value.is_a?(MapLiteral) && !kind.is_a?(Types::MapOf)
          fail_at(value.node, Fmspec::Messages.t(:"invariant_ast.cannot_be_compared_with_an_expression", describe: describe(value), kind_name: Types.kind_name(kind)))
        end
        return map_value(value, kind) if kind.is_a?(Types::MapOf)
        if value.is_a?(Nothing) && !kind.is_a?(Types::OptionKind)
          fail_at(value.node, Fmspec::Messages.t(:"invariant_ast.nil_cannot_be_compared_with_an", kind_name: Types.kind_name(kind)))
        end
        if value.is_a?(SomeLiteral) && !kind.is_a?(Types::OptionKind)
          fail_at(value.node, Fmspec::Messages.t(:"invariant_ast.cannot_be_compared_with_an_expression", describe: describe(value), kind_name: Types.kind_name(kind)))
        end
        if value.is_a?(SetLiteral) && !kind.is_a?(Types::SetOf)
          fail_at(value.node, Fmspec::Messages.t(:"invariant_ast.a_set_value_written_as_set", kind_name: Types.kind_name(kind)))
        end

        checked(value.node) { Expr.lift(raw(value, kind), kind) }
      end

      # Hash で書いた Map の値。IRの Map の値は組を記述順に put するので、組を書いた順に並べる。
      # 構築時の値の Hash は、Record の値にだけ対応を定めているので、Map の値には使えない。
      def map_value(value, kind)
        unless value.node.is_a?(Prism::HashNode)
          fail_at(value.node, Fmspec::Messages.t(:"invariant_ast.a_build_time_hash_cannot_be"))
        end

        pairs = value.is_a?(MapLiteral) ? value.pairs : value.fields.map { |name, item| [Label.new(name, value.node), item] }
        items = pairs.map do |key, item|
          [elaborate(key, kind.key.kind).expect(kind.key.kind, Fmspec::Messages.t(:"invariant_ast.map_key")).node,
           elaborate(item, kind.value.kind).expect(kind.value.kind, Fmspec::Messages.t(:"invariant_ast.map_value")).node]
        end
        Expr.new({ "map" => { "key" => kind.key.to_ir, "value" => kind.value.to_ir, "items" => items } }, kind)
      end

      # 式の API に渡す値。ラベルは Symbol、Tuple の値と Set の値は Array、Record の値は Hash にする。
      # Set の値を Array にするのは、同じ要素を2度書いたときも、書いた要素をそのまま IR に並べるためである。
      # 要素の ite は、`kind` の要素の型で式にする（`{ cmd: c ? :a : :b, ... }` など）。
      def raw(value, kind = nil)
        case value
        when Branches
          fail_at(value.node, Fmspec::Messages.t(:"invariant_ast.cannot_decide_the_type_of", describe: describe(value))) unless kind

          elaborate(value, kind)
        when Label then value.value
        when TupleLiteral
          if kind.is_a?(Types::ListOf)
            value.items.map { |item| raw(item, kind.elem.kind) }
          else
            value.items.each_with_index.map { |item, i| raw(item, kind.is_a?(Types::TupleKind) ? kind.items[i] : nil) }
          end
        when MapLiteral then elaborate(value, kind)
        when RecordLiteral
          return elaborate(value, kind) if kind.is_a?(Types::MapOf)

          value.fields.to_h { |name, item| [name, raw(item, kind.is_a?(Types::RecordKind) ? kind[name] : nil)] }
        when SetLiteral then value.items.map { |item| raw(item, kind.is_a?(Types::SetOf) ? kind.elem.kind : nil) }
        when Nothing then nil
        when SomeLiteral
          # Option の値は、値そのもので書く（Expr.lift が some にする）。値のない Option を包んだ値は書けない。
          fail_at(value.node, Fmspec::Messages.t(:"invariant_ast.some_nil_cannot_be_written")) if value.value.is_a?(Nothing)

          raw(value.value, kind.is_a?(Types::OptionKind) ? kind.inner : nil)
        else value
        end
      end

      def describe(value)
        case value
        when Label then Fmspec::Messages.t(:"invariant_ast.enum_label", value: value.value.inspect)
        when Branches then Fmspec::Messages.t(:"invariant_ast.an_if_whose_branches_are_both")
        when RecordLiteral then Fmspec::Messages.t(:"invariant_ast.a_record_value_written_as_a")
        when SetLiteral then Fmspec::Messages.t(:"invariant_ast.a_set_value_written_as_set_2")
        when Nothing then "nil"
        when MapLiteral then Fmspec::Messages.t(:"invariant_ast.a_map_value_written_as_a")
        when SomeLiteral then Fmspec::Messages.t(:"invariant_ast.some_of_a_literal_of_undecided")
        else Fmspec::Messages.t(:"invariant_ast.a_tuple_value_written_as_an")
        end
      end

      # 式か、型が決まる前のリテラル。
      def convert_node(node)
        case node
        when Prism::IntegerNode then checked(node) { Expr.lift(node.value) }
        when Prism::TrueNode then Expr.lift(true)
        when Prism::FalseNode then Expr.lift(false)
        when Prism::NilNode then Nothing.new(node)
        when Prism::SymbolNode then label(node)
        when Prism::ArrayNode then tuple(node)
        when Prism::HashNode then record(node)
        when Prism::ConstantReadNode
          return fail_at(node, SYNTAX.fetch(node.class)) unless @build_time
          return build_time(node) if @build_time.constant?(node.name)

          fail_at(node, Fmspec::Messages.t(:"invariant_ast.constant_is_not_defined", node: node.name))
        when Prism::ParenthesesNode then parentheses(node)
        when Prism::AndNode then logical(node, "&&")
        when Prism::OrNode then logical(node, "||")
        when Prism::IfNode then conditional(node)
        when Prism::CallNode then call(node)
        when Prism::LocalVariableReadNode then local(node)
        else fail_at(node, SYNTAX[node.class] || Fmspec::Messages.t(:"invariant_ast.syntax_that_cannot_be_used_in", node: node.class.name.split('::').last))
        end
      end

      def label(node)
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.a_symbol_with_interpolation_cannot_be")) unless node.unescaped

        Label.new(node.unescaped.to_sym, node)
      end

      def tuple(node)
        unless node.opening_loc&.slice == "["
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.write_a_tuple_value_as_a"))
        end
        if node.elements.any? { |element| element.is_a?(Prism::SplatNode) || element.is_a?(Prism::KeywordHashNode) }
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.an_array_cannot_contain_a_splat"))
        end

        TupleLiteral.new(node.elements.map { |element| convert_node(element) }, node)
      end

      def record(node)
        unless node.elements.all? { |element| element.is_a?(Prism::AssocNode) }
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.write_a_hash_value_as_name"))
        end
        unless node.elements.all? { |element| element.key.is_a?(Prism::SymbolNode) && element.key.unescaped }
          return MapLiteral.new(node.elements.map { |element| [convert_node(element.key), convert_node(element.value)] }, node)
        end

        fields = {}
        node.elements.each do |element|

          name = element.key.unescaped.to_sym
          fail_at(element, Fmspec::Messages.t(:"invariant_ast.the_field_is_written_twice_in", name: name)) if fields.key?(name)

          fields[name] = convert_node(element.value)
        end
        RecordLiteral.new(fields, node)
      end

      # Set[a, ...]。受け手は定数 Set だけを読む。
      def set_literal?(node)
        node.receiver.is_a?(Prism::ConstantReadNode) && node.receiver.name == :Set && node.name == :[]
      end

      def set_literal(node)
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.a_block_cannot_be_given_to")) if node.block
        arguments = node.arguments&.arguments || []
        if arguments.any? { |argument| argument.is_a?(Prism::SplatNode) || argument.is_a?(Prism::KeywordHashNode) }
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.set_cannot_contain_a_splat_or"))
        end

        SetLiteral.new(arguments.map { |argument| convert_node(argument) }, node)
      end

      def local(node)
        if @arguments&.key?(node.name)
          argument, caller = @arguments.fetch(node.name)
          return within(caller) { convert_node(argument) }
        end
        return @bound.fetch(node.name) if @bound.key?(node.name)
        return @outer.fetch(node.name) if @outer.key?(node.name)
        return within(let_environment) { convert_node(@lets.fetch(node.name)) } if @lets.key?(node.name)
        if @locals&.key?(node.name)
          value, env = @locals.fetch(node.name)
          return within(env) { convert_node(value) }
        end
        return Expr.new({ "output" => {} }, @contract.fetch(:output)) if @out && node.name == @out

        if @next && node.name == @next
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.is_the_next_state_use_name", node: node.name, node3: node.name))
        end

        if @instances.key?(node.name)
          process, = @instances.fetch(node.name)
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.is_an_instance_of_process_use", node: node.name, process: process, node3: node.name))
        end

        if node.name == @parameter
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.is_the_state_use_name_for", node: node.name, node3: node.name))
        end
        return build_time(node) if @build_time&.defined?(node.name)

        fail_at(node, Fmspec::Messages.t(:"invariant_ast.the_local_variable_cannot_be_referenced", node: node.name))
      end

      # 構築時の値（ローカル変数か Ruby の定数の値）を、リテラルとして読む。
      def build_time(node)
        name = node.name
        constant = node.is_a?(Prism::ConstantReadNode)
        what = constant ? Fmspec::Messages.t(:"invariant_ast.constant", name: name) : Fmspec::Messages.t(:"invariant_ast.local_variable", name: name)
        case !constant && @build_time.assignment_problem(node)
        when :reassigned
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.is_assigned_more_than_once_so", what: what))
        when :unassigned
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.has_no_assignment_that_decides_its", what: what))
        when :conditional
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.the_assignment_to_is_inside_a", what: what))
        end

        value = constant ? @build_time.constant_value(name) : @build_time.value(name)
        if Placeholder === value # rubocop:disable Style/CaseEquality
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.holds_the_state_parameters_or_choices", what: what))
        end
        if value.is_a?(Types::Enum)
          # 型の書き方は、名前のシンボルの1通りにする（型[:ラベル] と forall(型) は使えない）。
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.holds_the_enum_write_a_quantifier", what: what, value: value.name, value3: value.name, value4: value.labels.first))
        end
        if value.is_a?(Types::Common)
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.holds_a_type_write_a_value", what: what))
        end

        literal, projection = built_literal(value, node)
        if literal.nil?
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.the_value_of_cannot_be_embedded", what: what, value: value.class))
        end
        @values[name.to_s] = projection
        literal
      end

      # 構築時の値のリテラルと、その射影。埋め込めない値なら nil。Set の要素は、Set の順に並べる。
      # Hash は、キーがシンボルで、値が Set と Hash 以外の埋め込める値の Record の値である。
      def built_literal(value, node)
        case value
        when Integer then [checked(node) { Expr.lift(value) }, { "integer" => value }]
        when true then [Expr.lift(true), { "true" => {} }]
        when false then [Expr.lift(false), { "false" => {} }]
        when nil then [Nothing.new(node), { "nil" => {} }]
        when Symbol then [Label.new(value, node), { "symbol" => value.to_s }]
        when ::Set
          items = value.to_a.map { |item| item.nil? || item.is_a?(::Set) || item.is_a?(Hash) ? nil : built_literal(item, node) }
          return if items.any?(&:nil?)

          [SetLiteral.new(items.map(&:first), node), { "set" => items.map(&:last) }]
        when Hash
          fields = value.map do |key, item|
            next if !key.is_a?(Symbol) || item.is_a?(::Set) || item.is_a?(Hash)

            [key, built_literal(item, node)]
          end
          return if fields.any? { |field| field.nil? || field.last.nil? }

          [RecordLiteral.new(fields.to_h { |key, (literal, _)| [key, literal] }, node),
           { "hash" => fields.map { |key, (_, projection)| [{ "symbol" => key.to_s }, projection] } }]
        end
      end

      def parentheses(node)
        body = node.body
        statements = body.is_a?(Prism::StatementsNode) ? body.body : [body].compact
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.write_a_single_expression_inside_parentheses")) unless statements.length == 1

        convert_node(statements.first)
      end

      def logical(node, operator)
        written = node.operator_loc.slice
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.cannot_be_used_use", written: written, operator: operator)) unless written == operator

        left = operand(node.left, :bool, operator)
        right = operand(node.right, :bool, operator)
        operator == "&&" ? left & right : left | right
      end

      def call(node)
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.cannot_be_used")) if node.safe_navigation?

        name = node.name
        return set_literal(node) if set_literal?(node)
        return migration_reference(node) if migration_reference?(node)
        return part_reference(node) if part_reference?(node)
        return reference(node) if state_reference?(node)
        return checked(node) { @builder.ast_reference(name, "next") } if next_reference?(node)
        return instance_reference(node) if instance_reference?(node)
        return instance_variable_reference(node) if instance_variable_reference?(node)
        return iteration(node) if iteration?(node)
        return function_call(node, *@function) if node.receiver.nil? && @function && name == @function.first
        if node.receiver.nil? && @unmeasured && name == @unmeasured.first
          # 展開する定義の本体の中（@limit がその定義の番号）からは、後の定義をそもそも呼べない。
          if @limit > @unmeasured.last
            fail_at(node, Fmspec::Messages.t(:"invariant_ast.a_definition_that_calls_itself_writes"))
          end
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.the_body_of_an_expanded_definition", name: name))
        end
        if node.receiver.nil? && (definition = @builder.ast_definition(name))
          return function_call(node, definition.name, definition.index, definition.types, definition.returns) if definition.is_a?(Function)

          return definition_call(node, definition)
        end
        return function(node) if node.receiver.nil?
        return negation(node) if name == :!
        return minus(node) if name == :-@
        return equality(node) if EQUALITY.key?(name)
        return arithmetic(node) if ARITHMETIC.key?(name) || ORDERING.key?(name)
        return index(node) if name == :[]
        return predicate(node) if PREDICATES.include?(name)
        return accessor(node) if ACCESSORS.include?(name)
        return collection_method(node) if COLLECTION_METHODS.key?(name)
        return inclusion(node) if name == :include?

        fail_at(node, Fmspec::Messages.t(:"invariant_ast.cannot_be_used_use_2", name: name, fetch: TRACING.fetch(name))) if TRACING.key?(name)
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.the_state_reference_takes_neither_arguments", parameter: @parameter, name: name)) if state?(node.receiver)
        if @arguments && plain_call?(node) && node.receiver.is_a?(Prism::LocalVariableReadNode) &&
           @arguments.key?(node.receiver.name)
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.a_definition_body_cannot_take_the", node: node.receiver.name, name: name, name3: name))
        end
        if name == :call && node.receiver.is_a?(Prism::LocalVariableReadNode)
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.a_lambda_cannot_be_called_to"))
        end
        if name == :value && node.arguments&.arguments&.length == 1
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.type_value_value_cannot_be_used"))
        end

        fail_at(node, Fmspec::Messages.t(:"invariant_ast.the_method_call_cannot_be_used", name: name, vocabulary: VOCABULARY))
      end

      # 定義の呼び出し `名前(引数, ...)`。定義の本体を、定義の引数を呼び出しの引数に結んだ環境で変換する。
      # 本体は閉じているので、本体の環境には、定義の引数と本体の中のブロックの引数のほかの名前はない。本体の構築時の値は、
      # 定義の位置で読む。引数は、参照した位置で、呼び出し側の環境（呼び出し側の構築時の値を含む）で変換する。
      def definition_call(node, definition)
        name = definition.name
        if @limit && definition.index >= @limit
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.a_definition_body_can_call_only", name: name))
        end
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.a_block_cannot_be_given_to_2", name: name)) if node.block
        arguments = arguments(node, definition.parameters.length)
        hygienic!(node)
        caller = environment
        # 本体の構築時の値は、定義の位置で読み、定義の記録に残す（展開する前にリテラルにする値）。
        body = [{}, {}, {}, nil, nil, nil, definition.parameters.zip(arguments.map { |a| [a, caller] }).to_h,
                definition.index, definition.build_time, definition.values, {}]
        value = within(body) { convert_node(definition.body) }
        definition.used = true
        value
      end

      # 再帰的な定義の呼び出し `名前(引数, ...)`。IR の関数の呼び出しになる。引数は、定義の引数の型の式にする。
      def function_call(node, name, index, types, returns)
        if @limit && index >= @limit
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.a_definition_body_can_call_only_2", name: name))
        end
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.a_block_cannot_be_given_to_2", name: name)) if node.block
        arguments = arguments(node, types.length).zip(types).map do |argument, (parameter, type)|
          typed(argument, type.kind, Fmspec::Messages.t(:"invariant_ast.parameter_of_definition", name: name, parameter: parameter)).node
        end
        Expr.new({ "call" => { "fn" => name.to_s, "args" => arguments } }, returns.kind)
      end

      # 展開で名前が捕まらないこと（中核の `hygienic`）。射影の上で、中核と同じ展開をして確かめる。
      # 再帰的な定義は展開しないので、展開する定義の列に入れない。
      def hygienic!(node)
        definitions = @builder.ast_definitions
        definitions = definitions.first(@limit) if @limit
        Expansion.expand(Projection.node(node), definitions.grep(Definition).map(&:projection))
      rescue Expansion::Capture => e
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.expanding_definition_makes_the_block_parameter", e: e.definition, e3: e.name, e4: e.name))
      end

      # 名前を解決する環境。`@build_time` と `@values` は、構築時の値を読む位置と、読んだ値の記録である。展開する定義の
      # 本体を変換する間は、定義の位置のものに替える。
      ENVIRONMENT = %i[@bound @outer @instances @parameter @next @out @arguments @limit @build_time @values @locals].freeze

      # 名前を解決する環境。
      def environment = ENVIRONMENT.map { |variable| instance_variable_get(variable) }

      # expr の本体を変換する環境。操作のブロックの直下と同じで、束縛変数も遷移後の状態も見えない。
      def let_environment
        top = { :@bound => {}, :@outer => @outer, :@instances => {}, :@parameter => @state, :@build_time => @build_time,
                :@values => @values, :@locals => {} }
        ENVIRONMENT.map { |variable| top[variable] }
      end

      def within(env)
        saved = environment
        ENVIRONMENT.zip(env).each { |variable, value| instance_variable_set(variable, value) }
        yield
      ensure
        ENVIRONMENT.zip(saved).each { |variable, value| instance_variable_set(variable, value) }
      end

      def state?(node) = node.is_a?(Prism::LocalVariableReadNode) && node.name == @parameter

      # 遷移契約の `t.name` の形。`t` は遷移後の状態を指すブロックの引数。
      def next_reference?(node)
        @next && node.receiver.is_a?(Prism::LocalVariableReadNode) && node.receiver.name == @next && plain_call?(node)
      end

      # 引数もブロックも括弧もない、`受け手.name` の形。
      def plain_call?(node)
        node.call_operator_loc&.slice == "." && node.arguments.nil? && node.opening_loc.nil? && node.block.nil?
      end

      # `s.name` の形。
      def state_reference?(node) = state?(node.receiver) && plain_call?(node)

      def reference(node)
        checked(node) { @builder.ast_reference(node.name) }
      end

      # 合成したモデルの `s.接頭辞.名前` の形。各モデルの状態変数 `接頭辞.名前` を指す。
      def part_reference?(node)
        receiver = node.receiver
        receiver.is_a?(Prism::CallNode) && state_reference?(receiver) && @builder.ast_part?(receiver.name) &&
          node.name.match?(/\A[a-z_]\w*\z/)
      end

      def part_reference(node)
        prefix = node.receiver.name
        unless plain_call?(node)
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.the_state_of_a_composed_model", prefix: prefix, node: node.name))
        end

        checked(node) { @builder.ast_part_reference(prefix, node.name) }
      end

      # `s.移行.phase`、`s.移行.during(:段階, ...)`、`s.移行.reached(:段階)` の形。
      def migration_reference?(node)
        receiver = node.receiver
        receiver.is_a?(Prism::CallNode) && state_reference?(receiver) && @builder.ast_migration?(receiver.name)
      end

      def migration_reference(node)
        migration = node.receiver.name
        usage = Fmspec::Messages.t(:"invariant_ast.the_phase_of_migration_is_referenced", migration: migration, migration3: migration, migration4: migration, migration5: migration)
        fail_at(node, usage) if node.block
        arguments = node.arguments&.arguments || []
        phases = arguments.map { |argument| argument.is_a?(Prism::SymbolNode) ? argument.unescaped.to_sym : nil }
        valid = case node.name
                when :phase then arguments.empty?
                when :during then !arguments.empty? && phases.all?
                when :reached then arguments.length == 1 && phases.all?
                else false
                end
        fail_at(node, usage) unless valid

        reference = @builder.ast_migration(migration)
        checked(node) { node.name == :phase ? reference.phase : reference.public_send(node.name, *phases) }
      end

      # `s.プロセス[番号].name` の形。番号は、整数リテラル、プロセスのブロックの引数（自分の番号）、整数の構築時の値で書く。
      def instance_reference?(node)
        receiver = node.receiver
        plain_call?(node) && receiver.is_a?(Prism::CallNode) && receiver.name == :[] &&
          receiver.receiver.is_a?(Prism::CallNode) && state_reference?(receiver.receiver) &&
          @builder.ast_process?(receiver.receiver.name)
      end

      def instance_reference(node)
        subscript = node.receiver
        process = subscript.receiver.name
        bracket!(subscript)
        number = arguments(subscript, 1).first
        checked(node) { @builder.ast_instance_reference(process, instance_number(number, process), node.name) }
      end

      # インスタンスの番号。
      def instance_number(number, process)
        integer_value(number, Fmspec::Messages.t(:"invariant_ast.write_the_instance_index_of_process", process: process))
      end

      # インスタンスの番号と量化の範囲の両端に書く整数（中核の `instance_number`）。整数リテラルか、値が整数に決まる
      # ローカル変数（ブロックの引数と expr の名前を除く）か、値が整数の Ruby の定数で書く。
      def integer_value(node, message)
        return node.value if node.is_a?(Prism::IntegerNode)

        value = case node
                when Prism::LocalVariableReadNode
                  fail_at(node, message) if [@arguments, @bound, @lets].any? { |names| names&.key?(node.name) }
                  local(node)
                when Prism::ConstantReadNode
                  fail_at(node, message) unless @build_time
                  fail_at(node, Fmspec::Messages.t(:"invariant_ast.constant_is_not_defined", node: node.name)) unless @build_time.constant?(node.name)
                  build_time(node)
                else
                  fail_at(node, message)
                end
        literal = value.is_a?(Expr) ? value.node : nil
        fail_at(node, message) unless literal.is_a?(Hash) && literal.keys == ["int"]

        literal.fetch("int")
      end

      # `w.name` の形。`w` は、インスタンスをたどるブロックの引数。
      def instance_variable_reference?(node)
        receiver = node.receiver
        plain_call?(node) && receiver.is_a?(Prism::LocalVariableReadNode) && @instances.key?(receiver.name)
      end

      def instance_variable_reference(node)
        process, id = @instances.fetch(node.receiver.name)
        checked(node) { @builder.ast_instance_reference(process, id, node.name) }
      end

      # `s.プロセス.all? { ... }`、`any?`、`count` の形。
      def iteration?(node)
        receiver = node.receiver
        ITERATIONS.include?(node.name) && receiver.is_a?(Prism::CallNode) && state_reference?(receiver) &&
          @builder.ast_process?(receiver.name)
      end

      # インスタンスの数だけ本体を並べる。ブロックは実行せず、本体をインスタンスごとに変換する。
      def iteration(node)
        process = node.receiver.name
        block = node.block
        unless block.is_a?(Prism::BlockNode) && node.call_operator_loc&.slice == "."
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.attach_a_block_that_takes_the", node: node.name, parameter: @parameter, process: process, node3: node.name))
        end

        arguments(node, 0, block: true)
        names = parameters(block, 1..2) { Fmspec::Messages.t(:"invariant_ast.the_block_takes_the_instance_and") }
        fresh!(block, names)
        instance, number = names
        bodies = (0...@builder.ast_process_count(process)).map do |id|
          @instances[instance] = [process, id]
          @bound[number] = Expr.lift(id) if number
          operand(body_of(block), :bool, Fmspec::Messages.t(:"invariant_ast.body_of_2", node: node.name))
        ensure
          @instances.delete(instance)
          @bound.delete(number)
        end

        case node.name
        when :all? then Functions.all(*bodies)
        when :any? then Functions.any(*bodies)
        when :count then bodies.map { |body| Functions.ite(body, 1, 0) }.reduce(:+)
        end
      end

      def function(node)
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.decreases_can_be_written_only_at")) if node.name == DECREASES
        handler = FUNCTIONS[node.name]
        return send(handler, node) if handler

        fail_at(node, Fmspec::Messages.t(:"invariant_ast.the_call_cannot_be_used_ruby", node: node.name, vocabulary: VOCABULARY))
      end

      # 式として書いた if/elsif/else と、条件演算子 c ? a : b。IR の ite になる。
      def conditional(node)
        if node.if_keyword_loc&.slice == "if" && node.end_keyword_loc.nil?
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.a_postfix_if_cannot_be_used"))
        end
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.write_else_in_if_an_if")) if node.subsequent.nil?
        on_true, on_false = Conditional.branches(node)
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.each_branch_of_if_is_a")) unless on_true && on_false
        c = expression(node.predicate)
        a = convert_node(on_true)
        b = convert_node(on_false)
        # 型の決まらないリテラル（Enum のラベル、Tuple の値）の枝は、もう一方の枝の型で読む。
        return Branches.new(c, a, b, node) unless a.is_a?(Expr) || b.is_a?(Expr)

        a = elaborate(a, b.kind) unless a.is_a?(Expr)
        b = elaborate(b, a.kind) unless b.is_a?(Expr)
        checked(node) { Functions.ite(c, a, b) }
      end

      # n項の論理演算 all(a, b, c, ...) と any(...)。1つの演算の書き方を1つにするため、引数は3個以上にする。
      # 2個なら && と || で、1個なら式そのもので書く。
      def junction(node)
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.takes_no_block", node: node.name)) if node.block
        list = node.arguments&.arguments || []
        if list.any? { |argument| argument.is_a?(Prism::SplatNode) || argument.is_a?(Prism::KeywordHashNode) }
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.splats_and_keyword_arguments_cannot_be"))
        end
        if list.length < 3
          pair = node.name == :all ? "&&" : "||"
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.takes_three_or_more_arguments_got", node: node.name, list: list.length, pair: pair))
        end
        operands = list.map { |argument| operand(argument, :bool, node.name.to_s) }
        node.name == :all ? Functions.all(*operands) : Functions.any(*operands)
      end

      def implication(node)
        premise, conclusion = arguments(node, 2)
        operand(premise, :bool, "implies").implies(operand(conclusion, :bool, "implies"))
      end

      # `some(式)`。引数が型の決まらないリテラル（`some(:alice)` など）なら、相手の Option の型で読む。
      def some(node)
        value = convert_node(arguments(node, 1).first)
        value.is_a?(Expr) ? Functions.some(value) : SomeLiteral.new(value, node)
      end

      # 定数の参照 `const(:名前)`。IR の const になる。
      def constant_reference(node)
        symbol = arguments(node, 1).first
        unless symbol.is_a?(Prism::SymbolNode) && symbol.unescaped
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.const_takes_a_symbol_literal_naming"))
        end

        checked(node) { @builder.ast_constant(symbol.unescaped.to_sym) }
      end

      # `forall(範囲) { |x| 式 }` と `exists(範囲) { |x| 式 }`。ブロックは実行せず、本体を束縛変数の式とともに変換する。
      def quantifier(node)
        block = node.block
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.attach_a_block_that_takes_the_2", node: node.name)) unless block.is_a?(Prism::BlockNode)

        domain = arguments(node, 1, block: true).first
        variable = parameter(block)
        fresh!(block, [variable])
        if @open.include?(variable)
          fail_at(block, Fmspec::Messages.t(:"invariant_ast.the_bound_variable_would_end_up", variable: variable))
        end

        body = lambda do |bound|
          @bound[variable] = bound
          @open.push(variable)
          operand(body_of(block), :bool, Fmspec::Messages.t(:"invariant_ast.body_of_2", node: node.name))
        ensure
          @open.pop if @open.last == variable
          @bound.delete(variable)
        end
        if type_form?(domain)
          type = domain_type(domain)
          Expr.quantify(node.name.to_s, { "type" => type.to_ir }, type, body)
        else
          over = expression(domain)
          unless [Types::SetOf, Types::MapOf, Types::ListOf].any? { |collection| over.kind.is_a?(collection) }
            fail_at(domain, Fmspec::Messages.t(:"invariant_ast.the_range_of_must_be_the", node: node.name, kind_name: Types.kind_name(over.kind)))
          end

          node.name == :forall ? over.all?(&body) : over.any?(&body)
        end
      end

      # 量化の範囲の型の書き方。Enum の名前のシンボルか、受け手とブロックのない int、bool、option の呼び出し。
      def type_form?(node)
        node.is_a?(Prism::SymbolNode) ||
          (node.is_a?(Prism::CallNode) && node.receiver.nil? && node.block.nil? && TYPE_NAMES.include?(node.name))
      end

      # 量化の範囲の型。`int(下限..上限)` と `int(下限...終わり)` の両端は、整数リテラル、プロセスのブロックの引数、整数の構築時の値で書く。
      # option の中は、入れ子のない型（Enum の名前、bool、int）に限る。
      def domain_type(node, nested: false)
        return enum_type(node) if node.is_a?(Prism::SymbolNode)

        usage = Fmspec::Messages.t(:"invariant_ast.write_the_type_of_a_quantifier")
        fail_at(node, usage) unless type_form?(node) && !node.safe_navigation?
        case node.name
        when :bool
          arguments(node, 0)
          Types::BOOL
        when :int
          range = arguments(node, 1).first
          unless range.is_a?(Prism::RangeNode) && range.left && range.right
            fail_at(range, Fmspec::Messages.t(:"invariant_ast.write_an_int_range_as_low"))
          end
          low, high = [range.left, range.right].map { |bound| type_bound(bound) }
          begin
            Types.int_range(low, high, range.exclude_end?)
          rescue BuildError => e
            fail_at(range, Fmspec::Messages.t(:"invariant_ast.int_range", e: e.message))
          end
        else
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.option_cannot_contain_option")) if nested
          Types::Option.new(domain_type(arguments(node, 1).first, nested: true))
        end
      end

      # 型の範囲の端。インスタンスの番号と同じく、値が整数に決まるものに限る。
      def type_bound(bound)
        integer_value(bound, Fmspec::Messages.t(:"invariant_ast.write_both_ends_of_an_int"))
      end

      def enum_type(node)
        name = label(node).value
        @builder.enums[name] or fail_at(node, Fmspec::Messages.t(:"invariant_ast.enum_is_not_declared", name: name))
      end

      # 単項のマイナス `-a`。0 からの引き算にする。
      def minus(node)
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.write_as_a_prefix_operator_e")) if node.call_operator_loc

        arguments(node, 0)
        Expr.binary("sub", 0, operand(node.receiver, :int, "-"), :int, :int)
      end

      def negation(node)
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.not_cannot_be_used_use")) unless node.message_loc&.slice == "!"
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.write_as_a_prefix_operator_e_2")) if node.call_operator_loc

        arguments(node, 0)
        operand(node.receiver, :bool, "!").not_
      end

      def equality(node)
        operator!(node)
        left = convert_node(node.receiver)
        right = convert_node(arguments(node, 1).first)
        unless left.is_a?(Expr) || right.is_a?(Expr)
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.when_both_sides_are_literals_of"))
        end

        left = elaborate(left, right.kind) unless left.is_a?(Expr)
        right = elaborate(right, left.kind) unless right.is_a?(Expr)
        checked(node) { node.name == :== ? left.eq(right) : left.ne(right) }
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

      # `x[k]`。受け手の型で、添字の読み方が決まる。
      def index(node)
        bracket!(node)
        key = arguments(node, 1).first
        receiver = expression(node.receiver)
        case receiver.kind
        when Types::MapOf then checked(node) { receiver[typed(key, receiver.kind.key.kind, Fmspec::Messages.t(:"invariant_ast.key_of_map"))] }
        when Types::ListOf then checked(node) { receiver[typed(key, :int, Fmspec::Messages.t(:"invariant_ast.index_of_list"))] }
        when Types::RecordKind
          fail_at(key, Fmspec::Messages.t(:"invariant_ast.write_a_record_field_as_a")) unless key.is_a?(Prism::SymbolNode)

          checked(node) { receiver[label(key).value] }
        when Types::TupleKind
          fail_at(key, Fmspec::Messages.t(:"invariant_ast.write_the_index_of_a_tuple")) unless key.is_a?(Prism::IntegerNode)

          checked(node) { receiver[key.value] }
        else
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.is_used_on_tuple_record_list", kind_name: Types.kind_name(receiver.kind)))
        end
      end

      def predicate(node)
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.takes_neither_arguments_nor_a_block", node: node.name)) unless plain_call?(node)

        receiver = expression(node.receiver)
        checked(node) do
          case node.name
          when :some? then receiver.some?
          when :none? then receiver.none?
          when :empty? then receiver.empty?
          end
        end
      end

      # `c.size` など、引数のない複合型のメソッド。意味は式の API（Expr）のメソッドと同じ。
      def accessor(node)
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.takes_neither_arguments_nor_a_block", node: node.name)) unless plain_call?(node)

        receiver = expression(node.receiver)
        checked(node) { receiver.public_send(node.name) }
      end

      # `m.put(k, v)` など、引数を取る複合型のメソッド。引数の型の決まらないリテラル（Enum のラベル、Tuple の値）は、
      # 式の API が受け手の型から読む。
      def collection_method(node)
        unless node.call_operator_loc&.slice == "."
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.write_as_receiver_arg", node: node.name, node3: node.name))
        end

        receiver = expression(node.receiver)
        kinds = argument_kinds(node.name, receiver.kind)
        values = arguments(node, COLLECTION_METHODS.fetch(node.name)).each_with_index.map do |argument, i|
          value = convert_node(argument)
          next value if value.is_a?(Expr)

          kinds && kinds[i] ? elaborate(value, kinds[i]) : raw(value)
        end
        checked(node) { receiver.public_send(node.name, *values) }
      end

      # 複合型のメソッドの引数の型。型の決まらないリテラル（if も含む）は、この型で読む。
      # 受け手の型にないメソッドは nil にし、式の API の誤りの報告に任せる。
      def argument_kinds(name, kind)
        case kind
        when Types::MapOf
          { put: [kind.key.kind, kind.value.kind], key?: [kind.key.kind], delete: [kind.key.kind] }[name]
        when Types::SetOf
          return [kind] if %i[union intersection difference subset?].include?(name)

          [kind.elem.kind] if %i[add delete].include?(name)
        when Types::ListOf then [kind.elem.kind] if name == :push
        end
      end

      # `min(a, b)` と `max(a, b)`。ite と比較の式になる。
      def extremum(node)
        left, right = arguments(node, 2)
        a = operand(left, :int, node.name)
        b = operand(right, :int, node.name)
        checked(node) { node.name == :min ? Functions.min(a, b) : Functions.max(a, b) }
      end

      def inclusion(node)
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.write_include_as_receiver_include_value")) unless node.call_operator_loc&.slice == "."

        value = arguments(node, 1).first
        receiver = expression(node.receiver)
        kind = receiver.kind
        unless kind.is_a?(Types::SetOf) || kind.is_a?(Types::ListOf)
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.include_is_used_on_set_of", kind_name: Types.kind_name(kind)))
        end

        checked(node) { receiver.include?(typed(value, kind.elem.kind, Fmspec::Messages.t(:"invariant_ast.argument_of_include"))) }
      end

      # 型を確かめたオペランド。型の誤りは、書いた演算子の名前で、オペランドの位置に報告する。
      def operand(node, kind, operator)
        value = expression(node)
        checked(node) { value.expect(kind, operator.to_s) }
      end

      # 演算子は演算子の構文で書く。`s.n.+(1)` のようなメソッド呼び出しの形は受け付けない。
      def operator!(node)
        return if node.call_operator_loc.nil?

        fail_at(node, Fmspec::Messages.t(:"invariant_ast.write_as_an_operator_e_g", node: node.name, node3: node.name))
      end

      # 添字は `x[k]` の形で書く。
      def bracket!(node)
        return if node.call_operator_loc.nil? && node.opening_loc&.slice == "["

        fail_at(node, Fmspec::Messages.t(:"invariant_ast.write_as_x_k"))
      end

      # 位置引数の並び。`block:` が真のときだけ、ブロックを付けられる。
      def arguments(node, count, block: false)
        fail_at(node, Fmspec::Messages.t(:"invariant_ast.takes_no_block", node: node.name)) if node.block && !block

        list = node.arguments&.arguments || []
        if list.any? { |argument| argument.is_a?(Prism::SplatNode) || argument.is_a?(Prism::KeywordHashNode) }
          fail_at(node, Fmspec::Messages.t(:"invariant_ast.splats_and_keyword_arguments_cannot_be"))
        end
        return list if list.length == count

        fail_at(node, Fmspec::Messages.t(:"invariant_ast.takes_argument_s_got", node: node.name, count: count, list: list.length))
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
