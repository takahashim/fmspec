# frozen_string_literal: true

module Fmspec
  # 仕様から、binding の雛形を作る（docs/dsl.md の「実装との適合性検査」）。
  #
  # 仕様の状態変数、操作、プロセスのステップを、実装に結合する場所として並べる。本体は `raise NotImplementedError` で、
  # 書き忘れた箇所は、実行すると失敗する（黙って通らない）。操作の結合し忘れは、`bind` が `BuildError` で指摘する。
  module BindingScaffold
    module_function

    # `model` の binding の雛形のソースを返す。`const` は、仕様を入れた定数の名前。
    # `rails` が真なら `Fmspec::Rails.bind` の形（fmspec-rails）、偽なら `Model#bind` の形にする。
    def render(model, const: nil, rails: false)
      ir = model.to_ir
      const ||= model.name.to_s.split(/[^A-Za-z0-9]+/).map(&:capitalize).join
      lines = []
      lines << "# #{model.name} の binding の雛形。TODO を、実装の呼び出しに書き換える。"
      lines << (rails ? "#{header(const)} = Fmspec::Rails.bind(#{const}, records: :all, isolation: :deletion, time: false) do" : "#{header(const)} = #{const}.bind do")
      lines.concat(setup_lines(ir, model, rails))
      lines.concat(process_lines(model, rails))
      lines.concat(command_lines(ir, model))
      lines.concat(observe_lines(ir, model))
      lines << "end"
      "#{lines.join("\n")}\n"
    end

    def header(const) = "#{const.to_s.gsub(/([a-z0-9])([A-Z])/, '\1_\2').downcase}_binding"

    def setup_lines(ir, model, rails)
      initial = observable_states(ir, model).map { |s| "#{s['name']} = #{format_json(s['initial'] || s['initial_in'])}" }
      block = rails ? "|c|" : ""
      body = ["    # TODO: 仕様の初期状態を作る。初期値: #{initial.join(', ')}"]
      body << "    raise NotImplementedError, \"TODO: setup\""
      ["  setup do #{block}".rstrip, *body, "  end", ""]
    end

    def process_lines(model, rails)
      model.processes.flat_map do |name, info|
        crash = info[:crash] ? ", crash: #{info[:crash].inspect}" : ""
        lines = ["  # プロセス #{name}（インスタンス #{info[:count]} 個#{crash}）"]
        lines << "  process #{name.inspect} do"
        lines << "    # setup を書かなければ、ステップに Fmspec::Rails::Instance が渡る（`i[:名前]`、`i.context`、`i.id`）" if rails
        info[:steps].each { |step| lines << "    step(#{step.inspect}) { |i| raise NotImplementedError, \"TODO: #{name}.#{step}\" }" }
        lines << "    crash { |i| raise NotImplementedError, \"TODO: #{name} の crash\" }" if info[:crash]
        lines << "  end"
        lines << ""
      end
    end

    def command_lines(ir, model)
      process_actions = model.processes.keys.map { |name| /\A#{Regexp.escape(name.to_s)}\[\d+\]\./ }
      ir["actions"].reject { |a| process_actions.any? { |re| re.match?(a["name"]) } }.flat_map do |action|
        params = action["params"].map { |p| "#{p['name']} (#{type_text(p['type'])})" }
        choices = action["choices"].map { |c| "#{c['name']} (#{type_text(c['type'])})" }
        notes = []
        notes << "引数: #{params.join(', ')}" unless params.empty?
        notes << "内部選択: #{choices.join(', ')}（inject: で注入できる）" unless choices.empty?
        keywords = action["params"].map { |p| "#{p['name']}:" }.join(", ")
        block = keywords.empty? ? "|c|" : "|c, #{keywords}|"
        [*(notes.empty? ? [] : ["  # #{action['name']} — #{notes.join('、')}"]),
         "  command(#{action['name'].to_sym.inspect}) { #{block} raise NotImplementedError, \"TODO: #{action['name']}\" }",
         ""]
      end
    end

    def observe_lines(ir, model)
      ghosts = model.ghosts.map(&:to_s)
      lines = ["  # 状態変数の観測。観測しない状態変数は、省略できる（部分観測）。"]
      observable_states(ir, model).each do |state|
        note = ghosts.include?(state["name"]) ? "  # ghost: 実装の記録から観測する" : ""
        lines << "  observe(#{state['name'].to_sym.inspect}) { |c| raise NotImplementedError, \"TODO: #{state['name']}\" }#{note}"
      end
      lines
    end

    # 利用者が観測する状態変数。プロセスのプログラムカウンタとローカル変数、有界応答性のモニタは除く。
    def observable_states(ir, model)
      owned = model.processes.keys.map { |name| /\A#{Regexp.escape(name.to_s)}\[\d+\]\./ }
      ir["states"].reject { |s| owned.any? { |re| re.match?(s["name"]) } || s["name"].end_with?(".elapsed") }
    end

    def type_text(type)
      case type
      when Hash
        key, value = type.first
        case key
        when "int" then "#{value['min']}..#{value['max']}"
        when "enum" then "enum #{value}"
        else type.keys.first.to_s
        end
      else type.to_s
      end
    end

    def format_json(value)
      return value.to_s unless value.is_a?(Hash) && value.size == 1

      key, inner = value.first
      case key
      when "int", "bool" then inner.to_s
      when "enum" then inner.is_a?(Hash) ? inner["variant"].to_s : inner.to_s
      else value.to_s
      end
    end
  end
end
