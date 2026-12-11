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
      lines << Fmspec::Messages.t(:"binding_scaffold.binding_scaffold_for_replace_each_todo", model: model.name)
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
      body = [Fmspec::Messages.t(:"binding_scaffold.todo_build_the_initial_state_of", initial: initial.join(', '))]
      body << "    raise NotImplementedError, \"TODO: setup\""
      ["  setup do #{block}".rstrip, *body, "  end", ""]
    end

    def process_lines(model, rails)
      model.processes.flat_map do |name, info|
        crash = info[:crash] ? ", crash: #{info[:crash].inspect}" : ""
        lines = [Fmspec::Messages.t(:"binding_scaffold.process_instance_s", name: name, info: info[:count], crash: crash)]
        lines << "  process #{name.inspect} do"
        lines << Fmspec::Messages.t(:"binding_scaffold.without_a_setup_steps_receive_a") if rails
        info[:steps].each { |step| lines << "    step(#{step.inspect}) { |i| raise NotImplementedError, \"TODO: #{name}.#{step}\" }" }
        lines << Fmspec::Messages.t(:"binding_scaffold.crash_i_raise_notimplementederror_todo_crash", name: name) if info[:crash]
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
        notes << Fmspec::Messages.t(:"binding_scaffold.parameters", params: params.join(', ')) unless params.empty?
        notes << Fmspec::Messages.t(:"binding_scaffold.choices_can_be_injected_with_inject", choices: choices.join(', ')) unless choices.empty?
        injected = action["choices"].map { |c| c["name"] }
        keywords = (action["params"].map { |p| p["name"] } + injected).map { |name| "#{name}:" }.join(", ")
        block = keywords.empty? ? "|c|" : "|c, #{keywords}|"
        inject = injected.empty? ? "" : ", inject: [#{injected.map { |name| name.to_sym.inspect }.join(', ')}]"
        [*(notes.empty? ? [] : [Fmspec::Messages.t(:"binding_scaffold.action_notes", name: action["name"], notes: notes.join(Fmspec::Messages.t(:"common.list_separator")))]),
         "  command(#{action['name'].to_sym.inspect}#{inject}) { #{block} raise NotImplementedError, \"TODO: #{action['name']}\" }",
         ""]
      end
    end

    def observe_lines(ir, model)
      ghosts = model.ghosts.map(&:to_s)
      lines = [Fmspec::Messages.t(:"binding_scaffold.observe_state_variables_a_state_variable")]
      observable_states(ir, model).each do |state|
        note = ghosts.include?(state["name"]) ? Fmspec::Messages.t(:"binding_scaffold.ghost_observe_it_from_a_record") : ""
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
