# frozen_string_literal: true

require_relative "test_helper"
require_relative "support/action_rewrite"
require "fmspec"
require "tmpdir"

# examples/ の action と step の guard と update を、AST版（guard_ast、update_ast）に機械的に書き直し、
# 元のトレーシング版と比べる（docs/plans/action_ast_rewrite.md の「例の書き直しと比較」）。
#
# 書き直せるブロック（test/support/action_rewrite.rb）を1つずつ書き直して読み込み、次を確かめる。
# - 書き直したブロックの構文木とIRの対応の記録が、すべて verified になる。
# - 操作と遷移契約のIRが、元のモデルと一致する。量化の束縛変数の名前（トレーシング版は通し番号で作る）と、
#   整数のリテラルどうしの演算（トレーシング版は Ruby が計算する。AST版は演算のまま残す）はそろえてから比べる。
#
# AST版でまだ書けないブロックは GAPS に、拒否の理由とあわせて挙げる。
class ActionAstExamplesTest < Minitest::Test
  EXAMPLES = File.expand_path("../examples", __dir__)

  # クラッシュの例は、モジュールの define に渡す変種ごとにモデルを作る。
  CRASH = {
    "crash/discarded_job.rb" => [:DiscardedJob, [[:bounded_faults], [:retries], [:after_discard]]],
    "crash/double_charge.rb" => [:DoubleCharge, [[:naive], [:idempotent]]],
    "crash/outbox.rb" => [:Outbox, [[:outbox], [:dedup]]],
    "crash/queue_worker.rb" => [:QueueWorker, [[]]]
  }.freeze

  LAMBDA = /メソッド呼び出し call は使えません/
  # AST版でまだ書けないブロック。[ファイル, ブロックの名前] から、拒否の理由へ。
  GAPS = {
    # ヘルパーの lambda（式に名前を付ける書き方は未定）。
    ["tlaplus/models/inner_fifo.rb", "s_send"] => LAMBDA,
    ["tlaplus/models/inner_fifo.rb", "buf_rcv"] => LAMBDA,
    ["tlaplus/models/inner_fifo.rb", "buf_send"] => LAMBDA,
    ["tlaplus/models/inner_fifo.rb", "r_rcv"] => LAMBDA,
    ["tlaplus/models/sliding_puzzles.rb", ':"move_tall_#{tag}"'] => LAMBDA,
    ["tlaplus/models/sliding_puzzles.rb", ':"move_unit_#{tag}"'] => LAMBDA,
    ["tlaplus/models/sliding_puzzles.rb", ':"move_square_#{tag}"'] => LAMBDA,
    ["tlaplus/models/sliding_puzzles.rb", ':"move_wide_#{tag}"'] => LAMBDA,
    ["tlaplus/models/german_data.rb", "send_req"] => LAMBDA,
    ["tlaplus/models/german_data.rb", "recv_req"] => LAMBDA,
    ["tlaplus/models/german_data.rb", "send_inv"] => LAMBDA,
    # Ruby の定数。
    ["crash/queue_worker.rb", "handle"] => /Ruby の定数は参照できません/,
    ["tlaplus/models/dining_philosophers.rb", "take_left"] => /Ruby の定数は参照できません/,
    # ite の枝の Enum のラベルに型が付かない。
    ["tlaplus/models/ewd840.rb", "pass_token"] => /Enum のラベル :black は、相手から型が決まる場所/,
    ["tlaplus/models/ewd840.rb", "send_msg"] => /Enum のラベル :black は、相手から型が決まる場所/,
    # Record のリテラル。
    ["tlaplus/models/channel.rb", "send"] => /使えない構文です（HashNode）/,
    ["tlaplus/models/channel.rb", "rcv"] => /使えない構文です（HashNode）/,
    ["tlaplus/models/german_data.rb", "store"] => /使えない構文です（HashNode）/,
    # Set のリテラル（Set[...]）。
    ["tlaplus/models/two_phase.rb", "tm_commit"] => /\[\] の引数は1個です/,
    # 型[:ラベル]（型を入れたローカル変数）。
    ["tlaplus/models/german_control.rb", "send_req"] => /ローカル変数 req の値（Fmspec::Types::Enum）は埋め込めません/,
    ["tlaplus/models/german_control.rb", "send_gnt"] => /ローカル変数 msg2 の値（Fmspec::Types::Enum）は埋め込めません/,
    ["tlaplus/models/german_control.rb", "recv_gnt"] => /ローカル変数 cache_state の値（Fmspec::Types::Enum）は埋め込めません/,
    # forall(型) は、AST版では forall(:型の名前) と書く。
    ["tlaplus/models/t_commit.rb", "decide_commit"] => /ローカル変数 rm の値（Fmspec::Types::Enum）は埋め込めません/,
    ["tlaplus/models/t_commit.rb", "decide_abort"] => /ローカル変数 rm の値（Fmspec::Types::Enum）は埋め込めません/,
    # Set を入れたローカル変数。
    ["tlaplus/models/bakery.rb", "e1"] => /ローカル変数 others の値（Set）は埋め込めません/,
    ["tlaplus/models/bakery.rb", "e4"] => /ローカル変数 others の値（Set）は埋め込めません/,
    # 型.value(値)。
    ["tlaplus/models/german_data.rb", "recv_inv_ack"] => /メソッド呼び出し value は使えません/
  }.freeze

  @namespaces = 0
  class << self
    attr_accessor :namespaces
  end

  Dir[File.join(EXAMPLES, "**/*.rb")].sort.each do |path|
    file = path.delete_prefix("#{EXAMPLES}/")
    next if ActionRewrite.units(File.read(path, encoding: Encoding::UTF_8)).empty?

    define_method(:"test_#{file.delete_suffix('.rb').tr('/', '_')}") { compare(file) }
  end

  def test_every_gap_is_a_rewritable_block
    keys = Dir[File.join(EXAMPLES, "**/*.rb")].flat_map do |path|
      file = path.delete_prefix("#{EXAMPLES}/")
      keys_of(ActionRewrite.units(File.read(path, encoding: Encoding::UTF_8))).map { |key| [file, key] }
    end
    assert_empty GAPS.keys - keys
  end

  private

  def compare(file)
    source = File.read(File.join(EXAMPLES, file), encoding: Encoding::UTF_8)
    before = load_models(file, source).map { |model| canonical(model) }
    keys_of(ActionRewrite.units(source)).each_with_index do |key, index|
      rewritten = ActionRewrite.rewrite(source, index)
      gap = GAPS[[file, key]]
      if gap
        error = assert_raises(Fmspec::BuildError, "#{file} #{key}") { load_models(file, rewritten) }
        assert_match gap, error.message
        next
      end

      after = load_models(file, rewritten)
      after.each { |model| assert(model.ast_checks.values.all?("verified"), "#{file} #{key}: #{model.ast_checks}") }
      assert_equal before, after.map { |model| canonical(model) }, "#{file} #{key}"
    end
  end

  # ブロックの名前。同じファイルに同じ名前のブロックが複数あれば、2つ目から "名前#番号" にする。
  def keys_of(units)
    seen = Hash.new(0)
    units.map do |unit|
      seen[unit.name] += 1
      seen[unit.name] == 1 ? unit.name : "#{unit.name}##{seen[unit.name]}"
    end
  end

  # 例のソースを読み込み、比べるモデルの列を返す。例のモジュールは、読み込むたびに別の名前にする。
  def load_models(file, source)
    namespace = "CrashExamplesActionAst#{self.class.namespaces += 1}"
    source = source.gsub("CrashExamples", namespace)
    Dir.mktmpdir("fmspec-action-ast-examples") do |directory|
      path = File.join(directory, File.basename(file))
      File.write(path, source)
      result = eval(source, TOPLEVEL_BINDING, path) # rubocop:disable Security/Eval
      next [result] unless CRASH.key?(file)

      example, variants = CRASH.fetch(file)
      variants.map { |arguments| Object.const_get(namespace).const_get(example).define(*arguments) }
    end
  end

  # 操作と遷移契約のIR。ソースの位置を除き、量化の束縛変数の名前を操作ごとの出現順の番号にし、整数のリテラルどうしの
  # 演算を計算する。
  def canonical(model)
    model.to_ir.slice("actions", "contracts").transform_values do |items|
      items.map { |item| normalize(item.except("source"), {}) }
    end
  end

  FOLD = {
    "add" => ->(a, b) { a + b }, "sub" => ->(a, b) { a - b }, "mul" => ->(a, b) { a * b },
    "div" => ->(a, b) { b.zero? ? nil : a.div(b) }, "mod" => ->(a, b) { b.zero? ? nil : a % b }
  }.freeze

  def normalize(node, names)
    case node
    when Array then node.map { |item| normalize(item, names) }
    when Hash
      if node.size == 1 && %w[forall exists].include?(node.keys.first)
        body = node.values.first
        names[body["name"]] ||= "q#{names.size}"
      end
      out = node.to_h do |key, value|
        value = names.fetch(value, value) if key == "name" && value.is_a?(String) && names.key?(value)
        value = names.fetch(value, value) if key == "local" && value.is_a?(String)
        [key, normalize(value, names)]
      end
      fold(out)
    else node
    end
  end

  # 整数のリテラルどうしの演算を計算する。IRの div と mod は床除算で、Ruby の Integer#div と % と同じである。
  def fold(node)
    return node unless node.size == 1 && FOLD.key?(node.keys.first)

    operands = node.values.first
    return node unless operands.is_a?(Array) && operands.length == 2 && operands.all? { |o| o.is_a?(Hash) && o.keys == ["int"] }

    value = FOLD.fetch(node.keys.first).(operands[0]["int"], operands[1]["int"])
    value.nil? ? node : { "int" => value }
  end
end
