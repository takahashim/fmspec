# frozen_string_literal: true

require_relative "test_helper"
require_relative "support/action_rewrite"
require "fmspec"
require "tmpdir"
require "json"
require "fileutils"

# examples/ の action と step の guard と update を、AST版（guard_ast、update_ast）に機械的に書き直し、
# 元のトレーシング版と比べる（docs/plans/action_ast_rewrite.md の「例の書き直しと比較」）。
#
# 書き直せるブロック（test/support/action_rewrite.rb）を1つずつ書き直して読み込み、次を確かめる。
# - 書き直したブロックの構文木とIRの対応の記録が、すべて verified になる。
# - 操作と遷移契約のIRが、元のモデルと一致する。量化の束縛変数の名前（トレーシング版は通し番号で作る）と、
#   整数のリテラルどうしの演算（トレーシング版は Ruby が計算する。AST版は演算のまま残す）と、定数（トレーシング版は
#   値を埋め込む。AST版は参照のまま残す）はそろえてから比べる。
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

  LAMBDA = /lambda は呼べません/
  # AST版でまだ書けないブロック。[ファイル, ブロックの名前] から、拒否の理由へ。
  GAPS = {
    # Ruby の側で式を組み立てる lambda（駒の形を Ruby の値で選び分け、項の配列を any と all に渡す）。
    # 本体が式1つではないので、define_ast の定義に書き直せない。
    ["tlaplus/models/sliding_puzzles.rb", ':"move_tall_#{tag}"'] => LAMBDA,
    ["tlaplus/models/sliding_puzzles.rb", ':"move_unit_#{tag}"'] => LAMBDA,
    ["tlaplus/models/sliding_puzzles.rb", ':"move_square_#{tag}"'] => LAMBDA,
    ["tlaplus/models/sliding_puzzles.rb", ':"move_wide_#{tag}"'] => LAMBDA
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

  # 書き直せない例を手でAST版に書いた写し（test/fixtures/action_ast/）。元の例とIRを比べる。
  FIXTURES = File.expand_path("fixtures/action_ast", __dir__)
  HAND_WRITTEN = {
    "tlaplus/models/sliding_puzzles.rb" => "sliding_puzzles.rb",
    "tlaplus/models/dining_philosophers_pcal.rb" => "dining_philosophers_pcal.rb"
  }.freeze

  HAND_WRITTEN.each do |file, fixture|
    define_method(:"test_hand_written_#{fixture.delete_suffix('.rb')}") do
      source = File.read(File.join(EXAMPLES, file), encoding: Encoding::UTF_8)
      written = File.read(File.join(FIXTURES, fixture), encoding: Encoding::UTF_8)
      after = load_models(file, written)
      after.each { |model| assert(model.ast_checks.values.all?("verified"), "#{fixture}: #{model.ast_checks}") }
      refute_empty after.first.ast_checks
      assert_equal load_models(file, source).map { |model| canonical(model) }, after.map { |model| canonical(model) }
    end
  end

  # 例のIRの写し（test/fixtures/examples_ir/）。例をAST版に書き換える前のトレーシング版から作り、書き換えた例のIRと
  # 比べる。UPDATE_EXAMPLES_IR=1 なら、写しを今の例のIRで作り直す。
  SNAPSHOTS = File.expand_path("fixtures/examples_ir", __dir__)

  Dir[File.join(EXAMPLES, "**/*.rb")].sort.each do |path|
    file = path.delete_prefix("#{EXAMPLES}/")
    define_method(:"test_ir_of_#{file.delete_suffix('.rb').tr('/', '_')}") { compare_snapshot(file) }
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

  def compare_snapshot(file)
    source = File.read(File.join(EXAMPLES, file), encoding: Encoding::UTF_8)
    models = load_models(file, source)
    models.each { |model| assert(model.ast_checks.values.all?("verified"), "#{file}: #{model.ast_checks}") }
    actual = models.map { |model| snapshot(model) }
    path = File.join(SNAPSHOTS, file.sub(/\.rb\z/, ".json"))
    if ENV["UPDATE_EXAMPLES_IR"] == "1"
      FileUtils.mkdir_p(File.dirname(path))
      File.write(path, dump(actual))
    end
    assert_equal JSON.parse(File.read(path)), actual, file
  end

  # 写しのJSON。差分を宣言ごとに読めるように、状態変数、操作などの要素を1行に1つ書く。
  def dump(models)
    body = models.map do |parts|
      fields = parts.map do |key, value|
        inner = if value.is_a?(Array)
                  value.empty? ? "[]" : "[\n#{value.map { |item| "      #{JSON.generate(item)}" }.join(",\n")}\n    ]"
                else
                  JSON.generate(value)
                end
        "    #{JSON.generate(key)}: #{inner}"
      end
      "  {\n#{fields.join(",\n")}\n  }"
    end
    "[\n#{body.join(",\n")}\n]\n"
  end

  # 写しに残すIR。宣言の式（操作、遷移契約、不変条件、初期条件、終端条件）と、状態変数を、canonical と同じくそろえる。
  def snapshot(model)
    ir = model.to_ir
    constants = Array(ir["constants"]).to_h { |constant| [constant["name"], constant["value"]] }
    parts = ir.slice("states", "actions", "contracts", "invariants", "initial_constraint", "terminal")
    JSON.parse(JSON.generate(parts.transform_values do |value|
      items = value.is_a?(Array) ? value.map { |item| item.is_a?(Hash) ? item.except("source") : item } : value
      items.is_a?(Array) ? items.map { |item| normalize(inline(item, constants), {}) } : normalize(inline(items, constants), {})
    end))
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
  # 演算を計算し、要素が1つの all と any をその要素にする（トレーシング版は項の配列をそのまま all と any にするが、
  # AST版の all と any は引数を3個以上とる）。
  def canonical(model)
    ir = model.to_ir
    constants = Array(ir["constants"]).to_h { |constant| [constant["name"], constant["value"]] }
    ir.slice("actions", "contracts").transform_values do |items|
      items.map { |item| normalize(inline(item.except("source"), constants), {}) }
    end
  end

  # 定数の参照 {"const": 名前} を、IRの定数の値にする（トレーシング版は値を埋め込み、AST版は参照のまま残す）。
  def inline(node, constants)
    case node
    when Array then node.map { |item| inline(item, constants) }
    when Hash
      return constants.fetch(node["const"]) if node.size == 1 && constants.key?(node["const"])

      node.transform_values { |value| inline(value, constants) }
    else node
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
      fold(single(out))
    else node
    end
  end

  def single(node)
    return node unless node.size == 1 && %w[all any].include?(node.keys.first)

    operands = node.values.first
    operands.is_a?(Array) && operands.length == 1 ? operands.first : node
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
