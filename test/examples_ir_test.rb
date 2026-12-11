# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"
require "tmpdir"
require "json"
require "fileutils"

# examples/ の例のIRを、写し（test/fixtures/examples_ir/）と比べる。
#
# 例はAST版で書いてある。写しは、例をトレーシング版からAST版に書き換える前のIRから作った
# （docs/ast_migration.md の「移行の手順」）。比べる前に、ソースの位置、量化の束縛変数の名前、定数の参照、
# 整数のリテラルどうしの演算、要素が1つの all と any をそろえる。あわせて、例の宣言の構文木とIRの対応の記録が
# すべて verified であることを確かめる。UPDATE_EXAMPLES_IR=1 なら、写しを今の例のIRで作り直す。
class ExamplesIrTest < Minitest::Test
  EXAMPLES = File.expand_path("../examples", __dir__)
  SNAPSHOTS = File.expand_path("fixtures/examples_ir", __dir__)

  # クラッシュの例は、モジュールの define に渡す変種ごとにモデルを作る。
  CRASH = {
    "crash/discarded_job.rb" => [:DiscardedJob, [[:bounded_faults], [:retries], [:after_discard]]],
    "crash/double_charge.rb" => [:DoubleCharge, [[:naive], [:idempotent]]],
    "crash/outbox.rb" => [:Outbox, [[:outbox], [:dedup]]],
    "crash/queue_worker.rb" => [:QueueWorker, [[]]],
    "campfire/notify.rb" => [:Notify, [[]]],
    "campfire/room_destroy.rb" => [:RoomDestroy, [[:campfire], [:stale_open_check], [:in_txn_read], [:fixed]]]
  }.freeze

  @namespaces = 0
  class << self
    attr_accessor :namespaces
  end

  # 仕様ではない Ruby のファイル（Campfire に当てるテストと、Quint のドライバ）は、IR の写しの対象にしない。
  NOT_SPECS = %w[campfire/reproduction/ campfire/quint/].freeze

  Dir[File.join(EXAMPLES, "**/*.rb")].sort.each do |path|
    next if NOT_SPECS.any? { |dir| path.include?("/examples/#{dir}") }

    file = path.delete_prefix("#{EXAMPLES}/")
    define_method(:"test_ir_of_#{file.delete_suffix('.rb').tr('/', '_')}") { compare_snapshot(file) }
  end

  private

  def compare_snapshot(file)
    source = File.read(File.join(EXAMPLES, file), encoding: Encoding::UTF_8)
    models = load_models(file, source)
    models.each do |model|
      refute_empty model.ast_checks, file
      assert(model.ast_checks.values.all?("verified"), "#{file}: #{model.ast_checks}")
    end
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

  # 写しに残すIR。宣言の式（操作、遷移契約、不変条件、初期条件、終端条件）と状態変数である。ソースの位置を除き、
  # 量化の束縛変数の名前を宣言ごとの出現順の番号にし、定数の参照を値にし、整数のリテラルどうしの演算を計算し、
  # 要素が1つの all と any をその要素にする（トレーシング版は項の配列をそのまま all と any にしていた）。
  def snapshot(model)
    ir = model.to_ir
    constants = Array(ir["constants"]).to_h { |constant| [constant["name"], constant["value"]] }
    parts = ir.slice("states", "functions", "actions", "contracts", "invariants", "initial_constraint", "terminal")
    JSON.parse(JSON.generate(parts.transform_values do |value|
      items = value.is_a?(Array) ? value.map { |item| item.is_a?(Hash) ? item.except("source") : item } : value
      items.is_a?(Array) ? items.map { |item| normalize(inline(item, constants), {}) } : normalize(inline(items, constants), {})
    end))
  end

  # 例のソースを読み込み、比べるモデルの列を返す。例のモジュールは、読み込むたびに別の名前にする。
  def load_models(file, source)
    namespace = "CrashExamplesIr#{self.class.namespaces += 1}"
    source = source.gsub("CrashExamples", namespace).gsub("CampfireExamples", namespace)
    Dir.mktmpdir("fmspec-examples-ir") do |directory|
      path = File.join(directory, File.basename(file))
      File.write(path, source)
      result = eval(source, TOPLEVEL_BINDING, path) # rubocop:disable Security/Eval
      next [result] unless CRASH.key?(file)

      example, variants = CRASH.fetch(file)
      variants.map { |arguments| Object.const_get(namespace).const_get(example).define(*arguments) }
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

  # 整数のリテラルどうしの演算を計算する。IRの div と mod は切り下げ除算で、Ruby の Integer#div と % と同じである。
  def fold(node)
    return node unless node.size == 1 && FOLD.key?(node.keys.first)

    operands = node.values.first
    return node unless operands.is_a?(Array) && operands.length == 2 && operands.all? { |o| o.is_a?(Hash) && o.keys == ["int"] }

    value = FOLD.fetch(node.keys.first).(operands[0]["int"], operands[1]["int"])
    value.nil? ? node : { "int" => value }
  end
end
