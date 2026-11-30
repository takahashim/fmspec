# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"
require "json"
require "tmpdir"

# examples/ の不変条件を invariant_ast で書き直し、元のトレーシング版と比べる
# （docs/plans/invariant_ast_rewrite.md の番号に対応する）。
#
# 例のソースの写しに、AST版の宣言を元の宣言の直前に足して読み込む。比べ方は2つある。
#   :ir         束縛変数の名前と定数の参照を除いて、IRが一致する。
#   :pointwise  IRの形は違うが、到達可能なすべての状態で値が一致する。
#               「AST版の式 == トレーシング版の式」という不変条件を足したモデルを検査する。
class InvariantAstExamplesTest < Minitest::Test
  EXAMPLES = File.expand_path("../examples", __dir__)

  # 読み込んだ結果から、比べるモデルを得る手続き。`namespace` は、例のモジュールを読み込み直した先の名前。
  TLA = ->(model, _namespace) { [model] }

  def self.crash(name, *arguments)
    lambda do |_result, namespace|
      example = Object.const_get(namespace).const_get(name)
      arguments.map { |args| example.define(*args[:positional], **args.fetch(:keywords, {})) }
    end
  end

  def self.next_namespace = @namespaces = @namespaces.to_i + 1

  def self.define_comparison(test_name, example)
    define_method(test_name) do
      models_with(example).each do |model|
        invariants = model.to_ir["invariants"].to_h { |invariant| [invariant["name"], invariant["expr"]] }
        constants = (model.to_ir["constants"] || []).to_h { |constant| [constant["name"], constant["value"]] }
        tracing = canonical_expr(invariants.fetch(example[:name].to_s), constants)
        ast = canonical_expr(invariants.fetch("ast_#{example[:name]}"), constants)
        if example[:compare] == :ir
          assert_equal tracing, ast, model.name
        else
          refute_equal tracing, ast, "IRが一致するので、:ir で比べられます"
          assert_equal :verified, pointwise(model, tracing, ast).check.status, model.name
        end
      end
    end
  end

  CASES = [
    # 1番。構築時の分岐は外側の if に出し、宣言を2つ書く。
    { file: "crash/discarded_job.rb", name: :settled, compare: :ir,
      models: crash(:DiscardedJob, { positional: [:bounded_faults] }, { positional: [:retries] }, { positional: [:after_discard] }),
      ast: <<~RUBY },
        if variant == :bounded_faults
          invariant_ast(:ast_settled) { |s| implies(s.job[0].done, s.order != :pending) }
        else
          invariant_ast(:ast_settled) { |s| implies(s.job[0].done || s.job[0].crashed, s.order != :pending) }
        end
      RUBY
    # 2番、3番。
    { file: "crash/double_charge.rb", name: :charged_at_most_once, compare: :ir,
      models: crash(:DoubleCharge, { positional: [:naive] }, { positional: [:idempotent] }),
      ast: "invariant_ast(:ast_charged_at_most_once) { |s| s.charges <= 1 }\n" },
    { file: "crash/outbox.rb", name: :at_most_one_mail, compare: :ir,
      models: crash(:Outbox, { positional: [:outbox] }, { positional: [:dedup] }),
      ast: "invariant_ast(:ast_at_most_one_mail) { |s| s.mails <= 1 }\n" },
    # 4番。インスタンスの数ごとに宣言を書き、外側の case で選ぶ。
    { file: "crash/queue_worker.rb", name: :no_message_lost, compare: :ir,
      models: crash(:QueueWorker, { positional: [] }, { positional: [], keywords: { workers: 3 } }),
      ast: <<~RUBY },
        constant :messages, MESSAGES
        case workers
        when 2
          invariant_ast(:ast_no_message_lost) do |s|
            s.queue + (ite(s.worker[0].holding, 1, 0) + ite(s.worker[1].holding, 1, 0)) + s.acked == s.messages
          end
        when 3
          invariant_ast(:ast_no_message_lost) do |s|
            s.queue + (ite(s.worker[0].holding, 1, 0) + ite(s.worker[1].holding, 1, 0) +
                       ite(s.worker[2].holding, 1, 0)) + s.acked == s.messages
          end
        end
      RUBY
    # 5番。
    { file: "tlaplus/models/bakery.rb", name: :mutual_exclusion, compare: :ir, models: TLA,
      ast: "invariant_ast(:ast_mutual_exclusion) { |s| !(s.p[0].pc == :cs && s.p[1].pc == :cs) }\n" },
    # 7番。5組を手で書く。n項の all が、2項の all の入れ子になる。
    { file: "tlaplus/models/dining_philosophers_pcal.rb", name: :exclusive_access, compare: :pointwise, models: TLA,
      ast: <<~RUBY },
        invariant_ast(:ast_exclusive_access) do |s|
          !(s.philosopher[0].pc == :eat && s.philosopher[1].pc == :eat) &&
            !(s.philosopher[0].pc == :eat && s.philosopher[4].pc == :eat) &&
            !(s.philosopher[1].pc == :eat && s.philosopher[2].pc == :eat) &&
            !(s.philosopher[2].pc == :eat && s.philosopher[3].pc == :eat) &&
            !(s.philosopher[3].pc == :eat && s.philosopher[4].pc == :eat)
        end
      RUBY
    # 8番、9番。範囲の型は有界Intで名前がないので、Map のキーをたどる。
    { file: "tlaplus/models/ewd840.rb", name: :termination_detection, compare: :pointwise, models: TLA,
      ast: <<~RUBY },
        invariant_ast(:ast_termination_detection) do |s|
          implies(s.tpos == 0 && s.tcolor == :white && s.color[0] == :white && !s.active[0],
                  forall(s.active) { |i| !s.active[i] })
        end
      RUBY
    { file: "tlaplus/models/ewd840.rb", name: :inv, compare: :pointwise, models: TLA,
      ast: <<~RUBY },
        invariant_ast(:ast_inv) do |s|
          forall(s.active) { |i| implies(s.tpos < i, !s.active[i]) } ||
            exists(s.color) { |j| j <= s.tpos && s.color[j] == :black } ||
            s.tcolor == :black
        end
      RUBY
    # 10番。
    { file: "tlaplus/models/german_control.rb", name: :coherence, compare: :ir, models: TLA,
      ast: <<~RUBY },
        invariant_ast(:ast_coherence) do |s|
          forall(:node) do |i|
            forall(:node) do |j|
              implies(i != j,
                      implies(s.cache[i] == :e, s.cache[j] == :i) &&
                      implies(s.cache[i] == :s, s.cache[j] == :i || s.cache[j] == :s))
            end
          end
        end
      RUBY
    # 11番。ヘルパー pairs を本体に戻す。
    { file: "tlaplus/models/german_data.rb", name: :coherence, compare: :ir, models: TLA,
      ast: <<~RUBY },
        invariant_ast(:ast_coherence) do |s|
          forall(:node) do |i|
            forall(:node) do |j|
              implies(i != j,
                      implies(s.cache[i][:state] == :e, s.cache[j][:state] == :i) &&
                      implies(s.cache[i][:state] == :s, s.cache[j][:state] == :i || s.cache[j][:state] == :s))
            end
          end
        end
      RUBY
    # 12番から16番。
    { file: "tlaplus/models/german_data.rb", name: :data_prop, compare: :ir, models: TLA,
      ast: <<~RUBY },
        invariant_ast(:ast_data_prop) do |s|
          implies(!s.ex_gntd, s.mem_data == s.aux_data) &&
            forall(:node) { |i| implies(s.cache[i][:state] != :i, s.cache[i][:data] == some(s.aux_data)) }
        end
      RUBY
    { file: "tlaplus/models/german_data.rb", name: :transaction_consistency, compare: :ir, models: TLA,
      ast: "invariant_ast(:ast_transaction_consistency) { |s| (s.cur_cmd == :empty) == s.cur_ptr.none? }\n" },
    { file: "tlaplus/models/german_data.rb", name: :directory_accurate, compare: :ir, models: TLA,
      ast: <<~RUBY },
        invariant_ast(:ast_directory_accurate) do |s|
          forall(:node) do |i|
            implies(s.cache[i][:state] == :s || s.cache[i][:state] == :e, s.shr_set.include?(i))
          end
        end
      RUBY
    { file: "tlaplus/models/german_data.rb", name: :exclusive_isolation, compare: :ir, models: TLA,
      ast: <<~RUBY },
        invariant_ast(:ast_exclusive_isolation) do |s|
          forall(:node) do |i|
            implies(s.cache[i][:state] == :e,
                    s.ex_gntd && forall(:node) { |j|
                      i == j || (s.cache[j][:state] == :i && s.chan2[j][:cmd] != :gnt_s &&
                                 s.chan2[j][:cmd] != :gnt_e && s.chan3[j][:cmd] != :inv_ack)
                    })
          end
        end
      RUBY
    { file: "tlaplus/models/german_data.rb", name: :writeback_carries_latest, compare: :ir, models: TLA,
      ast: <<~RUBY },
        invariant_ast(:ast_writeback_carries_latest) do |s|
          forall(:node) do |i|
            implies(s.chan3[i][:cmd] == :inv_ack && s.cur_cmd != :empty && s.ex_gntd,
                    s.chan3[i][:data] == some(s.aux_data) && forall(:node) { |j|
                      i == j || (s.cache[j][:state] != :e && s.chan2[j][:cmd] != :gnt_e &&
                                 s.chan3[j][:cmd] != :inv_ack)
                    })
          end
        end
      RUBY
    # 17番。ブロックの中の lambda を展開する。
    { file: "tlaplus/models/lock.rb", name: :lock_inv, compare: :ir, models: TLA,
      ast: <<~RUBY },
        invariant_ast(:ast_lock_inv) do |s|
          !((s.worker[0].pc == :cs || s.worker[0].pc == :l2) && (s.worker[1].pc == :cs || s.worker[1].pc == :l2)) &&
            implies((s.worker[0].pc == :cs || s.worker[0].pc == :l2) || (s.worker[1].pc == :cs || s.worker[1].pc == :l2),
                    s.lock == 0)
        end
      RUBY
    # 18番。:e は Map のキーにする Enum のラベル。
    { file: "tlaplus/models/missionaries_and_cannibals.rb", name: :solution, compare: :ir, models: TLA,
      ast: "invariant_ast(:ast_solution) { |s| !s.who_is_on_bank[:e].empty? }\n" },
    # 19番。2つのインスタンスについて、すべて展開する。
    { file: "tlaplus/models/peterson.rb", name: :inv, compare: :pointwise, models: TLA,
      ast: <<~RUBY },
        invariant_ast(:ast_inv) do |s|
          s.c[1] == (s.worker[0].pc == :a2 || s.worker[0].pc == :a3 || s.worker[0].pc == :cs || s.worker[0].pc == :a4) &&
            s.c[2] == (s.worker[1].pc == :a2 || s.worker[1].pc == :a3 || s.worker[1].pc == :cs || s.worker[1].pc == :a4) &&
            implies(s.worker[0].pc == :cs || s.worker[0].pc == :a4,
                    s.turn == 1 || s.worker[1].pc == :a0 || s.worker[1].pc == :a1 || s.worker[1].pc == :a2) &&
            implies(s.worker[1].pc == :cs || s.worker[1].pc == :a4,
                    s.turn == 2 || s.worker[0].pc == :a0 || s.worker[0].pc == :a1 || s.worker[0].pc == :a2) &&
            !((s.worker[0].pc == :cs || s.worker[0].pc == :a4) && (s.worker[1].pc == :cs || s.worker[1].pc == :a4))
        end
      RUBY
    # 20番、21番。インスタンスの側は手で展開し、Map の側は量化で書く。
    { file: "tlaplus/models/simple.rb", name: :p_correct, compare: :pointwise, models: TLA,
      ast: <<~RUBY },
        invariant_ast(:ast_p_correct) do |s|
          implies(s.worker[0].done && s.worker[1].done && s.worker[2].done && s.worker[3].done && s.worker[4].done,
                  exists(s.y) { |i| s.y[i] == 1 })
        end
      RUBY
    { file: "tlaplus/models/simple.rb", name: :inv, compare: :pointwise, models: TLA,
      ast: <<~RUBY },
        invariant_ast(:ast_inv) do |s|
          implies(s.worker[0].pc == :b || s.worker[0].done, s.x[0] == 1) &&
            implies(s.worker[1].pc == :b || s.worker[1].done, s.x[1] == 1) &&
            implies(s.worker[2].pc == :b || s.worker[2].done, s.x[2] == 1) &&
            implies(s.worker[3].pc == :b || s.worker[3].done, s.x[3] == 1) &&
            implies(s.worker[4].pc == :b || s.worker[4].done, s.x[4] == 1) &&
            (!s.worker[0].done || !s.worker[1].done || !s.worker[2].done || !s.worker[3].done || !s.worker[4].done ||
             exists(s.y) { |i| s.y[i] == 1 })
        end
      RUBY
    # 22番。Tuple の値を配列で書く。
    { file: "tlaplus/models/sliding_puzzles.rb", name: :klotski_goal, compare: :ir, models: TLA,
      ast: "invariant_ast(:ast_klotski_goal) { |s| s.square != [1, 3] }\n" },
    # 23番。
    { file: "tlaplus/models/t_commit.rb", name: :consistent, compare: :ir, models: TLA,
      ast: <<~RUBY }
        invariant_ast(:ast_consistent) do |s|
          forall(:rm) { |a| forall(:rm) { |b| !(s.rm_state[a] == :aborted && s.rm_state[b] == :committed) } }
        end
      RUBY
  ].freeze

  # プロセスのインスタンスにわたる式を、インスタンスをたどる書き方で1つの宣言にしたもの。
  ITERATIONS = [
    # 4番。インスタンスの数がいくつでも、同じソースで済む。
    { file: "crash/queue_worker.rb", name: :no_message_lost, compare: :ir,
      models: crash(:QueueWorker, { positional: [] }, { positional: [], keywords: { workers: 3 } }),
      ast: <<~RUBY },
        constant :messages, MESSAGES
        invariant_ast(:ast_no_message_lost) { |s| s.queue + s.worker.count { |w| w.holding } + s.acked == s.messages }
      RUBY
    # 7番。フォークを共有するのは、輪の上で隣り合う哲学者である。組を求める計算を、番号の式として書く。
    { file: "tlaplus/models/dining_philosophers_pcal.rb", name: :exclusive_access, compare: :pointwise, models: TLA,
      ast: <<~RUBY },
        constant :np, np
        invariant_ast(:ast_exclusive_access) do |s|
          s.philosopher.all? do |p, i|
            s.philosopher.all? do |q, j|
              implies(i < j && (j == i + 1 || i + s.np == j + 1), !(p.pc == :eat && q.pc == :eat))
            end
          end
        end
      RUBY
    # 19番。「もう一方のインスタンス」は、入れ子にして番号の違いで書く。
    { file: "tlaplus/models/peterson.rb", name: :inv, compare: :pointwise, models: TLA,
      ast: <<~RUBY },
        invariant_ast(:ast_inv) do |s|
          s.worker.all? { |w, i| s.c[i + 1] == (w.pc == :a2 || w.pc == :a3 || w.pc == :cs || w.pc == :a4) } &&
            s.worker.all? { |w, i|
              implies(w.pc == :cs || w.pc == :a4,
                      s.turn == i + 1 || s.worker.any? { |o, j| i != j && (o.pc == :a0 || o.pc == :a1 || o.pc == :a2) })
            } &&
            !s.worker.all? { |w| w.pc == :cs || w.pc == :a4 }
        end
      RUBY
    # 20番、21番。トレーシング版がRubyの繰り返しで作るIRと同じ形になる。
    { file: "tlaplus/models/simple.rb", name: :p_correct, compare: :ir, models: TLA,
      ast: <<~RUBY },
        invariant_ast(:ast_p_correct) do |s|
          implies(s.worker.all? { |w| w.done }, s.worker.any? { |_w, i| s.y[i] == 1 })
        end
      RUBY
    { file: "tlaplus/models/simple.rb", name: :inv, compare: :ir, models: TLA,
      ast: <<~RUBY }
        invariant_ast(:ast_inv) do |s|
          s.worker.all? { |w, i| implies(w.pc == :b || w.done, s.x[i] == 1) } &&
            (s.worker.any? { |w| !w.done } || s.worker.any? { |_w, i| s.y[i] == 1 })
        end
      RUBY
  ].freeze

  { "" => CASES, "_with_iteration" => ITERATIONS }.each do |suffix, examples|
    examples.each do |example|
      define_comparison(:"test_#{File.basename(example[:file], '.rb')}_#{example[:name]}#{suffix}", example)
    end
  end

  private

  # 例のソースの写しに、AST版の宣言を元の宣言の直前に足して読み込む。
  def models_with(example)
    lines = File.readlines(File.join(EXAMPLES, example[:file]), encoding: Encoding::UTF_8)
    at = lines.index { |line| line.include?("invariant(:#{example[:name]})") }
    refute_nil at, "#{example[:file]} に invariant(:#{example[:name]}) がありません"
    lines.insert(at, example[:ast])
    # 例のモジュールは、読み込むたびに別の名前にする（定数を定義し直さないため）。
    namespace = "CrashExamplesAst#{self.class.next_namespace}"
    source = lines.join.gsub("CrashExamples", namespace)
    Dir.mktmpdir("fmspec-invariant-ast-examples") do |directory|
      path = File.join(directory, File.basename(example[:file]))
      File.write(path, source)
      example[:models].call(eval(source, TOPLEVEL_BINDING, path), namespace) # rubocop:disable Security/Eval
    end
  end

  # 2つの式が等しいことを不変条件にしたモデル。
  def pointwise(model, left, right)
    ir = JSON.parse(JSON.generate(model.to_ir))
    ir["invariants"] = [{ "name" => "same", "expr" => { "eq" => [left, right] } }]
    Fmspec::Model.new(:pointwise, ir)
  end
end
