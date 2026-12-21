# frozen_string_literal: true

# 仕様記述DSL。native extension を読み込まずに、仕様の定義とIRの生成までを行える。
# 検査（check、simulate など）には `require "fmspec"` が要る。
# 式ブロックを含む仕様は、組み立てのときに構文木とIRの対応を確かめるので、native extension をそのときに読み込む。
require "json"
require_relative "version"
require_relative "messages"
require_relative "errors"
require_relative "types"
require_relative "expr"
require_relative "invariant_ast"
require_relative "builder"
require_relative "process"
require_relative "response"
require_relative "liveness"
require_relative "migration"
require_relative "model"
require_relative "audit"
require_relative "regression"
require_relative "result"
require_relative "binding"
require_relative "binding_scaffold"
require_relative "unobserved"
require_relative "testing"
require_relative "function_test"
require_relative "coverage"
require_relative "scheduler"
require_relative "compose"
require_relative "refinement"

module Fmspec
  # native extension を読み込む。fmspec/dsl だけを読み込んだときに、拡張が要る処理（式ブロックの対応の検査）から呼ぶ。
  def self.require_native(purpose)
    return if defined?(Fmspec::Native)

    require_relative "../fmspec"
  rescue LoadError => e
    raise LoadError, Fmspec::Messages.t(:"dsl.fmspec_requires_the_native_extension", purpose: purpose, e: e.message)
  end
end

# Ruby で書く実行可能な形式仕様と、モデル検査。
#
#   Tickets = Fmspec.define(:tickets) do
#     state :sold, int(0..4), initial: 0
#     constant :capacity, 3
#
#     action :purchase, quantity: 1..2 do |s, quantity|
#       guard { s.sold + quantity <= s.capacity }
#       update(:sold) { s.sold + quantity }
#     end
#
#     invariant(:capacity_respected) { |s| s.sold <= s.capacity }
#   end
#
#   Tickets.check(max_states: 10_000).verified?
module Fmspec
  # 仕様を定義する。ブロックの中で使うメソッドは Fmspec::Builder にある。
  # 返すモデルはブロックを保持し、`Model#with` で定数を上書きして作り直せる。
  def self.define(name, &block)
    raise BuildError, Fmspec::Messages.t(:"dsl.fmspec_define_requires_a_block") unless block

    # invariant が変換するソースの写し。作り直すときも、ここで読んだ内容を使う。
    snapshot = InvariantAST::Snapshot.take(block.source_location&.first, anchor: block)
    definition = lambda do |overrides|
      builder = Builder.new(name, overrides, ast_snapshot: snapshot)
      builder.instance_eval(&block)
      builder.build(definition: definition)
    end
    definition.call({})
  end

  # モデルを合成する（仕様書 §12.5）。キーワードの名前が、各モデルの名前空間の接頭辞になる。
  # ブロックの中で使うメソッド（sync、invariant、terminal、initially など）は Fmspec::Composer にある。
  #
  #   Shop = Fmspec.compose(:shop, cart: Cart, stock: Stock) do
  #     sync :checkout, cart: :pay, stock: :ship
  #     invariant(:paid_items_shipped) { |s| s.cart.paid <= s.stock.shipped }
  #   end
  def self.compose(name, **components, &block)
    # invariant などが変換するソースの写し。
    snapshot = block && InvariantAST::Snapshot.take(block.source_location&.first)
    composer = Composer.new(name, components, ast_snapshot: snapshot)
    composer.instance_eval(&block) if block
    composer.build
  end

  # 詳細化の検査を定義する。ブロックの中の `map(状態変数) { |s| 式 }` で、抽象モデルの状態変数ごとに、
  # 具体モデルの状態 `s` を参照する式を書く（Fmspec::Refinement）。
  #
  #   Fmspec.refinement(:counter_refines_atomic, concrete: Counter, abstract: Atomic) do
  #     map(:count) { |s| s.count }
  #   end.check.refines?
  def self.refinement(name, concrete:, abstract:, &block)
    raise BuildError, Fmspec::Messages.t(:"dsl.fmspec_refinement_requires_a_block") unless block

    # map が変換するソースの写し。
    snapshot = InvariantAST::Snapshot.take(block.source_location&.first)
    refinement = Refinement.new(name, concrete, abstract, ast_snapshot: snapshot)
    Refinement::Builder.new(refinement).instance_eval(&block)
    refinement.finish!
  end
end
