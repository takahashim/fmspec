# frozen_string_literal: true

require_relative "test_helper"
require "factory_bot"

# FactoryBot と併用する。binding のブロックの self は Binding なので、`create` ではなく `FactoryBot.create` と書く。ファクトリは普通に書き、名前（c.name）と初期状態（setup の第2引数）だけが fmspec 側の仕事である。
class FactoryBotTest < Minitest::Test
  FactoryBot.define do
    factory :order do
      owner_id { 1 }
      status { "pending" }
    end

    # 注文を暗黙に作る関連を持つ。
    factory :fulfillment do
      order
    end
  end

  Spec = Fmspec.define(:factory_bot_spec) do
    statuses = enum(:status, :pending, :paid)
    people = enum(:person, :alice)
    state :status, statuses, initial_in: statuses
    state :fulfilled, int(0..2), initial: 0
    state :named, set_of(people), initial: Set[:alice]
    action :fulfill do |s|
      guard { s.fulfilled < 2 }
      update(:fulfilled) { s.fulfilled + 1 }
    end
  end

  def build_binding
    Fmspec::Rails.bind(Spec, records: :all, isolation: :deletion, time: false) do
      setup do |c, initial|
        c[:order] = c.name(:alice, FactoryBot.create(:order, status: initial[:status].to_s))
      end
      command(:fulfill) { |c| FactoryBot.create(:fulfillment) }
      observe(:status) { |c| c[:order].reload.status.to_sym }
      observe(:fulfilled) { |_c| Fulfillment.count }
      observe(:named) { |c| c.labels(Order, [c[:order].id]) }
    end
  end

  def test_factories_work_in_setup_and_commands
    result = Spec.test(build_binding, cases: 20, steps: 3, seed: 1)
    assert_equal :passed, result.status, result.to_s
  end

  def test_records_created_implicitly_by_factories_are_cleaned_up
    Spec.test(build_binding, cases: 5, steps: 3, seed: 1)
    assert_equal 0, Order.count
    assert_equal 0, Fulfillment.count
  end

  def test_both_initial_states_are_used
    seen = []
    binding = Fmspec::Rails.bind(Spec, records: :all, isolation: :deletion, time: false) do
      setup { |_c, initial| seen << initial[:status] }
      command(:fulfill) { |_c| }
      observe(:status) { |_c| seen.last }
      observe(:fulfilled) { |_c| 0 }
      observe(:named) { |_c| Set[:alice] }
    end
    Spec.test(binding, cases: 20, steps: 0, seed: 1)
    assert_equal %i[paid pending], seen.uniq.sort
  end
end
