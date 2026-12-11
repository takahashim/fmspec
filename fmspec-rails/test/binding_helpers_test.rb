# frozen_string_literal: true

require_relative "test_helper"

# Binding を書きやすくする補助（defer_callback、観測のキャッシュ、records: :all、process の既定の文脈）。
class BindingHelpersTest < Minitest::Test
  # after_create のコールバックを持つレコード。コールバックの本体は、件数を記録する。
  class Tracked
    attr_reader :log

    def initialize = @log = []

    def saved = notify

    private

    def notify = @log << :notified
  end

  def test_defer_callback_skips_the_body_until_release
    record = Tracked.new
    deferred = Fmspec::Rails.defer_callback(record, :notify)

    record.send(:notify)
    assert_empty record.log
    refute_predicate deferred, :released?

    assert deferred.release
    assert_equal [:notified], record.log
    assert_predicate deferred, :released?
  end

  def test_release_runs_the_body_only_once
    record = Tracked.new
    deferred = Fmspec::Rails.defer_callback(record, :notify)
    deferred.release
    refute deferred.release
    assert_equal [:notified], record.log
  end

  def test_defer_callback_works_through_the_real_callback_path
    order = Order.new(owner_id: 1)
    notified = []
    Order.after_create { notified << :created }
    original = Order.instance_method(:save)
    assert original
    # コールバックの本体（インスタンスのメソッド）を遅らせる。
    order.define_singleton_method(:after_create_probe) { notified << :probe }
    deferred = Fmspec::Rails.defer_callback(order, :after_create_probe)
    order.after_create_probe
    assert_empty(notified - [:created])
    deferred.release
    assert_includes notified, :probe
  ensure
    Order._create_callbacks.clear
    Order.delete_all
  end

  # 1つのテーブルを数える仕様。
  Counter = Fmspec.define(:counter_helpers) do
    state :count, int(0..3), initial: 0
    action :create do |s|
      guard { s.count < 3 }
      update(:count) { s.count + 1 }
    end
  end

  def test_records_all_isolates_every_table
    binding = Fmspec::Rails.bind(Counter, records: :all, isolation: :deletion, time: false) do
      command(:create) { |_c| Order.create!(owner_id: 0).tap { Fulfillment.create!(order_id: Order.last.id) } }
      observe(:count) { |_c| Order.count }
    end
    Order.create!(owner_id: 9)
    result = Counter.test(binding, cases: 10, steps: 3, seed: 1)
    assert_equal :passed, result.status
    assert_equal 0, Order.count
    assert_equal 0, Fulfillment.count
  ensure
    Order.delete_all
    Fulfillment.delete_all
  end

  def test_records_must_be_an_array_or_all
    assert_raises(ArgumentError) { Fmspec::Rails.bind(Counter, records: :some) { command(:create) { |_c| } } }
  end

  def test_observation_runs_without_the_query_cache
    enabled = []
    binding = Fmspec::Rails.bind(Counter, records: [Order], isolation: :deletion, time: false) do
      command(:create) { |_c| Order.create!(owner_id: 0) }
      observe(:count) do |_c|
        enabled << ActiveRecord::Base.connection.query_cache_enabled
        Order.count
      end
    end
    ActiveRecord::Base.cache do
      assert_equal :passed, Counter.test(binding, cases: 3, steps: 3, seed: 1).status
      assert ActiveRecord::Base.connection.query_cache_enabled, "the cache is enabled outside the observation"
    end
    refute_empty enabled
    assert(enabled.none?, "observations must run with the query cache off")
  ensure
    Order.delete_all
  end

  # インスタンスごとの値を持つ仕様。2つのインスタンスが、それぞれの値を保つ。
  Pair = Fmspec.define(:pair_helpers) do
    state :sum, int(0..2), initial: 0
    process :worker, count: 2 do
      step(:load) { |_s| unchanged }
      step(:store) { |s| update(:sum) { s.sum + 1 } }
    end
  end

  def test_process_without_setup_gets_an_instance_context
    seen = []
    binding = Fmspec::Rails.bind(Pair, records: [Order], isolation: :deletion, time: false) do
      setup { |_c| seen.clear }
      process :worker do
        step(:load) { |i| i[:mine] = i.id }
        step(:store) { |i| seen << [i.id, i[:mine], i.context.equal?(i.context)] }
      end
      observe(:sum) { |_c| seen.length }
    end
    result = Pair.test(binding, cases: 5, steps: 8, seed: 1)
    assert_equal :passed, result.status
    assert(seen.all? { |id, mine, _| id == mine })
  end
end
