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

  # 引数（位置、キーワード、ブロック）のあるメソッド。
  class Mailer
    attr_reader :log

    def initialize = @log = []

    def deliver(to, subject:, &block) = @log << [to, subject, block&.call]
  end

  def test_defer_callback_keeps_the_arguments_of_each_call
    mailer = Mailer.new
    deferred = Fmspec::Rails.defer_callback(mailer, :deliver)

    mailer.deliver("a", subject: "s1") { :first }
    mailer.deliver("b", subject: "s2")
    assert_empty mailer.log
    assert_equal 2, deferred.pending

    assert deferred.release
    assert_equal [["a", "s1", :first], ["b", "s2", nil]], mailer.log
    assert_equal 0, deferred.pending
  end

  def test_release_without_a_call_runs_nothing
    mailer = Mailer.new
    deferred = Fmspec::Rails.defer_callback(mailer, :deliver)
    refute deferred.release
    assert_empty mailer.log
  end

  def test_calls_after_release_run_the_original_body
    mailer = Mailer.new
    deferred = Fmspec::Rails.defer_callback(mailer, :deliver)
    deferred.release
    mailer.deliver("c", subject: "late")
    assert_equal [["c", "late", nil]], mailer.log
  end

  def test_release_runs_the_body_only_once
    record = Tracked.new
    deferred = Fmspec::Rails.defer_callback(record, :notify)
    record.send(:notify)
    assert deferred.release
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

  def test_names_map_record_ids_to_spec_values
    binding = Fmspec::Rails.bind(Counter, records: [Order], isolation: :deletion, time: false) do
      setup { |c| c.name(:first, Order.create!(owner_id: 1)) }
      command(:create) { |c| c.name(:"order#{Order.count}", Order.create!(owner_id: 0)) }
      observe(:count) do |c|
        ids = Order.pluck(:id)
        labels = c.labels(Order, ids)
        raise "unnamed order" if labels.include?(:unnamed)

        labels.length - 1
      end
    end
    assert_equal :passed, Counter.test(binding, cases: 5, steps: 3, seed: 1).status
  end

  def test_unnamed_records_show_up_as_unnamed
    context = Fmspec::Rails::Context.new(app: nil, records: [Order], isolation: false, time: false)
    named = Order.create!(owner_id: 1)
    other = Order.create!(owner_id: 2)
    context.name(0, named)
    assert_equal 0, context.label_of(named)
    assert_nil context.label_of(other)
    assert_equal Set[0, :unnamed], context.labels(Order, [named.id, other.id])
  ensure
    Order.delete_all
  end
end

class ScaffoldRailsTest < Minitest::Test
  Spec = Fmspec.define(:scaffold_rails) do
    state :count, int(0..3), initial: 0
    process :worker, count: 2 do
      step(:load) { |_s| unchanged }
      step(:store) { |s| update(:count) { s.count + 1 } }
    end
    action :reset do |_s|
      update(:count) { 0 }
    end
  end

  def test_the_rails_scaffold_is_a_complete_rails_binding
    text = Spec.binding_scaffold(const: "Spec", rails: true).sub("spec_binding = ", "")
    binding = self.class.class_eval(text + "\n", __FILE__, __LINE__)
    assert_instance_of Fmspec::Rails::Binding, binding
  end
end

class SetupInitialTest < Minitest::Test
  Spec = Fmspec.define(:setup_initial) do
    modes = enum(:mode, :idle, :busy)
    state :mode, modes, initial_in: modes
    action :reset do |_s|
      update(:mode) { :idle }
    end
  end

  def test_setup_receives_the_context_and_the_initial_state
    received = []
    binding = Fmspec::Rails.bind(Spec, records: [], isolation: :deletion, time: false) do
      setup { |c, initial| received << [c.class, initial] }
      command(:reset) { |_c| }
      observe(:mode) { |_c| :idle }
    end
    context = binding.setup_block.call({ mode: :busy })
    context.finish
    assert_equal [[Fmspec::Rails::Context, { mode: :busy }]], received
  end
end

# レコードの名前に、整数ではなく enum のシンボルを使う。
class SymbolLabelTest < Minitest::Test
  Spec = Fmspec.define(:symbol_labels) do
    people = enum(:person, :alice, :bob)
    state :placed, set_of(people), initial: Set[]
    action :place, who: people do |s, who|
      guard { !s.placed.include?(who) }
      update(:placed) { s.placed.add(who) }
    end
  end

  def build_binding(skip_name: false)
    Fmspec::Rails.bind(Spec, records: [Order], isolation: :deletion, time: false) do
      command(:place) do |c, who:|
        order = Order.create!(owner_id: 0)
        c.name(who, order) unless skip_name && who == :bob
      end
      observe(:placed) { |c| c.labels(Order, Order.pluck(:id)) }
    end
  end

  def test_symbols_name_records_and_match_the_spec
    result = Spec.test(build_binding, cases: 20, steps: 4, seed: 1)
    assert_equal :passed, result.status, result.to_s
  end

  def test_an_unnamed_record_is_reported_as_a_mismatch
    result = Spec.test(build_binding(skip_name: true), cases: 20, steps: 4, seed: 1)
    assert_equal :conformance_failure, result.status
  end
end
