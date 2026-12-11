# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"

# binding の雛形（lib/fmspec/binding_scaffold.rb）。
class BindingScaffoldTest < Minitest::Test
  Spec = Fmspec.define(:scaffold_spec) do
    state :x, int(0..2), initial: 0
    ghost :g, int(0..1), initial: 0
    process :job, crash: :restart do
      local :seen, int(0..2), initial: 0
      step(:a) { |s| update(:x) { s.x } }
      step(:b) { |_s| update(:g) { 1 } }
    end
    action :ext, n: 1..2 do |_s, n|
      update(:x) { n }
    end
  end

  def scaffold(**options) = Spec.binding_scaffold(const: "Spec", **options)

  # 雛形を、このクラスの中で評価する（定数 Spec が見える）。`spec_binding = ...` の代入の右辺の値を返す。
  def evaluate(text) = self.class.class_eval(text.sub("spec_binding = ", "") + "\n", __FILE__, __LINE__)

  def test_lists_the_places_to_bind
    text = scaffold
    assert_includes text, "process :job do"
    assert_includes text, "step(:a)"
    assert_includes text, "step(:b)"
    assert_includes text, "crash {"
    assert_includes text, "command(:ext) { |c, n:|"
    assert_includes text, "observe(:x)"
    assert_includes text, "observe(:g)"
    assert_includes text, "# ghost"
    refute_includes text, "job[0]", "process internals are not offered for observation"
  end

  def test_the_scaffold_is_a_complete_binding
    # 雛形は、そのまま評価できて、仕様のすべての操作とプロセスのステップを結合している（bind が検証する）。
    binding = evaluate(scaffold)
    assert_instance_of Fmspec::Binding, binding
  end

  def test_an_unfilled_scaffold_fails_instead_of_passing
    binding = evaluate(scaffold)
    # NotImplementedError は StandardError ではないので、検査は TODO の位置で止まる（成功として扱わない）。
    error = assert_raises(NotImplementedError) { Spec.test(binding, cases: 2, steps: 2, seed: 1) }
    assert_match(/TODO/, error.message)
  end

Choosy = Fmspec.define(:scaffold_choosy) do
  state :x, int(0..2), initial: 0
  action :pay, n: 1..2 do |s, n|
    ok = choose(bool)
    update(:x) { ok ? n : s.x }
  end
end

def test_internal_choices_are_listed_in_inject
  text = Choosy.binding_scaffold(const: "Choosy")
  assert_includes text, "command(:pay, inject: [:ok]) { |c, n:, ok:|"
  assert_includes text, "inject:"
end

def test_rails_form
    text = scaffold(rails: true)
    assert_includes text, "Fmspec::Rails.bind(Spec, records: :all, isolation: :deletion, time: false)"
    assert_includes text, "setup do |c|"
    assert_includes text, "Fmspec::Rails::Instance"
  end
end
