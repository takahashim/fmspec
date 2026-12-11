# frozen_string_literal: true

require_relative "test_helper"
require "open3"
require "rbconfig"

# 実行中の Ruby に組み込みの Prism と同じ版の prism gem を読み込む（lib/fmspec/invariant_ast.rb の冒頭）。
class PrismVersionTest < Minitest::Test
  LIB = File.expand_path("../lib", __dir__)

  def test_loads_the_gem_of_the_builtin_version
    builtin = Gem::Specification.find_all_by_name("prism").find(&:default_gem?)
    skip "prism のデフォルト gem がありません" unless builtin

    out, status = Open3.capture2e(RbConfig.ruby, "-I", LIB, "-e", 'require "fmspec/dsl"; puts Prism::VERSION')
    assert_predicate status, :success?, out
    assert_equal builtin.version.to_s, out.strip
  end
end
