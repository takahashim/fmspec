# frozen_string_literal: true

require_relative "test_helper"
require "fmspec"

# メッセージのカタログ（lib/fmspec/messages/*.yml）。言語の間で、鍵と引数の名前がそろっていること、コードが使う鍵がすべて
# カタログにあり、カタログの鍵がすべてコードで使われていること、英語のメッセージが日本語を含まないことを確かめる。
class MessagesTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  SOURCES = Dir[File.join(ROOT, "lib/**/*.rb"), File.join(ROOT, "fmspec-rails/lib/**/*.rb")].freeze
  JP = /[\p{Hiragana}\p{Katakana}\p{Han}]/

  def teardown
    Fmspec::Messages.locale = nil
  end

  def placeholders(text) = text.scan(/%\{(\w+)\}/).flatten.sort.uniq

  def used_keys
    SOURCES.flat_map { |path| File.read(path).scan(/Messages\.(?:t|lazy)\(:"([^"]+)"/).flatten }.uniq
  end

  def test_languages_have_the_same_keys_and_placeholders
    ja = Fmspec::Messages.keys(:ja)
    en = Fmspec::Messages.keys(:en)
    assert_empty ja - en, "keys missing in en.yml"
    assert_empty en - ja, "keys missing in ja.yml"
    ja.each do |key|
      assert_equal placeholders(Fmspec::Messages.template(:ja, key)), placeholders(Fmspec::Messages.template(:en, key)),
                   "placeholders differ for #{key}"
    end
  end

  def test_every_key_used_in_the_code_is_in_the_catalog
    missing = used_keys - Fmspec::Messages.keys(:ja)
    assert_empty missing
  end

  def test_every_key_in_the_catalog_is_used_in_the_code
    unused = Fmspec::Messages.keys(:ja) - used_keys
    assert_empty unused
  end

  def test_english_messages_contain_no_japanese
    Fmspec::Messages.keys(:en).each do |key|
      refute_match JP, Fmspec::Messages.template(:en, key), key
    end
  end

  def test_the_locale_selects_the_message
    Fmspec::Messages.locale = :en
    assert_equal "undefined state variable: x", Fmspec::Messages.t(:"builder.undefined_state_variable", name: "x")
    Fmspec::Messages.locale = :ja
    assert_equal "未定義の状態変数です: x", Fmspec::Messages.t(:"builder.undefined_state_variable", name: "x")
  end

  def test_a_missing_key_falls_back_and_then_returns_the_key
    Fmspec::Messages.locale = :en
    assert_equal "no.such.key", Fmspec::Messages.t(:"no.such.key")
  end

  def test_errors_carry_the_key_as_code
    error = assert_raises(Fmspec::BuildError) { Fmspec.define(:t) { state :x, int(0..1), initial: 5 } }
    assert_kind_of Symbol, error.code
    assert_equal "builder.initial_value_of_state_variable_is", error.code.to_s
  end

  def test_lazy_messages_follow_the_current_locale
    lazy = Fmspec::Messages.lazy(:"builder.undefined_state_variable", name: "x")
    Fmspec::Messages.locale = :en
    assert_equal "undefined state variable: x", "#{lazy}"
    Fmspec::Messages.locale = :ja
    assert_equal "未定義の状態変数です: x", "#{lazy}"
  end

  def test_error_messages_are_english_when_the_locale_is_en
    Fmspec::Messages.locale = :en
    error = assert_raises(Fmspec::BuildError) { Fmspec.define(:t) { state :x, int(0..1), initial: 5 } }
    refute_match JP, error.message
  end
end
