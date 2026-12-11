# frozen_string_literal: true

require "yaml"

module Fmspec
  # 利用者に報告するメッセージのカタログ。鍵（`builder.state_variable_takes_exactly`）から、言語ごとのメッセージの
  # テンプレートを引き、`%{名前}` に引数を入れる。テンプレートは lib/fmspec/messages/<言語>.yml にある。
  #
  #   Fmspec::Messages.t(:"builder.undefined_state_variable", name: :stock) # => "undefined state variable: stock"
  #
  # 言語は `Fmspec::Messages.locale = :ja` で切り替える（既定は :en）。選んだ言語に鍵がなければ、:en を使い、
  # それもなければ鍵そのものを返す。返す値は String の一種（`Text`）で、鍵と引数を持つ。
  module Messages
    DIRECTORY = File.join(__dir__, "messages").freeze
    DEFAULT = :en
    FALLBACK = :en

    # メッセージの本文。鍵と引数を覚えている。
    class Text < String
      attr_reader :key, :params

      def initialize(text, key, params)
        super(text)
        @key = key
        @params = params
      end
    end

    # 評価を、使う時点まで遅らせる。定数の値に使う（言語は、読み込みの時点ではなく、使うときの設定で決める）。
    class Lazy
      def initialize(key, params)
        @key = key
        @params = params
      end

      def to_str = to_s
      def to_s = Messages.t(@key, **@params).to_s
      def inspect = "#<Fmspec::Messages::Lazy #{@key}>"
    end

    @locale = nil
    @tables = {}
    @mutex = Mutex.new

    class << self
      attr_writer :locale

      def locale = @locale || DEFAULT

      # 鍵のメッセージを、引数を入れて返す。
      def t(key, **params)
        key = key.to_s
        template = lookup(locale, key) || lookup(FALLBACK, key) || key
        text = begin
          format(template, **params)
        rescue KeyError, ArgumentError
          template
        end
        Text.new(text, key.to_sym, params)
      end

      # `t` を、使う時点まで遅らせたもの。
      def lazy(key, **params) = Lazy.new(key.to_s, params)

      # 言語の鍵の一覧。
      def keys(locale) = table(locale).keys

      # 言語のテンプレート。
      def template(locale, key) = table(locale)[key.to_s]

      private

      def lookup(locale, key) = table(locale)[key]

      def table(locale)
        @mutex.synchronize do
          @tables[locale.to_sym] ||= begin
            path = File.join(DIRECTORY, "#{locale}.yml")
            File.exist?(path) ? YAML.safe_load_file(path).freeze : {}.freeze
          end
        end
      end
    end
  end
end
