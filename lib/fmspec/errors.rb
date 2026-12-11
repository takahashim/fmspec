# frozen_string_literal: true

module Fmspec
  # fmspec が利用者に報告するエラーの親。
  # `Fmspec::Messages.t` で作ったメッセージで例外を作ると、`code` にメッセージの鍵が入る（テストは、文言でなく鍵で照合できる）。
  class Error < StandardError
    def initialize(message = nil)
      super
      @code = message.key if message.respond_to?(:key)
    end

    # メッセージの鍵（Symbol）。カタログのメッセージでなければ nil。
    attr_reader :code
  end

  # 仕様の記述の誤り。型の合わない式、未定義の名前、式ブロックで使えない構文など。
  class BuildError < Error; end

  # エンジンのIR検証がモデルを拒否した。DSL が先に検出できなかった誤りである。
  class InvalidModelError < Error; end
end
