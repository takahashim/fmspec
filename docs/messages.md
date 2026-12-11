# エラーメッセージのカタログ

利用者に報告するメッセージ（`BuildError`、`ArgumentError`、`InternalError` などの本文、結果の表示、binding の雛形）は、
`lib/fmspec/messages/<言語>.yml` のカタログにある。コードは、メッセージの本文ではなく鍵を持つ。

```ruby
raise BuildError, Fmspec::Messages.t(:"builder.undefined_state_variable", name: name)
```

メッセージの既定の言語は英語である。

| ファイル | 内容 |
|---|---|
| `lib/fmspec/messages/en.yml` | 英語のメッセージ。既定の言語 |
| `lib/fmspec/messages/ja.yml` | 日本語のメッセージ |

## 使い方

```ruby
Fmspec::Messages.t(:"builder.undefined_state_variable", name: "stock")
# => "undefined state variable: stock"
Fmspec::Messages.locale = :ja         # 言語を切り替える（既定は :en）
Fmspec::Messages.t(:"builder.undefined_state_variable", name: "stock")
# => "未定義の状態変数です: stock"
```

- 選んだ言語に鍵がなければ `:en` を使い、それもなければ鍵そのものを返す。
- テンプレートの `%{名前}` に、引数が入る。`%` そのものは `%%` と書く。
- 定数の値のように、読み込みの時点で評価できないメッセージは、`Fmspec::Messages.lazy` を使う。使う時点の言語で評価する。
- 返す値は `String` の一種（`Fmspec::Messages::Text`）で、鍵（`key`）と引数（`params`）を持つ。このメッセージで作った `Fmspec::Error` には、鍵が `code` に入る。テストは、文言でなく、`error.code` で照合できる。

## 鍵

鍵は `ファイル名.英語の要約`（例：`builder.state_variable_takes_exactly`）である。要約は、英語のメッセージの先頭の数語から付けた。
同じファイルで要約が重なれば、番号（`_2`）を付ける。鍵は、文言を直しても変えない。

## メッセージを足す、直す

1. `ja.yml` と `en.yml` の両方に、同じ鍵と、同じ名前の引数（`%{名前}`）で書く。
2. コードから `Fmspec::Messages.t(:"鍵", 名前: 値)` で呼ぶ。

`test/messages_test.rb` が、次を確かめる。

- 2つの言語で、鍵と引数の名前がそろっている。
- コードが使う鍵が、すべてカタログにある。カタログの鍵が、すべてコードで使われている。
- 英語のメッセージが、日本語を含まない。

## 範囲

Ruby の DSL とバインディング（`lib/`、`fmspec-rails/lib/`）のメッセージが対象である。エンジン（Rust）が返すメッセージ
（IR の読み込みの誤り、結果の `message`、人間向けの整形、CLI の使い方など）は、カタログに入れず、英語の文字列をそのまま持つ。
言語の切り替えは効かない。
