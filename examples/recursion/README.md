# 再帰的な定義の例

再帰的な定義（[docs/dsl.md](../../docs/dsl.md) の「再帰的な定義」）を使った例。
期待する結果は `test/recursive_define_test.rb` にある。

| ファイル | 内容 | 結果 |
|---|---|---|
| `longest_match.rb` | 字句解析の1歩。パターンの言語を再帰的な定義で書き、最長一致と規則の順で候補を選ぶ | 通る（決定性と、トークンの順） |

```ruby
model = eval(File.read("examples/recursion/longest_match.rb"), TOPLEVEL_BINDING, "examples/recursion/longest_match.rb")
model.check(deadlock: true).status
# => :verified
```
