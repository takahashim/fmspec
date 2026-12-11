# fmspec-rails のテスト基底クラス（Fmspec::Rails::TestCase）

Rails アプリのテストに fmspec を組み込むとき、毎回同じ前置きを書いている。
その前置きを基底クラスにまとめ、fixtures と FactoryBot の扱いも決める。

## 今の書き方と困りごと

campfire の適合性検査のテストは、クラスの先頭に次の2行を置いている。

```ruby
self.use_transactional_tests = false
self.fixture_table_names = [] if respond_to?(:fixture_table_names=)
```

- `use_transactional_tests = false` は、fmspec-rails が分離（`isolation: :transaction` または `:deletion`）を自分で管理するために要る。Rails のテストのトランザクションと二重になると、コミットの前後を観測する検査が成り立たない。
- fixtures は、テストの前にテーブルへ行を入れる。仕様の初期状態と食い違い、`isolation: :deletion` の削除とも干渉する。
- fmspec のリポジトリの場所を `FMSPEC_DIR` で指定して `$LOAD_PATH` に足す前置きは、Gemfile に fmspec-rails を書けば要らなくなる。これは基底クラスではなく、配布の問題である。

## 提案

RSpec を先に作る。Minitest 用の `Fmspec::Rails::TestCase` は、あとで同じ考え方で足す。

### RSpec

```ruby
require "fmspec/rails/rspec"

RSpec.describe "Checkout conformance" do
  include Fmspec::Rails::RSpec

  it "agrees with the spec" do
    expect(Checkout).to conform_to(build_binding, cases: 200, steps: 12)
  end
end
```

- `include Fmspec::Rails::RSpec` で、そのグループの `use_transactional_tests` を偽にし、`fixture_table_names` を空にする。
- `conform_to(binding, **options)` は、`model.test(binding, **options)` を呼ぶマッチャである。失敗のメッセージは `TestResult#to_s`（縮小した操作列、初期状態、不一致）で、`not_to` も使える。
- 実装は `fmspec-rails/lib/fmspec/rails/rspec.rb`。

### Minitest

### 基底クラス

```ruby
class CheckoutConformanceTest < Fmspec::Rails::TestCase
  spec Checkout                       # 仕様。省略可
  conforms "random schedules agree with the spec", cases: 200, steps: 12 do
    bind(records: [Order]) do ... end
  end
end
```

最初の段階では、糖衣を足さず、前置きだけをまとめる。

- `ActiveSupport::TestCase` を継承し、`use_transactional_tests = false` と `fixture_table_names = []` を設定する。
- `assert_conforms(model, binding, **options)` を足す。`model.test(binding, **options)` を呼び、`:passed` でなければ `result.to_s`（縮小した操作列、初期状態、不一致）を失敗メッセージにする。
- 失敗したときの再現の手がかり（seed と `replay:` の呼び出し）をメッセージの末尾に添える。

`spec` や `conforms` のようなクラスマクロは、使い方が固まってから決める。

### fixtures

fixtures は、基底クラスでは読み込まない。
適合性検査は、仕様の初期状態から実装の状態を作るので、fixtures の行は検査の前提を黙って変える。
既存のアプリに fixtures が前提のコードがあるときは、`fixtures :users` のように必要なものだけを、テストクラスの側で明示して読み込む。
その行は `isolation: :deletion` が削除する対象（`records:`）に含めるか、含めないなら削除されないことをテストが承知している必要がある。

### FactoryBot

`c.create(:user, ...)` のように、`Context` から FactoryBot を呼ぶ薄い補助を足す。

- 作ったレコードは `c.name` で番号を付けて記録する（`c.create(:user, as: 0)`）。
- FactoryBot は fmspec-rails の依存にしない。`defined?(FactoryBot)` のときだけ使える。
- ファクトリが関連を暗黙に作る場合、その行も `records:` に含まれていなければ削除されない。`records: :all` を勧める。

fixtures と同じ理由で、ファクトリの既定値が仕様の初期状態と食い違うことがある。
仕様の初期状態の値は、`setup { |c, initial| ... }` で受け取り、ファクトリの属性に明示して渡す。

## 配布

- fmspec-rails は、gemspec で fmspec に依存している。アプリの Gemfile に `gem "fmspec-rails"` と書けば、`FMSPEC_DIR` の前置きは要らない。
- 今は、fmspec の native extension を各自でビルドする必要がある。ビルド済みの gem（プラットフォーム別）を配るかどうかは、別に決める。

## 段階

1. RSpec の補助（`conform_to`）。実装済み。
1. `Fmspec::Rails::TestCase` と `assert_conforms`、失敗メッセージ、文書。
2. `Context#create`（FactoryBot）。
3. campfire のテストを基底クラスに移し、前置きが減ることを確かめる。

## まだ決めていないこと

- クラスマクロ（`spec`、`conforms`）を入れるか。
- ビルド済み gem の配布。
- fixtures を読み込んだとき、`isolation: :deletion` で削除されない行を、検査が警告できるか。
