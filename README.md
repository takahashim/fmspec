# fmspec

Rubyで書く実行可能な形式仕様と、Rust製の検証エンジンによるモデル検査。

設計は [docs/ruby_model_checker_spec.md](docs/ruby_model_checker_spec.md) にある。
現在の実装は、ロードマップの段階1〜8である。
Rubyで仕様を書いて、モデル検査、シミュレーション、実装との適合性検査（Model-Based Testing）ができる。
状態と引数には、Bool、有界Int、Enumのほか、Tuple、Record、Option、有限Set、有限Map、有界Listを使える。
複数の仕様の合成（`Fmspec.compose`）、並行するプロセス（`process`）とそのクラッシュ（`crash:`、試験的）、有界応答性（`responds`）、移行の段階（`migration`）も書ける。
定数の値を変えた繰り返し検査（`Model#with`、`Model#sweep`）、具体モデルが抽象モデルを詳細化するかの検査（`Fmspec.refinement`）、入れ替えても区別のない要素についての対称性による削減（`process(..., symmetric: true)`、`symmetric`）もある。
guard、更新式、不変条件などの式は、ブロック（式ブロック）に書く。
式ブロックは実行せず、Prism の構文木からIRの式を作り、構文と型をモデル構築時に検査する。
作ったIRが構文木に対応することは、Verusで検証した中核がモデル構築時に確かめる。
Railsアプリケーションとの結合は、別gemの `fmspec-rails` にある。
仕様書§12.1の `requires` と `modifies`、段階9のうち対称性による削減以外（記号的検証など）はまだない。

```ruby
require "fmspec"

Tickets = Fmspec.define(:tickets) do
  state :sold, int(0..4), initial: 0
  constant :CAPACITY, 3

  action :purchase, quantity: 1..2 do |s, quantity|
    guard { s.sold + quantity <= const(:CAPACITY) }
    update(:sold) { s.sold + quantity }
  end

  action :cancel do |s|
    guard { s.sold > 0 }
    update(:sold) { s.sold - 1 }
  end

  invariant(:capacity_respected) { |s| s.sold <= const(:CAPACITY) }
end

result = Tickets.check(max_states: 10_000)
result.status # => :verified

binding = Tickets.bind do
  setup { BoxOffice.new(capacity: 3) }
  command(:purchase) { |office, quantity:| office.sell(quantity) }
  command(:cancel, method: :refund)
  observe(:sold) { |office| office.sold }
end

Tickets.test(binding, cases: 100, steps: 20).assert_passed!
```

最初に読むなら、1つの題材を段階的に育てる [docs/tutorial.md](docs/tutorial.md) がよい。
DSLの説明は [docs/dsl.md](docs/dsl.md) に、Railsアプリケーションとの結合は [docs/rails.md](docs/rails.md) にある。
Railsアプリケーションと照合する手順は、[docs/rails_tutorial.md](docs/rails_tutorial.md) で試せる。

## 構成

| 場所 | 内容 |
|---|---|
| `lib/` | Ruby DSL。仕様からIRを生成し、native extensionで検査する |
| `ext/fmspec` | native extension。Nupurを通してRubyとやりとりする |
| `crates/fmspec-core` | Verusで検証する中核。IR検証、Evaluator、遷移列挙、証明書とトレースの検査器、判定ゲート |
| `crates/fmspec-ir` | IR、検査条件、証明書、トレースのJSON表現。複合型を中核の式に lower する |
| `crates/fmspec-search` | 幅優先探索、シミュレータ、反例の縮小。証拠を生成するだけで、判定は判定ゲートが返す |
| `crates/fmspec-api` | JSONレベルのAPI。CLIとnative extensionが共有する |
| `crates/fmspec-cli` | `fmspec` コマンド |
| `fmspec-rails/` | Rails統合の別gem。DBの隔離、Active Job、リクエスト、時刻の固定 |
| `vendor/nupur` | Nupur（https://github.com/takahashim/nupur）の写し。編集しない |
| `reference/` | 比較テスト用のRubyの参照実装と、IRからTLA+への変換 |
| `examples/models/` | IRの例 |
| `examples/crash/` | プロセスのクラッシュ（`crash:`）の例。Railsでよく起きる不具合を、変種ごとに書いたもの |
| `examples/tlaplus/` | tlaplus/Examples のTLA+の仕様の写しと、同じモデルをDSLで書いたもの。TLCとの比較に使う |

## コマンド

```sh
cargo build
target/debug/fmspec validate examples/models/tickets.json
target/debug/fmspec check examples/models/tickets.json --max-states 100000
target/debug/fmspec check examples/models/tickets.json --max-depth 10 --max-time-ms 5000
target/debug/fmspec simulate examples/models/tickets.json --traces 100 --max-steps 20 --seed 42
target/debug/fmspec check MODEL.json --json --certificate-out CERT.json --trace-out TRACE.json
target/debug/fmspec verify-certificate MODEL.json CERT.json
target/debug/fmspec replay MODEL.json TRACE.json
target/debug/fmspec shrink MODEL.json TRACE.json --trace-out SHORT.json --attempts 10000 --max-time-ms 5000
target/debug/fmspec replay NEW_MODEL.json OLD_TRACE.json --allow-other-model
target/debug/fmspec refine REFINEMENT.json --max-states 100000
```

証明書とトレースは、作ったモデルの digest を持ち、digest が違うモデルでは読めない証拠として拒否する。
`verify-certificate`、`replay`、`shrink` に `--allow-other-model` を付けると、別のモデルの証拠も今のモデルで読み、今のモデルを判定ゲートが検査する（モデルを変えた後に、以前の反例が再現するかを確かめる）。

`shrink` は、試す候補の数（`--attempts`、既定 10000）か時間（`--max-time-ms`）の上限に達したら縮小を打ち切り、それまでに判定ゲートが受理したトレースを返す（結果の `shrink` に打ち切ったことを記録する）。
`replay` と `shrink` の `--max-check-cost` は、判定ゲートがトレースの検査にかける評価回数の上限である。

`fmspec COMMAND --help` で使い方を表示する。
コマンドが受け付けないオプションや、同じオプションを2回書いた指定（`--json` を除く）は、使い方の誤り（終了コード2）として拒否する。
`--` 以降の引数は、`-` で始まっていてもファイルとして読む。

IRと出力の形式は [docs/ir.md](docs/ir.md) にある。

## 検査

```sh
rake compile       # native extension をビルドして lib/fmspec に置く
rake test          # Rustのテスト、参照実装のテスト、参照実装との比較テスト、Rubyのテスト、fmspec-railsのテスト
rake verus         # 中核の証明（rake verus:proof と同じ。変異と assert(false) の検査を除く）
rake test:tlc      # TLA+に変換したモデルと、第三者が書いたTLA+の仕様を、TLCで検査した結果との比較（Javaが要る）
rake verus:mutants # 変異と assert(false) が証明に失敗することの検査（すべて回すと数時間かかる）
rake lint          # rustfmt と clippy
rake nupur:check   # Nupurの写しが、記録した内容（vendor/nupur.sha256）と一致することの検査
rake nupur:upstream # Nupurの写しが、Nupurの固定したコミットの内容と一致することの検査
rake nupur:lint    # Nupurの nupur_lints で拡張を検査する
```

`rake test:tlc` は `rake test` に含めない。tla2tools.jar を環境変数 `TLA2TOOLS` で指定しなければ、固定したリリースを `tmp/tlc` に取得する。
`rake test:rails` の前に、`fmspec-rails` で `bundle install` を実行しておく。
`rake verus:mutants` は変種ごとに crate 全体を検証し直すので、証明を変えたときに、変えたファイルに絞って実行する（例：`VERUS_MUTANTS_FILES=cert.rs,trace.rs rake verus:mutants`）。
`rake verus` には Verus 0.2026.11.02.8bf68ee が必要で、実行ファイルを環境変数 `VERUS` で指定する。
`rake nupur:upstream` には、Nupurのチェックアウト（環境変数 `NUPUR`、既定は `../nupur`）が必要である。`rake nupur:lint` には cargo-dylint 6.3.0 と dylint-link が必要で、lintは cargo-dylint が固定したコミットのNupurのリポジトリから取得する。
何を証明し、何を信頼しているかは [docs/verification.md](docs/verification.md) にある。
中核のコードで使うVerusの構文と書き方は [docs/verus.md](docs/verus.md) にある。
性能の測り方と測定結果は [docs/performance.md](docs/performance.md) にある。

## CI

GitHub Actions（`.github/workflows/ci.yml`）で、上の検査を実行する。`rake verus:mutants` は数時間かかるので、CI では回さない。

| ジョブ | 内容 |
|---|---|
| `rust` | `rake lint`、`rake nupur:check`、Rustのテスト、参照実装のテスト、参照実装との比較テスト |
| `ruby` | native extension のビルドと Rubyのテスト。Ruby 3.4 と 4.0 |
| `tlc` | TLCとの比較テスト。tla2tools.jar は `rakelib/tlc.rake` の `TLA2TOOLS_VERSION` のリリースを取得する |
| `rails` | `fmspec-rails` のテスト。PostgreSQL を立て、分離レベル別のテストも skip させない |
| `verus` | `rake verus:proof`（変異の検査を除いた証明）。Verus は `rakelib/verus.rake` の `VERUS_VERSION` のリリースを取得する |
| `nupur` | `rake nupur:upstream` と `rake nupur:lint`。Nupur の固定コミット（`rakelib/nupur.rake` の `NUPUR_COMMIT`）を取得する |

rakelib は UTF-8 のファイルを読むので、手元でもロケールを UTF-8 にしておく（例：`LANG=C.UTF-8`）。
