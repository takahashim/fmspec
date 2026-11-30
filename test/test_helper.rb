# frozen_string_literal: true

$LOAD_PATH.unshift(File.expand_path("../lib", __dir__))
require "minitest/autorun"
require_relative "models"

ROOT = File.expand_path("..", __dir__)

# IRからソース位置を除く。期待するIRと比べるときに使う。
def without_sources(value)
  case value
  when Hash then value.reject { |k, _| k == "source" }.transform_values { |v| without_sources(v) }
  when Array then value.map { |v| without_sources(v) }
  else value
  end
end

# 式のIRを、束縛変数の名前と定数の参照に依らない形にする。別の書き方で作った式を比べるときに使う。
# 束縛変数は出現順の名前に付け替え、定数の参照（{"const": 名前}）は `constants` の値に置き換える。
def canonical_expr(node, constants = {}, names = {}, counter = [0])
  case node
  when Array then node.map { |item| canonical_expr(item, constants, names, counter) }
  when Hash
    return canonical_expr(constants.fetch(node["const"]), constants, names, counter) if node.keys == ["const"]
    return { "local" => names.fetch(node["local"]) } if node.keys == ["local"]

    binder = %w[forall exists let].find { |op| node.keys == [op] }
    return node.transform_values { |value| canonical_expr(value, constants, names, counter) } unless binder

    fresh = "b#{counter[0] += 1}"
    inner = names.merge(node[binder]["name"] => fresh)
    { binder => node[binder].to_h do |key, value|
      next [key, fresh] if key == "name"

      [key, canonical_expr(value, constants, key == "body" ? inner : names, counter)]
    end }
  else node
  end
end
