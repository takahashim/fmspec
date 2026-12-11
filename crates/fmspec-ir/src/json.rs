//! IRのJSONを読むための補助関数。

use crate::model::{LoadError, Source};
use serde_json::{Map, Value};
use std::collections::HashSet;

pub(crate) type Res<T> = Result<T, LoadError>;

/// 形式の誤り。名前解決の誤り（[`crate::resolve::Error`]）としても返せる。
pub(crate) fn schema<T, E: From<LoadError>>(path: &str, message: impl Into<String>) -> Result<T, E> {
    Err(E::from(LoadError::Schema {
        path: path.to_string(),
        message: message.into(),
    }))
}

pub(crate) fn object<'a>(v: &'a Value, path: &str, allowed: &[&str]) -> Res<&'a Map<String, Value>> {
    let Some(map) = v.as_object() else {
        return schema(path, "an object is required");
    };
    for key in map.keys() {
        if !allowed.contains(&key.as_str()) {
            return schema(path, format!("unknown key {key:?}"));
        }
    }
    Ok(map)
}

pub(crate) fn required<'a>(map: &'a Map<String, Value>, path: &str, key: &str) -> Res<&'a Value> {
    match map.get(key) {
        Some(v) => Ok(v),
        None => schema(path, format!("key {key:?} is required")),
    }
}

pub(crate) fn array<'a>(v: &'a Value, path: &str) -> Res<&'a Vec<Value>> {
    match v.as_array() {
        Some(a) => Ok(a),
        None => schema(path, "an array is required"),
    }
}

pub(crate) fn optional_array<'a>(map: &'a Map<String, Value>, path: &str, key: &str) -> Res<&'a [Value]> {
    match map.get(key) {
        None | Some(Value::Null) => Ok(&[]),
        Some(v) => Ok(array(v, &format!("{path}.{key}"))?),
    }
}

pub(crate) fn string(v: &Value, path: &str) -> Res<String> {
    match v.as_str() {
        Some(s) => Ok(s.to_string()),
        None => schema(path, "a string is required"),
    }
}

pub(crate) fn int(v: &Value, path: &str) -> Res<i64> {
    match v.as_i64() {
        Some(i) if v.is_i64() || v.is_u64() => Ok(i),
        _ => schema(path, "a signed 64-bit integer is required"),
    }
}

pub(crate) fn index(v: &Value, path: &str) -> Res<usize> {
    match v.as_u64().and_then(|i| usize::try_from(i).ok()) {
        Some(i) => Ok(i),
        None => schema(path, "an index (an integer of at least 0) is required"),
    }
}

pub(crate) fn unique(seen: &mut HashSet<String>, name: &str, path: &str, what: &str) -> Res<()> {
    if seen.insert(name.to_string()) {
        Ok(())
    } else {
        schema(path, format!("{what} {name:?} is defined more than once"))
    }
}

pub(crate) fn source(map: &Map<String, Value>, path: &str) -> Res<Option<Source>> {
    let Some(v) = map.get("source") else {
        return Ok(None);
    };
    if v.is_null() {
        return Ok(None);
    }
    let path = format!("{path}.source");
    let map = object(v, &path, &["file", "line"])?;
    let file = string(required(map, &path, "file")?, &format!("{path}.file"))?;
    let line = match required(map, &path, "line")?.as_u64() {
        Some(n) => n,
        None => return schema(&format!("{path}.line"), "an integer of at least 0 is required"),
    };
    Ok(Some(Source { file, line }))
}

/// キーを1つだけ持つオブジェクトの、そのキーと値。
pub(crate) fn single<'a>(map: &'a Map<String, Value>, path: &str, message: &str) -> Res<(&'a String, &'a Value)> {
    match (map.iter().next(), map.len()) {
        (Some(entry), 1) => Ok(entry),
        _ => schema(path, message),
    }
}

pub(crate) fn operands<'a>(body: &'a Value, path: &str, n: usize) -> Res<&'a Vec<Value>> {
    let items = array(body, path)?;
    if items.len() != n {
        return schema(path, format!("{n} operands are required ({} given)", items.len()));
    }
    Ok(items)
}
