//! Reading a JSON stub's values leniently: what is missing is empty.
use serde_json::Value;

/// Is this a version 5 (JSON) stub? The version key may come anywhere:
/// LLVM's writer sorts the keys, which puts it after the whole library, so
/// a stub cut short is known by the library's key.
pub fn is_json_tbd(data: &[u8]) -> bool {
    let data = data.trim_ascii_start();
    let has = |key| memchr::memmem::find(data, key).is_some();
    data.starts_with(b"{") && (has(b"\"tapi_tbd_version\"".as_slice()) || has(b"\"main_library\""))
}

/// The elements of the array `library[key]`, if it is one.
pub fn entries<'a>(library: &'a Value, key: &str) -> std::slice::Iter<'a, Value> {
    library.get(key).and_then(Value::as_array).map_or(&[][..], Vec::as_slice).iter()
}

/// The strings of `value[key]`; non-strings are skipped.
pub fn strings<'a>(value: &'a Value, key: &str) -> impl Iterator<Item = &'a str> {
    entries(value, key).filter_map(Value::as_str)
}

/// Whether `targets` (`arm64-macos`, ...) name the link's architecture.
pub fn arch_matches<'a>(arch: Option<&str>, mut targets: impl Iterator<Item = &'a str>) -> bool {
    arch.is_none_or(|a| targets.any(|t| bald_macho_tbd_syntax::matches_target(a, t)))
}
