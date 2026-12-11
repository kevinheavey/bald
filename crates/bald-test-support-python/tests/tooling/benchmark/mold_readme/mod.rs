use std::sync::OnceLock;
use std::time::Duration;

use serde_json::{Value, json};

use super::super::{evaluate_with_timeout, python};

mod contracts;
mod matrix;

fn mold(code: &str, input: Value) -> Value {
    evaluate_with_timeout(
        &mut python(),
        &format!(
            r#"
import contextlib, io, json, os, subprocess
from pathlib import Path
from unittest.mock import patch
import large_cpp_corpus as corpus
import large_cpp_validate as validate
runner = load_script("bench-large-cpp.py", "large_cpp_runner")
with contextlib.redirect_stdout(sys.stderr):
{code}
"#
        ),
        input,
        Duration::from_secs(120),
    )
}

fn workloads() -> &'static [String] {
    static WORKLOADS: OnceLock<Vec<String>> = OnceLock::new();
    WORKLOADS.get_or_init(|| serde_json::from_value(mold("    result = corpus.MOLD_WORKLOADS", Value::Null)).unwrap())
}

fn elf(machine: u16) -> [u8; 20] {
    let mut bytes = [0; 20];
    bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    bytes[16..18].copy_from_slice(&3u16.to_le_bytes());
    bytes[18..20].copy_from_slice(&machine.to_le_bytes());
    bytes
}

fn list(value: &Value) -> &[Value] {
    value.as_array().unwrap_or_else(|| panic!("expected an array, got {value}"))
}

fn object(value: &Value) -> &serde_json::Map<String, Value> {
    value.as_object().unwrap_or_else(|| panic!("expected an object, got {value}"))
}

fn text(value: &Value) -> &str {
    value.as_str().unwrap_or_else(|| panic!("expected a string, got {value}"))
}

fn contains(value: &Value, needle: &str) {
    assert!(text(value).contains(needle), "{value} must contain {needle:?}");
}

fn errors(result: &Value, expected: &[&str]) {
    let rows = list(result);
    assert_eq!(rows.len(), expected.len());
    for (row, expected) in rows.iter().zip(expected) {
        contains(row, expected);
    }
}

fn machine_images() -> Value {
    json!({"x64": elf(62), "arm64": elf(183)})
}
