#![cfg(target_os = "linux")]

use bald_msvc_librarian::{normalize_wine_search, verify_search};
use std::fs;

#[test]
fn wine_default_library_spelling_must_be_unique_and_resolve_to_the_selected_file() {
    let temp = tempfile::tempdir().unwrap();
    let first = temp.path().join("first");
    let second = temp.path().join("second");
    fs::create_dir(&first).unwrap();
    fs::create_dir(&second).unwrap();
    fs::write(first.join("MiXeD.Lib"), []).unwrap();
    fs::write(second.join("mixed.lib"), []).unwrap();
    let win = first.display().to_string().replace('/', "\\");
    let line = format!("  Searching Z:{win}\\mixed.lib:\r\n");
    let mut log = line.clone().into_bytes();
    normalize_wine_search(&mut log).unwrap();
    assert_eq!(log, line.replace("mixed.lib", "MiXeD.Lib").as_bytes());
    let dirs = [first.clone(), second.clone()];
    assert_eq!(verify_search(&log, &dirs).unwrap(), [first.join("MiXeD.Lib")]);
    fs::write(second.join("MiXeD.Lib"), []).unwrap();
    assert!(verify_search(&log, &[second, first.clone()]).is_err());
    fs::write(first.join("MIXED.LIB"), []).unwrap();
    assert!(normalize_wine_search(&mut line.into_bytes()).unwrap_err().to_string().contains("ambiguous"));
}
