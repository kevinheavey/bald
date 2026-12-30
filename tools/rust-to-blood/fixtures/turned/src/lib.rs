//! Options of results, and results of options.
#![cfg(test)]

use std::fs::File;
use std::io::Read;
use std::path::Path;

fn number(text: &str) -> Result<u32, String> {
    text.parse().map_err(|_| format!("bad {text}"))
}

fn optional(text: Option<&str>) -> Result<Option<u32>, String> {
    let n = text.filter(|t| !t.is_empty()).map(number).transpose()?;
    Ok(n.map(|n| n + 1))
}

fn parts(text: &str) -> Result<Option<(&str, &str)>, String> {
    let found = text.split_once('=').map(|(a, b)| if a.is_empty() { Err("no name") } else { Ok((a, b)) });
    Ok(found.transpose()?)
}

#[test]
fn options() {
    assert_eq!(optional(None), Ok(None));
    assert_eq!(optional(Some("")), Ok(None));
    assert_eq!(optional(Some("4")), Ok(Some(5)));
    assert_eq!(optional(Some("x")), Err("bad x".to_string()));
    assert_eq!(parts("a=b"), Ok(Some(("a", "b"))));
    assert_eq!(parts("ab"), Ok(None));
    assert_eq!(parts("=b"), Err("no name".to_string()));
}

#[test]
fn owned() {
    let names: Option<Result<Vec<String>, String>> = Some(Ok(vec!["a".to_string(), "b".to_string()]));
    assert_eq!(names.clone().transpose().unwrap().unwrap().len(), 2);
    assert_eq!(names.transpose(), Ok(Some(vec!["a".to_string(), "b".to_string()])));
    let unit: Option<Result<(), String>> = Some(Ok(()));
    assert_eq!(unit.transpose(), Ok(Some(())));
}

fn known(n: u32) -> Result<Option<u32>, String> {
    match n {
        0 => Err("zero".into()),
        1 => Ok(None),
        n => Ok(Some(n * 2)),
    }
}

#[test]
fn results() {
    assert_eq!(known(0).transpose(), Some(Err("zero".to_string())));
    assert_eq!(known(1).transpose(), None);
    assert_eq!(known(2).transpose(), Some(Ok(4)));
    let all: Result<Vec<u32>, String> = (1..5).filter_map(|n| known(n).transpose()).collect();
    assert_eq!(all, Ok(vec![4, 6, 8]));
    assert_eq!((0..5).find_map(|n| known(n).transpose()), Some(Err("zero".to_string())));
}

fn text_of(path: Option<&Path>) -> std::io::Result<Option<String>> {
    let Some(mut file) = path.map(File::open).transpose()? else { return Ok(None) };
    let mut text = String::new();
    file.read_to_string(&mut text)?;
    Ok(Some(text))
}

#[test]
fn files() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("a");
    std::fs::write(&path, "text").unwrap();
    assert_eq!(text_of(Some(&path)).unwrap().as_deref(), Some("text"));
    assert_eq!(text_of(None).unwrap(), None);
    assert!(text_of(Some(&dir.path().join("b"))).is_err());
}

#[test]
fn functions_on_files_as_values() {
    let dir = tempfile::tempdir().unwrap();
    let names = ["a", "b", "none"].map(|name| dir.path().join(name));
    std::fs::write(&names[0], "one").unwrap();
    std::fs::write(&names[1], "three").unwrap();
    let texts: Vec<String> = names.iter().map(std::fs::read_to_string).filter_map(|r| r.ok()).collect();
    assert_eq!(texts, ["one", "three"]);
    let sizes: Vec<Option<u64>> = names.iter().map(|p| std::fs::metadata(p).ok().map(|m| m.len())).collect();
    assert_eq!(sizes, [Some(3), Some(5), None]);
    assert!(std::fs::metadata(&names[0]).ok().filter(std::fs::Metadata::is_file).is_some());
    assert!(!std::fs::metadata(&names[0]).is_ok_and(|m| m.is_dir()));
    let first = names.first().map(std::fs::read).transpose().unwrap();
    assert_eq!(first, Some(b"one".to_vec()));
}

#[test]
fn whole_files() {
    use std::io::Seek;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("a");
    std::fs::write(&path, "text").unwrap();
    let mut file = File::open(&path).unwrap();
    let mut text = String::from("a ");
    assert_eq!(file.read_to_string(&mut text).unwrap(), 4);
    assert_eq!(text, "a text");
    assert_eq!(file.read_to_string(&mut text).unwrap(), 0);
    file.rewind().unwrap();
    let mut bytes = vec![1];
    assert_eq!(file.read_to_end(&mut bytes).unwrap(), 4);
    assert_eq!(bytes, b"\x01text");
    std::fs::write(&path, b"ok\xff").unwrap();
    let mut file = File::open(&path).unwrap();
    let error = file.read_to_string(&mut text).unwrap_err();
    assert_eq!(error.kind(), std::io::ErrorKind::InvalidData);
    assert_eq!((text.as_str(), error.to_string().as_str()), ("a text", "stream did not contain valid UTF-8"));
}

fn next_name<'a>(list: &'a str, separators: &[char]) -> Option<(&'a str, &'a str)> {
    list.split_once(separators)
}

#[test]
fn split_at_characters() {
    assert_eq!(next_name("a:b,c", &[',', ':']), Some(("a", "b,c")));
    assert_eq!(next_name("aéb", &['é']), Some(("a", "b")));
    assert_eq!(next_name("ab", &[',']), None);
    assert_eq!("a:b,c".rsplit_once([',', ':']), Some(("a:b", "c")));
    assert_eq!("a1b2c".split_once(|c: char| c.is_ascii_digit()), Some(("a", "b2c")));
    assert_eq!(",".split_once(char::is_whitespace), None);
}

#[test]
fn variables_that_are_missing() {
    use std::env::{VarError, var};
    assert_eq!(var("BALD_NO_SUCH_VARIABLE").as_deref(), Err(&VarError::NotPresent));
    assert!(var("BALD_NO_SUCH_VARIABLE").as_deref() != Ok("a"));
    assert_eq!(var("BALD_NO_SUCH_VARIABLE"), Err(VarError::NotPresent));
}

#[test]
fn sizes_and_spaces() {
    let four = [1u32, 2, 3, 4];
    assert_eq!((size_of_val(&four), size_of_val(&four[1..]), size_of_val("abc")), (16, 12, 3));
    assert_eq!(size_of_val(&four.to_vec()[..]), 16);
    assert_eq!(b" \ta b\n ".trim_ascii(), b"a b");
    assert_eq!(b" a ".trim_ascii_start(), b"a ");
    assert_eq!(b" \x0b ".trim_ascii(), b"\x0b");
    assert!(b"  ".trim_ascii().is_empty());
}
