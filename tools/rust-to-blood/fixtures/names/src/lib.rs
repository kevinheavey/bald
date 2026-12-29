//! File names as keys of tables, and what is asked of them there.
#![cfg(test)]

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};

struct Notes {
    seen: HashSet<PathBuf>,
    sizes: HashMap<PathBuf, u32>,
}

impl Notes {
    fn note(&mut self, path: &Path, size: u32) -> bool {
        let new = self.seen.insert(path.to_path_buf());
        self.sizes.insert(path.to_owned(), size).is_none() && new
    }

    fn size(&self, path: &Path) -> Option<u32> {
        self.sizes.get(path).copied()
    }
}

#[test]
fn paths() {
    let mut notes = Notes { seen: HashSet::new(), sizes: HashMap::new() };
    assert!(notes.note(Path::new("a/b"), 1));
    assert!(!notes.note(Path::new("a//b/"), 2));
    assert!(notes.note(Path::new("a/../b"), 3));
    assert_eq!((notes.seen.len(), notes.sizes.len()), (2, 2));
    assert_eq!(notes.size(Path::new("a/./b")), Some(2));
    assert_eq!(notes.size(Path::new("b")), None);
    assert!(notes.seen.contains(Path::new("a/b")));
    assert!(notes.seen.contains(&PathBuf::from("a/b/.")));
    assert!(!notes.seen.contains(Path::new("/a/b")));
    assert!(notes.sizes.contains_key(Path::new("a/b")));
    if let Some(size) = notes.sizes.get_mut(Path::new("a/b")) {
        *size += 10;
    }
    assert_eq!(notes.sizes[Path::new("a/b")], 12);
    *notes.sizes.entry(PathBuf::from("new")).or_insert(5) += 1;
    *notes.sizes.entry(PathBuf::from("new//")).or_default() += 1;
    assert_eq!(notes.size(Path::new("new")), Some(7));
    assert_eq!(notes.sizes.remove(Path::new("new")), Some(7));
    assert_eq!(notes.sizes.values().sum::<u32>(), 15);
}

#[test]
fn collected() {
    let list = ["x/y", "x//y", "z"];
    let set: HashSet<PathBuf> = list.iter().map(PathBuf::from).collect();
    assert_eq!(set.len(), 2);
    let sorted: BTreeSet<PathBuf> = list.iter().map(PathBuf::from).collect();
    let shown: Vec<String> = sorted.iter().map(|p| p.display().to_string()).collect();
    assert_eq!(shown.len(), 2);
    assert_eq!(shown[1], "z");
    let tree: BTreeMap<PathBuf, usize> = list.iter().enumerate().map(|(i, p)| (PathBuf::from(p), i)).collect();
    assert_eq!(tree.get(Path::new("x/y")), Some(&1));
}

#[test]
fn other_names() {
    let mut names: HashSet<OsString> = HashSet::new();
    assert!(names.insert("a".into()));
    assert!(!names.insert(OsString::from("a")));
    assert!(names.contains(OsStr::new("a")) && !names.contains(OsStr::new("b")));
    let mut counts: HashMap<OsString, u8> = HashMap::new();
    for name in ["a", "b", "a"] {
        *counts.entry(name.into()).or_insert(0) += 1;
    }
    assert_eq!((counts.get(OsStr::new("a")), counts.get(OsStr::new("c"))), (Some(&2), None));
}

/// Of paths that are equal, a table keeps the first as its key.
#[test]
fn the_first_key_stays() {
    let mut set = HashSet::new();
    set.insert(PathBuf::from("a//b"));
    set.insert(PathBuf::from("a/b"));
    assert_eq!(set.iter().map(|p| p.as_os_str().len()).sum::<usize>(), 4);
    let mut map = HashMap::new();
    assert_eq!(map.insert(PathBuf::from("a//b"), 1), None);
    assert_eq!(map.insert(PathBuf::from("a/b"), 2), Some(1));
    assert_eq!(map.keys().map(|p| p.as_os_str().len()).sum::<usize>(), 4);
    assert_eq!(map.get(Path::new("a/b")), Some(&2));
    let list = ["a//b", "a/b", "a/./b"];
    let set: HashSet<PathBuf> = list.iter().map(PathBuf::from).collect();
    assert_eq!(set.iter().map(|p| p.as_os_str().len()).sum::<usize>(), 4);
    let map: HashMap<PathBuf, usize> = list.iter().enumerate().map(|(i, p)| (PathBuf::from(p), i)).collect();
    assert_eq!(map.keys().map(|p| p.as_os_str().len()).sum::<usize>(), 4);
    assert_eq!(map.get(Path::new("a/b")), Some(&2));
}

fn files_in(directory: &Path) -> impl Iterator<Item = (String, u64)> {
    std::fs::read_dir(directory).into_iter().flatten().filter_map(|entry| {
        let entry = entry.ok()?;
        let name = entry.file_name().into_string().ok().filter(|name| name.starts_with("n-"))?;
        Some((name, entry.metadata().ok()?.len()))
    })
}

#[test]
fn directories_that_may_be_missing() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("n-1"), "abc").unwrap();
    std::fs::write(dir.path().join("n-2"), "").unwrap();
    std::fs::write(dir.path().join("other"), "x").unwrap();
    let mut found: Vec<(String, u64)> = files_in(dir.path()).collect();
    found.sort();
    assert_eq!(found, [("n-1".to_string(), 3), ("n-2".to_string(), 0)]);
    assert_eq!(files_in(&dir.path().join("none")).count(), 0);
    let mut count = 0;
    for entry in std::fs::read_dir(dir.path()).into_iter().flatten().flatten() {
        count += entry.file_name().len();
    }
    assert_eq!(count, 11);
    let good: Result<u32, String> = "7".parse::<u32>().map_err(|e| e.to_string());
    assert_eq!(good.into_iter().chain([1]).sum::<u32>(), 8);
    let bad: Result<u32, String> = "x".parse::<u32>().map_err(|e| e.to_string());
    assert_eq!(bad.into_iter().count(), 0);
}

#[derive(Clone, Debug, PartialEq)]
struct Install {
    major: u32,
    root: PathBuf,
}

fn roots(all: &[Install]) -> usize {
    all.iter().map(|i| i.root.as_os_str().len() + i.major as usize).sum()
}

fn first(all: &[PathBuf]) -> Option<&Path> {
    all.first().map(|p| p.as_path())
}

#[test]
fn one_as_a_list() {
    let path = PathBuf::from("usr/lib");
    assert_eq!(first(std::slice::from_ref(&path)), Some(Path::new("usr/lib")));
    let install = Install { major: 3, root: path.join("x") };
    assert_eq!(roots(std::slice::from_ref(&install)), 12);
    assert_eq!(roots(&[install.clone(), install]), 24);
    assert_eq!(path.as_os_str().len(), 7);
}

#[test]
fn names_that_are_missing() {
    let name = |p: &str| Path::new(p).file_name().unwrap_or_default().to_os_string();
    assert_eq!((name("a/b"), name("/")), (OsString::from("b"), OsString::new()));
    let which = |first: bool| {
        let p = Path::new("d/x.o");
        if first { p.file_name() } else { p.extension() }.unwrap_or_default().to_os_string()
    };
    assert_eq!((which(true), which(false)), ("x.o".into(), "o".into()));
}
