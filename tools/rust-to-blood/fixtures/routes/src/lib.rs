//! Paths and names that are shared or boxed.
use std::collections::BTreeMap;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Input {
    pub path: PathBuf,
    pub include: Option<Arc<Path>>,
}

fn from(input: &Input) -> Option<&Path> {
    input.include.as_deref()
}

fn named(input: &Input) -> String {
    match &input.include {
        Some(include) => format!("{} from {}", input.path.display(), include.display()),
        None => input.path.display().to_string(),
    }
}

fn inputs(names: &[&str], include: &Arc<Path>) -> Vec<Input> {
    names.iter().map(|name| Input { path: PathBuf::from(name), include: Some(include.clone()) }).collect()
}

fn list(names: &[Arc<Path>]) -> Vec<&Path> {
    names.iter().map(|name| &**name).collect()
}

#[test]
fn shared() {
    let script: Arc<Path> = Arc::from(Path::new("dir/a.ld"));
    let all = inputs(&["x.o", "y.o"], &script);
    assert_eq!(from(&all[0]), Some(Path::new("dir/a.ld")));
    assert_eq!(named(&all[1]), "y.o from dir/a.ld");
    assert_eq!(all[0].include, all[1].include);
    assert_ne!(all[0], all[1]);
    assert_eq!(script.parent(), Some(Path::new("dir")));
    assert_eq!(script.file_name(), Some(OsStr::new("a.ld")));
    let other: Arc<Path> = PathBuf::from("b").into();
    assert_eq!(list(&[script, other]), [Path::new("dir/a.ld"), Path::new("b")]);
    let alone = Input { path: "z.o".into(), include: None };
    assert_eq!((named(&alone), from(&alone)), ("z.o".to_owned(), None));
}

#[test]
fn boxed() {
    let boxed: Box<Path> = Path::new("a/b").into();
    assert_eq!(boxed.join("c"), Path::new("a/b/c"));
    assert_eq!(boxed.to_path_buf(), PathBuf::from("a/b"));
    let mut files = BTreeMap::<OsString, Arc<Path>>::new();
    files.insert("b".into(), Arc::from(boxed));
    files.insert("a".into(), Arc::from(Path::new("q").to_path_buf()));
    let seen: Vec<_> = files.values().map(|p| p.display().to_string()).collect();
    assert_eq!(seen, ["q", "a/b"]);
    assert_eq!(files[OsStr::new("a")].as_os_str(), "q");
}
