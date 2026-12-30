//! The functions in structs, found through an `Option`, a box and the `&mut` fields of other structs.
use std::path::{Path, PathBuf};

pub type Remap = Box<dyn Fn(&Path, usize) -> Option<PathBuf> + Send + Sync>;

pub struct FileRemap(pub Remap);

#[derive(Default)]
pub struct Script {
    pub remap: Option<FileRemap>,
    pub names: Vec<String>,
}

#[derive(Default)]
pub struct State {
    pub script: Script,
    pub count: usize,
}

pub struct View<'a> {
    pub remap: Option<&'a Remap>,
    pub names: &'a mut Vec<String>,
}

fn mapped(path: &str, remap: Option<&(dyn Fn(&Path, usize) -> Option<PathBuf> + Send + Sync)>) -> String {
    match remap.and_then(|f| f(Path::new(path), 3)) {
        Some(path) => path.to_string_lossy().into_owned(),
        None => path.to_owned(),
    }
}

fn check(path: &str, remap: Option<&Remap>) -> usize {
    mapped(path, remap.map(|r| r.as_ref())).len()
}

fn apply(path: &str, view: View<'_>) {
    let name = mapped(path, view.remap.map(|r| r.as_ref()));
    view.names.push(name);
}

pub fn finish(state: &mut State, path: &str) -> usize {
    let lengths = check(path, state.script.remap.as_ref().map(|remap| &remap.0));
    apply(path, View { remap: state.script.remap.as_ref().map(|remap| &remap.0), names: &mut state.script.names });
    state.count += 1;
    lengths + state.count
}

pub struct Parts<'a> {
    pub script: &'a mut Script,
    pub count: &'a mut usize,
}

fn step(parts: &mut Parts<'_>, path: &str) {
    let name = mapped(path, parts.script.remap.as_ref().map(|remap| &remap.0).map(|r| r.as_ref()));
    parts.script.names.push(name);
    *parts.count += 1;
}

pub fn twice(state: &mut State, path: &str) {
    step(&mut Parts { script: &mut state.script, count: &mut state.count }, path);
    let mut parts = Parts { script: &mut state.script, count: &mut state.count };
    step(&mut parts, path);
}

#[test]
fn in_parts() {
    let mut state = State::default();
    twice(&mut state, "q");
    assert_eq!((state.script.names.len(), state.count), (2, 2));
}

#[test]
fn some() {
    let longer = 2;
    let rename: Remap = Box::new(move |path, n| (n > longer).then(|| path.join("x")));
    let remap = Some(FileRemap(rename));
    assert_eq!(check("ab", remap.as_ref().map(|r| &r.0)), 4);
}

#[test]
fn none() {
    let mut state = State::default();
    assert_eq!(finish(&mut state, "abc"), 4);
    assert_eq!(finish(&mut state, "ab"), 4);
    assert_eq!(state.script.names, ["abc", "ab"]);
}
