//! `std::mem::discriminant`: which variant a value is.
use std::collections::{HashMap, HashSet};
use std::mem::{Discriminant, discriminant};

#[derive(Clone)]
pub enum Pattern {
    Any,
    Exact(String),
    Prefix(String, u32),
    Glob { text: String, pieces: Vec<u8> },
}

fn text(p: &Pattern) -> &str {
    match p {
        Pattern::Any => "*",
        Pattern::Exact(text) | Pattern::Prefix(text, _) | Pattern::Glob { text, .. } => text,
    }
}

fn all() -> Vec<Pattern> {
    let name = || String::from("name");
    vec![
        Pattern::Any,
        Pattern::Exact(name()),
        Pattern::Prefix(name(), 1),
        Pattern::Glob { text: name(), pieces: vec![1] },
        Pattern::Prefix(name(), 2),
        Pattern::Any,
    ]
}

/// The first place of each kind of pattern with each text.
fn firsts(patterns: &[Pattern]) -> Vec<usize> {
    let mut seen: HashMap<(Discriminant<Pattern>, &str, Option<usize>), usize> = HashMap::new();
    let mut found = Vec::new();
    for (at, pattern) in patterns.iter().enumerate() {
        let kind = discriminant(pattern);
        found.push(*seen.entry((kind, text(pattern), None)).or_insert(at));
    }
    found
}

fn same(a: &Pattern, b: &Pattern) -> bool {
    discriminant(a) == discriminant(b)
}

/// Its number would show.
pub fn shown(a: &Pattern) -> String {
    format!("{:?}", discriminant(a))
}

#[test]
fn kinds() {
    let all = all();
    assert_eq!(firsts(&all), [0, 1, 2, 3, 2, 0]);
    assert!(same(&all[2], &all[4]) && !same(&all[1], &all[2]));
    if discriminant(&all[0]) != discriminant(&all[5]) {
        panic!("two kinds of any");
    }
    let kinds: HashSet<_> = all.iter().map(|p| discriminant(p)).collect();
    assert_eq!(kinds.len(), 4);
}
