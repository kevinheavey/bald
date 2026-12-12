//! Conservative transitive AT effects, prepared once rather than per query.
use bald_script_expr::Expr;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::{Cell, RefCell};
use std::collections::VecDeque;

#[derive(Clone, Debug, Default)]
pub struct Index(FxHashSet<Vec<u8>>);
impl Index {
    pub fn stable(&self, name: &[u8]) -> bool {
        !self.0.contains(name)
    }
}
pub fn classify<'a>(expressions: impl Iterator<Item = (&'a [u8], &'a Expr)>) -> Index {
    let mut reverse: FxHashMap<Vec<u8>, Vec<Vec<u8>>> = FxHashMap::default();
    let mut unstable = FxHashSet::default();
    let mut queue = VecDeque::new();
    for (name, expression) in expressions {
        let changes_alignment = Cell::new(false);
        let dependencies = RefCell::new(Vec::new());
        expression.any(&|node| {
            if matches!(node, Expr::DataSegmentAlign(..)) {
                changes_alignment.set(true);
            }
            if let Expr::LoadAddr(target) = node {
                dependencies.borrow_mut().push(target.as_bytes().to_vec());
            }
            false
        });
        for dependency in dependencies.into_inner() {
            reverse.entry(dependency).or_default().push(name.to_vec());
        }
        if changes_alignment.get() && unstable.insert(name.to_vec()) {
            queue.push_back(name.to_vec());
        }
    }
    while let Some(name) = queue.pop_front() {
        for dependent in reverse.get(&name).into_iter().flatten() {
            if unstable.insert(dependent.clone()) {
                queue.push_back(dependent.clone());
            }
        }
    }
    Index(unstable)
}
