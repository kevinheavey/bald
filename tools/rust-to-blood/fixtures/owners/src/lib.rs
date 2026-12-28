//! A value that can change has one owner, and every way to make a second is refused.
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
pub struct Job {
    pub off: AtomicBool,
}
#[derive(Clone)]
pub struct Holder {
    pub job: Arc<Job>,
}
pub fn direct(j: &Arc<Job>) -> Arc<Job> {
    j.clone()
}
pub fn by_name(j: Option<&Arc<Job>>) -> Option<Arc<Job>> {
    j.cloned()
}
pub fn by_path(j: &[Arc<Job>]) -> Vec<Arc<Job>> {
    j.iter().map(Arc::clone).collect()
}
pub fn vector(j: &[Arc<Job>]) -> Vec<Arc<Job>> {
    j.to_vec()
}
pub fn holder(j: &Holder) -> Holder {
    j.clone()
}
pub fn many(j: Arc<Job>) -> Vec<Arc<Job>> {
    vec![j; 2]
}
pub fn holders(j: &Vec<Holder>) -> Vec<Holder> {
    j.clone()
}
pub fn extended(j: &[Arc<Job>], v: &mut Vec<Arc<Job>>) {
    v.extend_from_slice(j);
}
pub fn read(j: &Holder) -> bool {
    j.job.off.load(Ordering::Relaxed)
}
pub fn from_slice(j: &[Arc<Job>]) -> Vec<Arc<Job>> {
    Vec::from(j)
}
pub fn joined(j: &[Vec<Arc<Job>>]) -> Vec<Arc<Job>> {
    j.concat()
}
pub fn owned(j: &[Arc<Job>]) -> Vec<Arc<Job>> {
    j.to_owned()
}
pub fn resized(v: &mut Vec<Arc<Job>>, j: Arc<Job>) {
    v.resize(3, j);
}
pub fn tail(v: &mut Vec<Arc<Job>>) {
    v.extend_from_within(1..);
}
pub fn found(v: &[Arc<Job>]) -> Option<Arc<Job>> {
    v.first().cloned()
}
pub fn chained(v: &[Arc<Job>]) -> Vec<Arc<Job>> {
    let mut w = Vec::new();
    w.extend(v.iter().cloned());
    w
}
pub fn boxed(v: &[Arc<Job>]) -> Box<[Arc<Job>]> {
    v.into()
}

/// Its clone differs from it, which a copy of the parts would miss.
pub struct Counted(pub u32, pub Vec<u8>);
impl Clone for Counted {
    fn clone(&self) -> Self {
        Counted(self.0 + 1, Vec::new())
    }
}
#[derive(Clone)]
pub struct Outer {
    pub inner: Option<Counted>,
}
pub fn derived(o: &Outer) -> Outer {
    o.clone()
}
pub fn derived_list(o: &[Outer]) -> Vec<Outer> {
    o.to_vec()
}
pub fn derived_unwrapped(o: Arc<Outer>) -> Outer {
    Arc::unwrap_or_clone(o)
}
pub fn by_hand(c: &Counted) -> Counted {
    c.clone()
}

#[test]
fn cloned_by_hand() {
    assert_eq!(by_hand(&Counted(1, Vec::new())).0, 2);
}

#[test]
fn one_owner() {
    let holder = Holder { job: Arc::new(Job { off: AtomicBool::new(false) }) };
    assert!(!read(&holder));
    holder.job.off.store(true, Ordering::Relaxed);
    assert!(read(&holder));
}
/// Reading a tree copies what it holds.
pub fn lent_tree<'a>(j: &'a Job, n: &str) -> Option<&'a Job> {
    std::collections::BTreeMap::from([(1u8, j)]).get(&(n.len() as u8)).copied()
}
pub fn owned_tree(n: u8) -> u8 {
    let tree = std::collections::BTreeMap::from([(n, std::cell::Cell::new(n))]);
    tree.values().for_each(|c| c.set(7));
    tree[&n].get()
}
