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

#[test]
fn one_owner() {
    let holder = Holder { job: Arc::new(Job { off: AtomicBool::new(false) }) };
    assert!(!read(&holder));
    holder.job.off.store(true, Ordering::Relaxed);
    assert!(read(&holder));
}
