//! Work on a thread that is waited for right away, for its deep stack.
use std::sync::Arc;
use std::thread;

fn deep(n: u64) -> u64 {
    if n == 0 { 0 } else { std::hint::black_box(deep(n - 1)) + 1 }
}

pub fn run<T: Send, const BYTES: usize>(work: impl FnOnce() -> T + Send) -> std::io::Result<T> {
    thread::scope(|scope| {
        let handle = thread::Builder::new().stack_size(BYTES).spawn_scoped(scope, work)?;
        Ok(handle.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
    })
}

#[derive(Debug, PartialEq)]
struct Tree {
    bytes: Vec<u8>,
    name: Option<String>,
}

fn grown(bytes: &[u8], name: &str, more: u8) -> Result<(Tree, usize), String> {
    if bytes.is_empty() {
        return Err(format!("{name}{more}"));
    }
    let mut own = bytes.to_vec();
    own.push(more);
    Ok((Tree { bytes: own, name: Some(name.to_owned()) }, name.len()))
}

fn on_thread(bytes: &[u8], name: &str, more: u8) -> Option<(Tree, usize)> {
    run::<_, { 1 << 20 }>(|| grown(bytes, name, more)).ok()?.ok()
}

#[test]
fn deeper_than_the_first_stack() {
    let got = run::<_, { 512 * 1024 * 1024 }>(|| deep(2_000_000));
    assert_eq!(got.unwrap(), 2_000_000);
}

#[test]
fn what_is_captured_and_given_back() {
    let name = String::from("ab");
    let mut bytes = vec![1, 2];
    assert_eq!(on_thread(&bytes, &name, 3), Some((Tree { bytes: vec![1, 2, 3], name: Some("ab".into()) }, 2)));
    bytes.clear();
    assert_eq!(on_thread(&bytes, &name, 3), None);
}

#[test]
fn moved_in() {
    let inputs = vec![vec![1u8], vec![2, 3]];
    let limit = 2;
    let sizes = thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            let mut sizes = Vec::new();
            for input in &inputs {
                sizes.push(input.len() + limit);
            }
            sizes
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(sizes, [3, 4]);
}

#[test]
fn only_waited_for() {
    thread::Builder::new().stack_size(2 * 1024 * 1024).spawn(|| assert_eq!(deep(100), 100)).unwrap().join().unwrap();
}

fn a_named_one() -> usize {
    "abc".len()
}

#[test]
fn by_its_name() {
    let done = thread::Builder::new().stack_size(1 << 20).spawn(a_named_one).unwrap().join().unwrap();
    assert_eq!(done, 3);
    let done = thread::scope(|scope| {
        let thread = scope.spawn(a_named_one);
        thread.join().unwrap()
    });
    assert_eq!(done, 3);
}

fn beside() -> usize {
    let handle = thread::Builder::new().stack_size(1 << 20).spawn(|| deep(5)).unwrap();
    let other = deep(3);
    (handle.join().unwrap() + other) as usize
}

fn changes(bytes: &mut Vec<u8>) -> usize {
    run::<_, { 1 << 20 }>(|| {
        bytes.push(1);
        bytes.len()
    })
    .unwrap()
}

fn lent<'a>(bytes: &'a [u8]) -> &'a [u8] {
    run::<_, { 1 << 20 }>(|| &bytes[1..]).unwrap()
}

fn size_not_known(size: usize) -> u64 {
    thread::Builder::new().stack_size(size).spawn(|| deep(5)).unwrap().join().unwrap()
}

fn named() -> u64 {
    thread::Builder::new().name("n".into()).stack_size(1 << 20).spawn(|| deep(5)).unwrap().join().unwrap()
}

fn caught(n: u64) -> u64 {
    thread::scope(|scope| {
        let handle = thread::Builder::new().stack_size(1 << 20).spawn_scoped(scope, || deep(n)).unwrap();
        handle.join().unwrap_or(7)
    })
}

fn shared(list: Arc<Vec<u8>>) -> usize {
    thread::Builder::new().stack_size(1 << 20).spawn(move || list.len()).unwrap().join().unwrap()
}

#[test]
fn refused_beside() {
    assert_eq!(beside(), 8);
}

#[test]
fn refused_changes() {
    assert_eq!(changes(&mut vec![4]), 2);
}

#[test]
fn refused_lent() {
    assert_eq!(lent(&[1, 2]), [2]);
}

#[test]
fn refused_others() {
    assert_eq!((size_not_known(1 << 20), named(), caught(3), shared(Arc::new(vec![1]))), (5, 5, 3, 1));
}
