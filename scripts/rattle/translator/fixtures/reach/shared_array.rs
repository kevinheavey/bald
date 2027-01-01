use std::rc::Rc as Local;
use std::sync::Arc;

#[derive(Clone)]
pub struct Index {
    pub buckets: Arc<[Vec<u8>]>,
}

impl Default for Index {
    fn default() -> Self {
        Index { buckets: std::sync::Arc::new([Vec::new()]) }
    }
}

pub fn shared<T, const N: usize>(items: [T; N]) -> Arc<[T]> {
    Arc::new(items)
}

pub fn local<T>(a: T, b: T) -> Local<[T]> {
    Local::new([a, b])
}

pub fn empty() -> Arc<[u8]> {
    Arc::new([])
}

pub fn fixed() -> Arc<[u8; 2]> {
    Arc::new([0, 1])
}

pub fn split(a: u8, b: u8) -> (Arc<[u8]>, Local<[u8]>) {
    (Arc::new([a]), Local::new([b]))
}
