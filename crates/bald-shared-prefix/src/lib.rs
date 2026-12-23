#![forbid(unsafe_code)]
//! A list that can start with the entries of a list shared by many, as the
//! type map of each user of a precompiled header does.
use std::sync::Arc;

#[derive(Clone)]
pub struct Prefixed<T> {
    prefix: Option<(Arc<[T]>, usize)>,
    own: Arc<[T]>,
}

impl<T> Prefixed<T> {
    /// The first `len` entries of `shared`, then `own`; `None` if `shared` is shorter.
    pub fn new(shared: Arc<[T]>, len: usize, own: Vec<T>) -> Option<Self> {
        (len <= shared.len()).then(|| Self { prefix: Some((shared, len)), own: own.into() })
    }
    /// The entries from the shared list.
    #[inline]
    pub fn prefix(&self) -> &[T] {
        self.prefix.as_ref().map_or(&[], |(shared, len)| &shared[..*len])
    }
    /// The entries after `prefix`: all of them in a list that shares none.
    #[inline]
    pub fn own(&self) -> &Arc<[T]> {
        &self.own
    }
    pub fn len(&self) -> usize {
        self.prefix().len() + self.own.len()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn get(&self, at: usize) -> Option<&T> {
        let prefix = self.prefix();
        prefix.get(at).or_else(|| self.own.get(at - prefix.len()))
    }
    pub fn iter(&self) -> impl Iterator<Item = &T> + Clone {
        self.prefix().iter().chain(self.own.iter())
    }
}
impl<T> Default for Prefixed<T> {
    fn default() -> Self {
        Vec::new().into()
    }
}
impl<T> From<Vec<T>> for Prefixed<T> {
    fn from(own: Vec<T>) -> Self {
        Self { prefix: None, own: own.into() }
    }
}
impl<T> std::ops::Index<usize> for Prefixed<T> {
    type Output = T;
    fn index(&self, at: usize) -> &T {
        self.get(at).expect("index out of range")
    }
}
impl<T: PartialEq> PartialEq for Prefixed<T> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().eq(other.iter())
    }
}
impl<T: std::fmt::Debug> std::fmt::Debug for Prefixed<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

#[test]
fn a_shared_prefix_reads_as_one_list() {
    let shared: Arc<[u32]> = [1, 2, 3].into();
    for len in 0..=3 {
        for own in [vec![], vec![7], vec![7, 8]] {
            let whole = [&shared[..len], &own].concat();
            let list = Prefixed::new(shared.clone(), len, own).unwrap();
            assert_eq!(list, whole.clone().into());
            assert_eq!((list.len(), list.is_empty()), (whole.len(), whole.is_empty()));
            for at in 0..7 {
                assert_eq!(list.get(at), whole.get(at));
            }
            assert!(list.iter().eq(&whole));
        }
    }
    assert!(Prefixed::new(shared, 4, vec![]).is_none());
}
