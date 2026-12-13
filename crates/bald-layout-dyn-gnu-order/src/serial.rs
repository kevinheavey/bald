// The proof runs the same count, scatter and gather closures in input order.
// Only the test build substitutes a single schedule for Rayon.
pub struct Par;

impl Par {
    pub(super) fn iter<'a, T>(&self, values: &'a [T]) -> std::slice::Iter<'a, T> {
        values.iter()
    }

    pub(super) fn chunks<'a, T>(&self, values: &'a [T], size: usize) -> std::slice::Chunks<'a, T> {
        values.chunks(size)
    }

    pub(super) fn into_iter<T>(&self, values: Vec<T>) -> std::vec::IntoIter<T> {
        values.into_iter()
    }
}

pub(super) trait Collect: Iterator + Sized {
    fn with_min_len(self, _: usize) -> Self {
        self
    }

    fn collect_into_vec(self, out: &mut Vec<Self::Item>) {
        assert!(out.is_empty());
        *out = self.collect();
    }
}

impl<I: Iterator> Collect for I {}
