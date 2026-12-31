// Selected only for standard byte views. Do not assume arbitrary Borrow
// implementations give the same view on two calls.
use std::borrow::Borrow;

pub trait JoinBytes {
    fn __jb(&self, separator: &u8) -> Vec<u8>;
}

impl<T: Borrow<[u8]>> JoinBytes for [T] {
    #[inline]
    fn __jb(&self, separator: &u8) -> Vec<u8> {
        if self.is_empty() {
            return Vec::new();
        }
        let mut size = self.len() - 1;
        for part in self {
            let bytes: &[u8] = part.borrow();
            size = size.checked_add(bytes.len()).expect("attempt to join into collection with len > usize::MAX");
        }
        let mut result = Vec::with_capacity(size);
        let mut first = true;
        for part in self {
            if first {
                first = false;
            } else {
                result.push(*separator);
            }
            result.extend_from_slice(part.borrow());
        }
        result
    }
}
