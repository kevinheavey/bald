//! Constant indexed ASCII names without a pointer relocation per entry.
#![no_std]

#[cfg(test)]
extern crate std;

pub struct IndexedNames<const N: usize> {
    pool: &'static str,
    ends: [u16; N],
}

impl<const N: usize> IndexedNames<N> {
    /// Each name, including an empty name, ends with a NUL separator.
    pub const fn new(pool: &'static str) -> Self {
        let bytes = pool.as_bytes();
        assert!(bytes.len() <= u16::MAX as usize);
        let mut ends = [0; N];
        let (mut index, mut count) = (0, 0);
        while index < bytes.len() {
            assert!(bytes[index].is_ascii());
            if bytes[index] == 0 {
                assert!(count < N);
                ends[count] = index as u16;
                count += 1;
            }
            index += 1;
        }
        assert!(count == N && (bytes.is_empty() || bytes[bytes.len() - 1] == 0));
        Self { pool, ends }
    }

    #[inline]
    pub fn get(&self, index: usize) -> Option<&'static str> {
        let end = *self.ends.get(index)? as usize;
        let start = if index == 0 { 0 } else { self.ends[index - 1] as usize + 1 };
        self.pool.get(start..end)
    }
}

/// Define ELF relocation constants and their diagnostic names together.
/// The local enum numbers the strings in declaration order, independently
/// of the sparse relocation numbers assigned by the ABI.
#[macro_export]
macro_rules! define_relocations {
    ($lookup_vis:vis fn $lookup:ident; $($(#[$attr:meta])* $vis:vis $name:ident = $value:expr),+ $(,)?) => {
        $($(#[$attr])* $vis const $name: u32 = $value;)+

        $lookup_vis fn $lookup(rtype: u32) -> Option<&'static str> {
            #[allow(non_camel_case_types, reason = "use the ABI spellings as indices")]
            enum Index { $($name,)+ Count }

            const NAMES: $crate::IndexedNames<{ Index::Count as usize }> =
                $crate::IndexedNames::new(concat!($(stringify!($name), "\0",)+));
            NAMES.get(match rtype {
                $($name => Index::$name as usize,)+
                _ => return None,
            })
        }
    };
    ($($(#[$attr:meta])* $vis:vis $name:ident = $value:expr),+ $(,)?) => {
        $crate::define_relocations! {
            pub fn rtype_name;
            $($(#[$attr])* $vis $name = $value,)+
        }
    };
}

#[cfg(test)]
mod tests {
    use super::IndexedNames;
    use std::vec::Vec;

    #[test]
    fn preserves_empty_entries_and_checks_index_without_wrapping() {
        const NAMES: IndexedNames<4> = IndexedNames::new("first\0\0third\0\0");
        assert_eq!(
            (0..4).map(|i| NAMES.get(i)).collect::<Vec<_>>(),
            [Some("first"), Some(""), Some("third"), Some("")]
        );
        assert_eq!(NAMES.get(4), None);
        assert_eq!(NAMES.get(usize::MAX), None);
        assert_eq!(IndexedNames::<0>::new("").get(0), None);
    }

    #[test]
    fn rejects_invalid_pool_shapes_and_offset_overflow() {
        assert!(std::panic::catch_unwind(|| IndexedNames::<1>::new("missing delimiter")).is_err());
        assert!(std::panic::catch_unwind(|| IndexedNames::<1>::new("one\0two\0")).is_err());
        assert!(std::panic::catch_unwind(|| IndexedNames::<2>::new("one\0")).is_err());
        assert!(std::panic::catch_unwind(|| IndexedNames::<1>::new("é\0")).is_err());
        static TOO_LARGE: [u8; 65_536] = [0; 65_536];
        let pool = std::str::from_utf8(&TOO_LARGE).unwrap();
        assert!(std::panic::catch_unwind(|| IndexedNames::<1>::new(pool)).is_err());
    }
}
