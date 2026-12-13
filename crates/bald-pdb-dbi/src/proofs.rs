#[kani::proof]
#[kani::unwind(6)]
fn checksum_positions_follow_serialized_order() {
    use bald_pdb_model::Contribution;
    let mut stream = [0u8; 296];
    // Emit two module records with a short name or a longer name that
    // crosses the next four-byte boundary. The second string is empty.
    let mut pos = 64usize;
    let mut checksums = [0; 2];
    for checksum in &mut checksums {
        *checksum = pos + 24;
        pos += 64;
        let n = if kani::any() { 3 } else { 1 };
        stream[pos..pos + n].fill(b'a');
        pos += (n + 2).next_multiple_of(4);
    }
    stream[24..28].copy_from_slice(&((pos - 64) as u32).to_le_bytes());
    pos += 4;
    let order = if kani::any() { [2u32, 0, 1] } else { [1, 2, 0] };
    let mut expected = [0; 3];
    for i in order {
        expected[i as usize] = pos + 20;
        pos += 28;
    }
    let inputs = [0u16, 1, 0].map(|module| Contribution {
        module,
        section: 1,
        offset: 0,
        size: 0,
        characteristics: 0,
        data_crc: 0,
    });
    let result = super::checksum_offsets(&stream[..pos], &order, &inputs).unwrap();
    for i in 0..3 {
        assert_eq!(result[i][0] + expected[i], pos);
        if i < 2 {
            assert_eq!(result[i][1] + checksums[i], pos);
        } else {
            assert_eq!(result[i][1], 0);
        }
    }
    kani::cover!(checksums[1] - checksums[0] == 72 && order[0] == 2, "padded name and reordered contribution");
}
// These names are plain ASCII. Their restoration is the identity.
#[allow(dead_code, reason = "called through kani::stub")]
fn plain_name(name: &[u8]) -> std::borrow::Cow<'_, [u8]> {
    assert!(name.len() <= 2 && name.iter().all(|&b| b != 0));
    std::borrow::Cow::Borrowed(name)
}
// The harness runs outside a worker pool. Model first occurrences for
// these three rows without starting parallel work in the verifier.
#[allow(dead_code, reason = "called through kani::stub")]
fn outside_blocking_section() -> bool {
    false
}
#[allow(dead_code, reason = "called through kani::stub")]
fn owners(_: &bald_par::Par, candidates: &[(u64, &[u8])]) -> Vec<u32> {
    assert!(candidates.len() == 3);
    assert!(candidates[0] != candidates[1]);
    assert!(candidates[2] == candidates[0] || candidates[2] == candidates[1]);
    vec![0, 1, u32::from(candidates[2] == candidates[1])]
}
#[kani::proof]
#[kani::stub(rayon::in_blocking_section, outside_blocking_section)]
#[kani::stub(bald_pdb_index::index::first_occurrences, owners)]
#[kani::stub(bald_input_file_name::restore, plain_name)]
#[kani::unwind(4)]
fn shared_names_use_first_offset() {
    // Header with two modules, two references in the first, one in the second.
    let mut out = Vec::with_capacity(32);
    out.extend_from_slice(&[2, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0]);
    out.extend_from_slice(&[0; 12]);
    let duplicate: bool = kani::any();
    let names = [(1, &b"a"[..]), (2, &b"bc"[..]), if duplicate { (1, &b"a"[..]) } else { (2, &b"bc"[..]) }];
    assert!(bald_par::Par::enter(|par| super::append_names(par, &mut out, 12, &names)).is_ok());
    assert_eq!(out.len(), 32);
    assert_eq!(out[2], 2);
    let at = |i: usize| u32::from_le_bytes(out[i..i + 4].try_into().unwrap());
    assert_eq!((at(12), at(16), at(20)), (0, 2, if duplicate { 0 } else { 2 }));
    assert_eq!(at(24), u32::from_le_bytes(*b"a\0bc"));
    assert_eq!(at(28), 0);
    kani::cover!(duplicate, "cross-module alias");
}

mod file_info {
    use crate::{ByteOrder, Le};
    // The file-info serializer writes no more than 36 bytes in this fixture.
    // Use checked storage to avoid modeling growth and allocator internals.
    struct Vec<T> {
        data: [T; 36],
        n: usize,
    }
    impl<T> std::ops::Deref for Vec<T> {
        type Target = [T];
        fn deref(&self) -> &Self::Target {
            &self.data[..self.n]
        }
    }
    impl<T> std::ops::DerefMut for Vec<T> {
        fn deref_mut(&mut self) -> &mut Self::Target {
            &mut self.data[..self.n]
        }
    }
    impl Vec<u8> {
        fn new() -> Self {
            Self { data: [0xff; 36], n: 0 }
        }
        fn extend_from_slice(&mut self, bytes: &[u8]) {
            for &byte in bytes {
                self.push(byte);
            }
        }
        fn push(&mut self, byte: u8) {
            self.data[self.n] = byte;
            self.n += 1;
        }
        fn resize(&mut self, n: usize, value: u8) {
            assert!(self.n <= n && value == 0);
            self.data[self.n..n].fill(value);
            self.n = n;
        }
    }
    fn push16(out: &mut Vec<u8>, word: u16) {
        out.extend_from_slice(&word.to_le_bytes());
    }
    fn pad4(out: &mut Vec<u8>) {
        while !out.len().is_multiple_of(4) {
            out.push(0);
        }
    }
    mod bald_pdb_index {
        pub mod index {
            pub fn first_occurrences(_: &super::super::Par, names: &[(u64, &[u8])]) -> [u32; 3] {
                assert!(names.len() == 3 && names[0] != names[1]);
                assert!(names[2] == names[0] || names[2] == names[1]);
                [0, 1, u32::from(names[2] == names[1])]
            }
        }
    }
    // The builder owns the counts and row order. Model the parallel iterator
    // by its ordered serial traversal, and the index by full-byte lookup.

    // Source strings are immutable here. Borrow static ASCII slices and
    // provide the only module field the file-info writer reads.
    type String = &'static str;
    struct DbiModule<'a> {
        sources: &'a [String],
    }
    type Result<T, E = ()> = std::result::Result<T, E>;
    trait Context<T> {
        fn context(self, _: &str) -> Result<T>;
    }
    impl<T> Context<T> for Option<T> {
        fn context(self, _: &str) -> Result<T> {
            self.ok_or(())
        }
    }
    fn int_context(_: std::num::TryFromIntError, _: &str) {}
    struct Par;
    struct Modules<'a>(&'a [DbiModule<'a>]);
    impl Par {
        fn iter<'a>(&self, modules: &'a [DbiModule<'a>]) -> Modules<'a> {
            Modules(modules)
        }
    }
    struct Names<T>([T; 3]);
    impl<T: Copy + Default> Names<T> {
        fn collect(self) -> Vec<T> {
            let mut data = [T::default(); 36];
            data[..3].copy_from_slice(&self.0);
            Vec { data, n: 3 }
        }
    }
    impl<'a> Modules<'a> {
        fn flat_map_iter<I: IntoIterator>(self, f: impl FnMut(&'a DbiModule<'a>) -> I) -> Names<I::Item> {
            let mut f = f;
            assert!(self.0.len() == 3);
            let a = f(&self.0[0]).into_iter();
            let mut empty = f(&self.0[1]).into_iter();
            let b = f(&self.0[2]).into_iter();
            assert!(empty.next().is_none());
            let mut ordered = a.chain(b);
            let rows = [ordered.next().unwrap(), ordered.next().unwrap(), ordered.next().unwrap()];
            assert!(ordered.next().is_none());
            Names(rows)
        }
    }
    // Deliberately collide every hash. The owner model above compares
    // complete (hash, bytes) pairs. The serializer still performs lookup,
    // offset backreferences, name restoration and padding in production order.
    mod rustc_hash {
        #[derive(Default)]
        pub struct FxHasher;
        impl std::hash::Hasher for FxHasher {
            fn write(&mut self, _: &[u8]) {}
            fn finish(&self) -> u64 {
                0
            }
        }
    }
    include!("file_info.rs");

    #[kani::proof]
    #[kani::stub(bald_input_file_name::restore, super::plain_name)]
    #[kani::unwind(4)]
    fn file_info_decodes_module_counts_and_unique_strings() {
        let split = 1 + usize::from(kani::any::<bool>());
        let duplicate_first = kani::any::<bool>();
        let a = "ab";
        let b = "c";
        let row = [a, b, if duplicate_first { a } else { b }];
        let modules = [&row[..split], &row[0..0], &row[split..]].map(|sources| DbiModule { sources });
        let table = build_file_info(&Par, &modules).unwrap();
        let word = |at: usize| u16::from_le_bytes([table[at], table[at + 1]]) as usize;
        assert!(word(0) == 3 && word(2) == 2);
        assert!(word(4) == 0 && word(6) == 1 && word(8) == 2);
        assert!(word(10) == split && word(12) == 0 && word(14) == 3 - split);
        let offset = |i: usize| u32::from_le_bytes(table[16 + i * 4..20 + i * 4].try_into().unwrap()) as usize;
        assert!(offset(0) == 0 && offset(1) == a.len() + 1);
        assert!(offset(2) == if duplicate_first { 0 } else { a.len() + 1 });
        let bytes = |at: usize| u32::from_le_bytes(table[at..at + 4].try_into().unwrap());
        assert!(table.len() == 36 && bytes(28) == u32::from_le_bytes(*b"ab\0c"));
        assert!(bytes(32) == 0); // NUL terminator and three padding bytes
        kani::cover!(split == 2 && duplicate_first, "empty module, cross-module alias and three padding bytes");
        kani::cover!(split == 1 && !duplicate_first, "final module repeats its own name");
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn module_index_survives_dbi_encoding_without_aliasing_nil() {
    use super::{ModuleStream, ModuleStreamIndex, write_module_stream};

    let raw: u16 = kani::any();
    let result = ModuleStreamIndex::checked(raw);
    assert!(result.is_some() == (raw != 0xffff));
    kani::cover!(result.is_none() && raw == 0xffff, "reject reserved module index");
    let Some(index) = result else { return };
    let (present, stripped): (bool, bool) = kani::any();
    let (symbols_size, c13_size): (u32, u32) = kani::any();
    let stream = present.then_some(ModuleStream { index, symbols_size, c13_size });
    let mut bytes = [0; 64];
    write_module_stream(&mut bytes, stream.as_ref(), stripped);
    let word = |at: usize| u16::from_le_bytes([bytes[at], bytes[at + 1]]);
    let size = |at: usize| u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]]);
    let visible = present && !stripped;
    assert!(word(34) == if visible { raw } else { 0xffff });
    assert!(size(36) == if visible { symbols_size } else { 0 });
    assert!(size(44) == if visible { c13_size } else { 0 });
    kani::cover!(visible && raw == 0, "zero stream index");
    kani::cover!(visible && raw == 65534, "highest present stream");
    kani::cover!(!stripped && !present, "streamless import module");
    kani::cover!(stripped && present && symbols_size != 0, "stripped private stream");
}

// Observe an arbitrary byte of the next record, independent of the number
// and sizes of the records already appended. X52 checks raw index admission.
#[kani::proof]
#[kani::unwind(3)]
fn module_header_preserves_every_field() {
    use super::{ModuleStream, ModuleStreamIndex, module_header};

    let first: Option<[u8; 28]> = kani::any();
    let (sources, ec_name, stripped): (usize, u32, bool) = kani::any();
    let (raw, symbols_size, c13_size): (u16, u32, u32) = kani::any();
    let stream = ModuleStreamIndex::checked(raw).map(|index| ModuleStream { index, symbols_size, c13_size });
    let header = module_header(first.as_ref(), stream.as_ref(), sources, ec_name, stripped);
    assert!(header.is_ok() == (stripped || sources <= 65535));
    kani::cover!(header.is_err(), "reject an oversized source count");
    let Ok(bytes) = header else { return };

    let i: usize = kani::any();
    kani::assume(i < 64);
    let expected = match i {
        4..=31 => first.map_or(0, |data| data[i - 4]),
        34..=35 => {
            if stripped {
                0xff
            } else {
                raw.to_le_bytes()[i - 34]
            }
        }
        36..=39 if !stripped && raw != 65535 => symbols_size.to_le_bytes()[i - 36],
        44..=47 if !stripped && raw != 65535 => c13_size.to_le_bytes()[i - 44],
        48..=49 if !stripped => sources.to_le_bytes()[i - 48],
        60..=63 if !stripped => ec_name.to_le_bytes()[i - 60],
        _ => 0,
    };
    assert!(bytes[i] == expected);
    kani::cover!(stripped && sources > 65535 && i == 31 && bytes[i] != 0, "stripping keeps the contribution");
    kani::cover!(raw == 65535 && !stripped && i == 60 && bytes[i] != 0, "streamless module retains EC name");
    kani::cover!(!stripped && sources == 65535 && i == 49, "maximum source count");
    kani::cover!(raw == 65534 && !stripped && i == 47 && bytes[i] != 0, "last visible C13 size byte");
}
