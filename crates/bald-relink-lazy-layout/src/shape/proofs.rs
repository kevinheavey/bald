// Exercise build after section admission and CREL decoding. Supply arbitrary
// decoded rows so this includes offsets beyond the range of short encodings.
use super::{Copy, PreservedField, SHT_CREL, SHT_REL, SHT_RELA, SectionCopyRecord, read_u32_le, read_u64_le};
use std::ops::Range;

include!("build.rs");

const START: usize = 17;
const LEN: usize = 32;
fn placed_data<'a>(_: &[u8], jobs: &'a [SectionCopyRecord]) -> Option<[(Range<usize>, &'a SectionCopyRecord); 1]> {
    Some([(START..START + LEN, &jobs[0])])
}
fn hash_ranges(_: &[u8], _: &[(Range<usize>, &SectionCopyRecord)]) -> u64 {
    17
}

struct Elf64View;
impl Elf64View {
    fn parse(_: &[u8]) -> Result<Self, ()> {
        Ok(Self)
    }
    fn sections(&self) -> impl Iterator<Item = Self> {
        std::iter::once(Self)
    }
    fn info(&self) -> u32 {
        1
    }
    fn section_type(&self) -> u32 {
        SHT_CREL
    }
    fn file_range(&self, len: usize) -> Option<Range<usize>> {
        Some(0..len)
    }
}

// Carry two rows in a fixed-width fixture, not a CREL wire encoding.
// The decoder's byte-level contracts are checked in bald-elf-crel.
mod bald_elf_crel {
    pub struct CrelTable<'a>(&'a [u8]);
    pub struct Row {
        pub r_offset: u64,
        kind: u32,
    }
    impl Row {
        pub fn rtype(&self) -> u32 {
            self.kind
        }
    }
    impl<'a> CrelTable<'a> {
        pub fn parse(bytes: &'a [u8]) -> Result<Self, ()> {
            Ok(Self(bytes))
        }
        pub fn explicit(self) -> Option<Self> {
            (self.0[24] != 0).then_some(self)
        }
        pub fn decode(self) -> Result<[Row; 2], ()> {
            Ok([0, 12].map(|i| Row {
                r_offset: super::read_u64_le(self.0, i).unwrap(),
                kind: super::read_u32_le(self.0, i + 8).unwrap(),
            }))
        }
    }
}

fn width(kind: u32) -> Option<u64> {
    match kind {
        0 => Some(0),
        1 | 24 => Some(8),
        2 | 10 | 11 => Some(4),
        _ => None,
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn crel_fields_are_excluded_from_every_lazy_copy() {
    let a: u64 = kani::any();
    let b: u64 = kani::any();
    let x: u32 = kani::any();
    let y: u32 = kani::any();
    let explicit: bool = kani::any();
    let mut data = [0u8; 25];
    data[..8].copy_from_slice(&a.to_le_bytes());
    data[8..12].copy_from_slice(&x.to_le_bytes());
    data[12..20].copy_from_slice(&b.to_le_bytes());
    data[20..24].copy_from_slice(&y.to_le_bytes());
    data[24] = u8::from(explicit);
    let base = u64::from(kani::any::<u32>());
    let job = SectionCopyRecord::new(bald_input_types::SectionId::from_usize_unchecked(1), base, LEN as u64);
    let result = build(&data, &[job]);
    let valid = |offset: u64, kind| width(kind).is_some_and(|w| w == 0 || offset <= LEN as u64 - w);
    assert!(result.is_some() == (explicit && valid(a, x) && valid(b, y)));
    kani::cover!(!explicit && result.is_none(), "implicit addends");
    kani::cover!(explicit && a == u64::MAX && x == 1 && result.is_none(), "overflow");
    kani::cover!(explicit && x == 3 && result.is_none(), "unsupported");
    let Some(shape) = result else { return };
    assert!(shape.hash == 17);
    let probe = u64::from(kani::any::<u8>() % 32);
    let preserved = |start, kind| probe >= start && probe - start < width(kind).unwrap();
    let protected = preserved(a, x) || preserved(b, y);
    let mut copied = false;
    let mut end = START;
    for copy in shape.copies {
        assert!(end <= copy.source.start && !copy.source.is_empty() && copy.source.end <= START + LEN);
        assert!(copy.output == base + (copy.source.start - START) as u64);
        copied |= copy.source.contains(&(START + probe as usize));
        end = copy.source.end;
    }
    assert!(copied != protected);
    kani::cover!(a > b && x == 24 && y == 2 && protected, "descending fields");
    kani::cover!(x == 11 && y == 1 && preserved(a, x) && preserved(b, y), "overlapping fields");
    kani::cover!(x == 10 && y == 24 && a + 4 <= probe && probe < b && copied, "interior gap");
    kani::cover!(x == 0 && y == 0 && copied, "no-op rows");
}
// Two rows can give at most two windows and three gaps. Use bounded
// storage and the two-element sorting network instead of modeling growth
// and the standard library's general sort. No operation can drop a push.
pub struct Vec<T> {
    slots: [Option<T>; 3],
    len: usize,
}
impl<T> Vec<T> {
    fn new() -> Self {
        Self { slots: [None, None, None], len: 0 }
    }
    fn push(&mut self, value: T) {
        self.slots[self.len] = Some(value);
        self.len += 1;
    }
    fn sort_unstable_by_key(&mut self, key: impl Fn(&T) -> usize) {
        assert!(self.len <= 2);
        if self.len == 2 && key(self.slots[0].as_ref().unwrap()) > key(self.slots[1].as_ref().unwrap()) {
            self.slots.swap(0, 1);
        }
    }
}
impl<T> Iterator for Vec<T> {
    type Item = T;
    fn next(&mut self) -> Option<T> {
        let head = self.slots[0].take();
        self.slots[0] = self.slots[1].take();
        self.slots[1] = self.slots[2].take();
        head
    }
}
pub struct Shape {
    pub hash: u64,
    pub copies: Vec<Copy>,
}
