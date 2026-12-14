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

type Elf64View = View<25>;
struct View<const SIZE: usize>;
impl<const SIZE: usize> View<SIZE> {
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
        (SIZE <= len).then_some(0..SIZE)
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

// Use production CREL parsing and the production byte edit. Model just
// the already admitted section and the relocation directory entry.
mod wire {
    use super::{
        Copy, LEN, PreservedField, SHT_CREL, SHT_REL, SHT_RELA, START, SectionCopyRecord, Shape, Vec, hash_ranges,
        placed_data, read_u32_le, read_u64_le,
    };
    use ::bald_elf_crel::unboxed as bald_elf_crel;
    type Elf64View = super::View<5>;
    include!("build.rs");

    #[kani::proof]
    #[kani::unwind(4)]
    fn wire_crel_edits_only_unrelocated_bytes() {
        let scale = kani::any::<u8>() & 3;
        let first = kani::any::<u8>() & 15;
        let delta = kani::any::<u8>() & 15;
        let a = usize::from(first) << scale;
        let b = usize::from(first + delta) << scale;
        let (x, w) = if kani::any() { (1u8, 8) } else { (2, 4) };
        let (y, v) = if kani::any() { (24u8, 8) } else { (11, 4) };
        let mut data: [u8; START + LEN] = kani::any();
        data[..5].copy_from_slice(&[20 | scale, first << 3 | 2, x, delta << 3 | 2, y.wrapping_sub(x) & 127]);
        let job = SectionCopyRecord::new(bald_input_types::SectionId::from_usize_unchecked(1), 1, LEN as u64);
        let plan = build(&data, &[job]);
        assert!(plan.is_some() == (a + w <= LEN && b + v <= LEN));
        kani::cover!(a + w <= LEN && b + v > LEN && plan.is_none(), "scaled second field exceeds section");
        let Some(plan) = plan else { return };
        let original: [u8; LEN + 2] = kani::any();
        let mut image = original;
        for copy in plan.copies {
            copy.apply(&data, &mut image).unwrap();
        }
        let i = usize::from(kani::any::<u8>() & 31);
        let protected = (a..a + w).contains(&i) || (b..b + v).contains(&i);
        let expected = if protected { original[1 + i] } else { data[START + i] };
        assert_eq!(image[1 + i], expected);
        assert_eq!(image[0], original[0]);
        assert_eq!(image[LEN + 1], original[LEN + 1]);
        kani::cover!(scale == 2 && a + w <= i && i < b && image[1 + i] != original[1 + i], "raw gap changed");
        kani::cover!(a < b && b <= i && i < a + w && image[1 + i] != data[START + i], "overlapping field preserved");
    }
}

// Check the admission and directory assumptions of the copy proof on a
// four-section ELF64 object. The wire proof needs just the two disjoint
// byte slices and represents them at offsets 0 and 17.
mod admission {
    use super::super::{Elf64View, placed_data};
    use super::{LEN, SHT_CREL, SectionCopyRecord};
    const START: usize = 64;
    const NAMES: usize = START + LEN;
    const CREL: usize = NAMES + 7;
    const TABLE: usize = 112;
    const SECTION: usize = TABLE + 64;
    const RELOCS: usize = SECTION + 64;
    const STRINGS: usize = RELOCS + 64;

    fn object(writable: bool, stream: [u8; 5]) -> [u8; STRINGS + 64] {
        let mut data = [0u8; STRINGS + 64];
        data[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        data[16] = 1;
        data[18] = 62;
        data[20] = 1;
        data[40] = TABLE as u8;
        data[52] = 64;
        data[58] = 64;
        data[60] = 4;
        data[62] = 3;
        data[SECTION] = 1;
        data[SECTION + 4] = 1;
        data[SECTION + 8] = 2 | u8::from(writable);
        data[SECTION + 24] = START as u8;
        data[SECTION + 32] = LEN as u8;
        data[RELOCS + 4..RELOCS + 8].copy_from_slice(&SHT_CREL.to_le_bytes());
        data[RELOCS + 24] = CREL as u8;
        data[RELOCS + 32] = stream.len() as u8;
        data[RELOCS + 44] = 1;
        data[RELOCS + 56] = 1;
        data[STRINGS + 4] = 3;
        data[STRINGS + 24] = NAMES as u8;
        data[STRINGS + 32] = 7;
        data[START..NAMES].copy_from_slice(&kani::any::<[u8; LEN]>());
        data[NAMES..CREL].copy_from_slice(b"\0.data\0");
        data[CREL..CREL + 5].copy_from_slice(&stream);
        data
    }

    #[kani::proof]
    #[kani::unwind(7)]
    fn writable_section_and_crel_ranges_are_isolated() {
        let writable = kani::any();
        let data = object(writable, kani::any());
        let job = SectionCopyRecord::new(bald_input_types::SectionId::from_usize_unchecked(1), 1, LEN as u64);
        let jobs = [job];
        let ranges = placed_data(&data, &jobs).unwrap();
        assert!(ranges.len() == usize::from(writable));
        kani::cover!(!writable && ranges.is_empty(), "read-only section skipped");
        if !writable {
            return;
        }
        assert!(ranges[0].0 == (START..START + LEN));
        let view = Elf64View::parse(&data).unwrap();
        let mut matches = view.sections().filter(|s| s.info() == 1);
        let reloc = matches.next().unwrap();
        assert!(matches.next().is_none());
        assert!(reloc.section_type() == SHT_CREL);
        let table = reloc.file_range(data.len()).unwrap();
        assert!(table == (CREL..CREL + 5));
        kani::cover!(ranges[0].0.end <= table.start, "writable data and separate CREL bytes");
    }
}
