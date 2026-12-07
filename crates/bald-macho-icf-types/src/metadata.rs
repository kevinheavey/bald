use crate::{hash, hash_bytes};
use bald_binary_read::{read_u32_le, read_u64_le};
use bald_macho_ids::{InputSectionId, SymbolId};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_names::NameId;
use bald_macho_types::{ARM64_RELOC_POINTER_TO_GOT, CPU_TYPE_ARM64, CPU_TYPE_X86_64, RelocationInfo, X86_64_RELOC_GOT};

const LSDA_SEED: u64 = 0x7d37_c013;

/// Order of relocation addresses as stored in the input section.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelocationOrder {
    Ascending,
    Descending,
    Unordered,
}

impl RelocationOrder {
    #[inline]
    pub fn of(relocs: &[RelocationInfo]) -> Self {
        if relocs.windows(2).all(|r| r[0].r_address <= r[1].r_address) {
            Self::Ascending
        } else if relocs.windows(2).all(|r| r[0].r_address >= r[1].r_address) {
            Self::Descending
        } else {
            Self::Unordered
        }
    }
}

/// Relocation indices computed for a table's final byte range.
#[derive(Clone, Copy)]
pub struct RelocationSpan {
    from: u32,
    to: u32,
}

#[derive(Clone, Copy)]
pub struct MetadataRange<S = RelocationSpan> {
    section: InputSectionId,
    start: u32,
    end: u32,
    order: RelocationOrder,
    span: S,
}

/// File-backed LSDA bytes whose end can still be clipped by the next table.
/// Only a prepared range can supply relocations to ICF.
///
/// ```compile_fail,E0599
/// use bald_macho_icf_types::metadata::PendingMetadataRange;
/// use bald_macho_input::MachoObject;
/// fn read_early(range: PendingMetadataRange, object: &MachoObject) {
///     let _ = range.relocations(object);
/// }
/// ```
pub type PendingMetadataRange = MetadataRange<Unprepared>;

/// A pending range has no cached relocation indices.
pub struct Unprepared;

impl<S> MetadataRange<S> {
    #[inline]
    pub fn section(&self) -> InputSectionId {
        self.section
    }

    #[inline]
    pub fn start(&self) -> u32 {
        self.start
    }
}

impl PendingMetadataRange {
    /// A file-backed LSDA with nonempty bounds representable by Mach-O relocation addresses.
    #[inline]
    pub fn new(
        section: InputSectionId,
        input: &MachoSection,
        offset: u64,
        order: impl FnOnce() -> RelocationOrder,
    ) -> Option<Self> {
        if offset >= input.size || input.size > i32::MAX as u64 || input.is_zerofill() {
            return None;
        }
        Some(Self { section, start: offset as u32, end: input.size as u32, order: order(), span: Unprepared })
    }

    #[inline]
    pub fn limit_end(&mut self, boundary: u64) {
        if boundary > u64::from(self.start) && boundary < u64::from(self.end) {
            self.end = boundary as u32;
        }
    }

    /// Consume the final byte bounds and cache the relocation span for all subsequent reads.
    #[inline]
    pub fn prepare(self, object: &MachoObject, previous: Option<MetadataRange>) -> MetadataRange {
        let (from, to) = self.relocation_bounds(object, previous);
        MetadataRange {
            section: self.section,
            start: self.start,
            end: self.end,
            order: self.order,
            span: RelocationSpan { from, to },
        }
    }

    fn relocation_bounds(&self, object: &MachoObject, previous: Option<MetadataRange>) -> (u32, u32) {
        let all = &object.sections[self.section.index()].relocs;
        let (start, end) = (self.start as i32, self.end as i32);
        if let Some(prev) = previous
            && prev.section == self.section
            && prev.order == self.order
            && prev.end == self.start
        {
            if self.order == RelocationOrder::Ascending {
                let mut to = prev.span.to as usize;
                while to < all.len() && all[to].r_address < end {
                    to += 1;
                }
                return (prev.span.to, to as u32);
            }
            if self.order == RelocationOrder::Descending {
                let mut from = prev.span.from as usize;
                while from > 0 && all[from - 1].r_address < end {
                    from -= 1;
                }
                return (from as u32, prev.span.from);
            }
        }
        let (from, to) = match self.order {
            RelocationOrder::Ascending => {
                (all.partition_point(|r| r.r_address < start), all.partition_point(|r| r.r_address < end))
            }
            RelocationOrder::Descending => {
                (all.partition_point(|r| r.r_address >= end), all.partition_point(|r| r.r_address >= start))
            }
            RelocationOrder::Unordered => (0, all.len()),
        };
        (from as u32, to as u32)
    }
}

impl MetadataRange {
    #[inline]
    fn bytes<'a>(&self, object: &'a MachoObject) -> &'a [u8] {
        &object.section_bytes(&object.sections[self.section.index()])[self.start as usize..self.end as usize]
    }

    #[inline]
    pub fn relocations<'a>(&self, object: &'a MachoObject) -> impl DoubleEndedIterator<Item = &'a RelocationInfo> + 'a {
        let all = &object.sections[self.section.index()].relocs;
        let (start, end, order) = (self.start as i32, self.end as i32, self.order);
        all[self.span.from as usize..self.span.to as usize]
            .iter()
            .filter(move |r| order != RelocationOrder::Unordered || (r.r_address >= start && r.r_address < end))
    }

    // ARM64 POINTER_TO_GOT replaces the entire field, ignoring its input
    // contents. Clang puts different in-object displacements there even
    // when two type-table entries resolve to the same GOT slot. Other
    // fields retain their implicit addends and must compare byte for byte.
    #[inline]
    fn chunks<'a>(&self, object: &'a MachoObject) -> impl Iterator<Item = &'a [u8]> + 'a {
        let bytes = self.bytes(object);
        let start = self.start as usize;
        let mask = object.cputype == CPU_TYPE_ARM64 && self.order != RelocationOrder::Unordered;
        let mut relocs = self.relocations(object);
        let reverse = self.order == RelocationOrder::Descending;
        let mut offset = 0;
        let mut done = false;
        std::iter::from_fn(move || {
            if done {
                return None;
            }
            while let Some(r) = if reverse { relocs.next_back() } else { relocs.next() } {
                if mask && r.r_type() == ARM64_RELOC_POINTER_TO_GOT {
                    let at = r.r_address as usize - start;
                    let end = at.saturating_add(r.field_width());
                    if at >= offset && end <= bytes.len() {
                        let chunk = &bytes[offset..at];
                        offset = end;
                        return Some(chunk);
                    }
                }
            }
            done = true;
            Some(&bytes[offset..])
        })
    }

    /// Exact inline signature for clang's common one-type catch table.
    /// The final field is replaced on arm64 and keeps its addend on x86_64.
    pub fn inline_signature(&self, object: &MachoObject) -> Option<[u64; 3]> {
        let section = &object.sections[self.section.index()];
        if self.end - self.start != 20
            || self.order == RelocationOrder::Unordered
            || section.flags != 0
            || !section.in_segment(bald_macho_types::Segment::Text)
            || section.sectname != "__gcc_except_tab"
        {
            return None;
        }
        let mut relocs = self.relocations(object);
        let r = relocs.next()?;
        if relocs.next().is_some()
            || r.r_address as u32 - self.start != 16
            || r.field_width() != 4
            || !r.is_extern()
            || !r.pcrel()
        {
            return None;
        }
        let arm = object.cputype == CPU_TYPE_ARM64 && r.r_type() == ARM64_RELOC_POINTER_TO_GOT;
        if !arm && !(object.cputype == CPU_TYPE_X86_64 && r.r_type() == X86_64_RELOC_GOT) {
            return None;
        }
        let bytes = self.bytes(object);
        let field = if arm { 0 } else { u64::from(read_u32_le(bytes, 16)?) };
        Some([read_u64_le(bytes, 0)?, read_u64_le(bytes, 8)?, field | (u64::from(r.r_info & 0xff00_0000) << 32)])
    }

    fn shape(&self, object: &MachoObject) -> u64 {
        let mut seed = hash(LSDA_SEED, u64::from(self.end - self.start));
        for chunk in self.chunks(object) {
            seed = hash_bytes(seed, chunk);
        }
        for r in self.relocations(object) {
            seed = hash(seed, u64::from(r.r_info & 0xff00_0000) | (((r.r_address as u32 - self.start) as u64) << 32));
        }
        seed
    }

    fn equivalent(&self, other: &Self, a: &MachoObject, b: &MachoObject) -> bool {
        let (asec, bsec) = (&a.sections[self.section.index()], &b.sections[other.section.index()]);
        (self.order == RelocationOrder::Unordered) == (other.order == RelocationOrder::Unordered)
            && self.end - self.start == other.end - other.start
            && asec.flags == bsec.flags
            && asec.sectname == bsec.sectname
            && asec.segname == bsec.segname
            && self
                .relocations(a)
                .map(|r| (r.r_address as u32 - self.start, r.r_info & 0xff00_0000))
                .eq(other.relocations(b).map(|r| (r.r_address as u32 - other.start, r.r_info & 0xff00_0000)))
            && (self.bytes(a) == other.bytes(b) || self.chunks(a).eq(other.chunks(b)))
    }
}

/// Inline tables and general borrowed tables are alternatives: keeping both
/// in each frame wasted cache space on objects with hundreds of handlers.
pub enum ExceptionTable {
    Absent(Option<SymbolId>),
    Borrowed {
        range: MetadataRange,
        personality: Option<SymbolId>,
    },
    Inline {
        words: [u64; 3],
        names: [NameId; 2],
    },
    /// A present LSDA with unusable bounds prevents folding, even with another unsupported table.
    Unsupported(Option<SymbolId>),
}

pub struct UnwindRecord<T = ExceptionTable> {
    pub function: usize,
    pub offset: u64,
    pub encoding_length: u64,
    pub lsda: T,
}

/// Ordinary frames have no graph dependencies. Keep their exact scalar
/// identity in a dense table, avoiding a relocation-vector allocation per
/// leaf function just to store an unwind record index.
pub type PlainFrames = InlineRecords<[u64; 2]>;

#[derive(Default)]
pub struct ObjectUnwind {
    pub plain: Vec<PlainFrames>,
    pub exceptions: UnwindRecords,
}

impl ObjectUnwind {
    #[inline]
    pub fn plain(&self, section: usize) -> &[[u64; 2]] {
        self.plain.get(section).map_or(&[], PlainFrames::as_slice)
    }
}

impl UnwindRecord {
    #[inline]
    pub fn personality(&self) -> Option<SymbolId> {
        match &self.lsda {
            ExceptionTable::Absent(personality)
            | ExceptionTable::Unsupported(personality)
            | ExceptionTable::Borrowed { personality, .. } => *personality,
            ExceptionTable::Inline { .. } => None,
        }
    }
    #[inline]
    pub fn shape(&self, object: &MachoObject) -> u64 {
        let table = match &self.lsda {
            ExceptionTable::Absent(_) => 0,
            // Preserve the refinement seed of the former empty-range representation.
            ExceptionTable::Unsupported(_) => hash_bytes(hash(LSDA_SEED, 0), &[]),
            ExceptionTable::Borrowed { range, .. } => range.shape(object),
            ExceptionTable::Inline { words, names } => {
                names.iter().fold(words.iter().copied().fold(LSDA_SEED, hash), |h, name| hash(h, name.index() as u64))
            }
        };
        hash(hash(self.offset, self.encoding_length), table)
    }
    pub(crate) fn equivalent(&self, other: &Self, a: &MachoObject, b: &MachoObject) -> bool {
        self.offset == other.offset
            && self.encoding_length == other.encoding_length
            && match (&self.lsda, &other.lsda) {
                (ExceptionTable::Inline { words: x, names: xn }, ExceptionTable::Inline { words: y, names: yn }) => {
                    x == y && xn == yn
                }
                (ExceptionTable::Borrowed { range: x, .. }, ExceptionTable::Borrowed { range: y, .. }) => {
                    x.equivalent(y, a, b)
                }
                (ExceptionTable::Absent(_), ExceptionTable::Absent(_)) => true,
                _ => false,
            }
    }
}

/// Most input objects have one exception frame. Keep that record inline.
pub type UnwindRecords = InlineRecords<UnwindRecord>;

/// An empty collection or a single inline record avoids allocating a vector.
#[derive(Default, PartialEq, Eq)]
pub enum InlineRecords<T> {
    #[default]
    Empty,
    One(T),
    Many(Vec<T>),
}

impl<T> InlineRecords<T> {
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        match self {
            Self::Empty => &[],
            Self::One(record) => std::slice::from_ref(record),
            Self::Many(records) => records,
        }
    }
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        match self {
            Self::Empty => &mut [],
            Self::One(record) => std::slice::from_mut(record),
            Self::Many(records) => records,
        }
    }
    #[inline]
    pub fn push(&mut self, record: T) {
        match self {
            Self::Empty => *self = Self::One(record),
            Self::Many(records) => records.push(record),
            Self::One(_) => {
                let Self::One(first) = std::mem::take(self) else { unreachable!() };
                *self = Self::Many(vec![first, record]);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ExceptionTable, PendingMetadataRange, RelocationOrder, UnwindRecord};
    use bald_macho_ids::{InputSectionId, SymbolId};
    use bald_macho_input::MachoObject;
    use bald_macho_types::{CPU_TYPE_ARM64, RelocationInfo};

    #[test]
    fn relocation_order_handles_ties_and_direction_changes() {
        use RelocationOrder::{Ascending, Descending, Unordered};
        for (addresses, expected) in [
            (&[][..], Ascending),
            (&[5][..], Ascending),
            (&[5, 5][..], Ascending),
            (&[1, 1, 4][..], Ascending),
            (&[4, 4, 1][..], Descending),
            (&[4, 1, 5][..], Unordered),
        ] {
            let relocs: Vec<_> = addresses.iter().map(|&r_address| RelocationInfo { r_address, r_info: 0 }).collect();
            assert_eq!(RelocationOrder::of(&relocs), expected, "{addresses:?}");
        }
    }

    #[test]
    fn prepared_ranges_select_relocations_within_the_final_byte_bounds() {
        let id = InputSectionId::from_u32(0);
        for addresses in [[0, 2, 4, 4, 6, 8], [8, 6, 4, 4, 2, 0], [4, 0, 8, 6, 4, 2]] {
            let mut object = MachoObject::empty(CPU_TYPE_ARM64);
            object.sections[0].size = 10;
            object.sections[0].relocs = addresses.map(|r_address| RelocationInfo { r_address, r_info: 0 }).into();
            let section = &object.sections[0];
            let mut previous = None;
            for (start, end) in [(0, 4), (4, 6), (6, 10), (2, 6)] {
                let mut range =
                    PendingMetadataRange::new(id, section, start, || RelocationOrder::of(&section.relocs)).unwrap();
                range.limit_end(end);
                let range = range.prepare(&object, previous);
                let actual: Vec<_> = range.relocations(&object).map(|r| r.r_address).collect();
                let expected: Vec<_> =
                    addresses.into_iter().filter(|&a| (start as i32..end as i32).contains(&a)).collect();
                assert_eq!(actual, expected);
                previous = Some(range);
            }
        }
    }

    #[test]
    fn unsupported_exception_tables_never_fold() {
        let object = MachoObject::empty(CPU_TYPE_ARM64);
        let personality = Some(SymbolId::from_u32(2));
        let record = |lsda| UnwindRecord { function: 0, offset: 0, encoding_length: 1, lsda };
        let unsupported = record(ExceptionTable::Unsupported(personality));
        let absent = record(ExceptionTable::Absent(personality));
        assert_eq!(unsupported.personality(), personality);
        assert!(!unsupported.equivalent(&unsupported, &object, &object));
        assert!(!unsupported.equivalent(&absent, &object, &object));
        assert!(absent.equivalent(&absent, &object, &object));
    }
}
