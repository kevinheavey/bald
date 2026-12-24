//! Code bodies exclude imports. Function indices include them, even in table entries.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BodyIndex(pub u32);

#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct FunctionIndex(pub u32);

#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct TypeIndex(pub u32);

#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct TableSlot(pub u32);

impl BodyIndex {
    pub fn function(self, imports: u32) -> FunctionIndex {
        FunctionIndex(imports + self.0)
    }
}

impl FunctionIndex {
    pub fn body(self, imports: u32) -> Option<BodyIndex> {
        self.0.checked_sub(imports).map(BodyIndex)
    }
}

/// Keep the origin in the existing Option discriminant. Outgrown bodies
/// retain their original index because the old slot becomes a thunk.
#[derive(Clone, Copy)]
pub enum Placement {
    Retained(BodyIndex),
    Appended(BodyIndex),
}

impl Placement {
    pub fn index(self) -> BodyIndex {
        match self {
            Self::Retained(index) | Self::Appended(index) => index,
        }
    }
}

const _: () = assert!(size_of::<Option<Placement>>() == size_of::<Option<u32>>());

#[test]
fn imported_functions_have_no_body() {
    assert_eq!(FunctionIndex(2).body(3), None);
    assert_eq!(FunctionIndex(3).body(3), Some(BodyIndex(0)));
    assert_eq!(BodyIndex(7).function(3), FunctionIndex(10));
}

/// Indices into an input object's code and data vectors respectively.
#[derive(Clone, Copy)]
pub enum ChunkRef {
    Code(usize, usize),
    Data(usize, usize),
}

const _: () = assert!(size_of::<ChunkRef>() == size_of::<(usize, bool, usize)>());

impl ChunkRef {
    pub fn defined(object: usize, symbol: &bald_wasm_object::object::Symbol<'_>, imports: usize) -> Option<Self> {
        let index = symbol.index as usize;
        match symbol.kind {
            0 => Some(Self::Code(object, index.checked_sub(imports)?)),
            1 => Some(Self::Data(object, index)),
            _ => None,
        }
    }

    pub fn object(self) -> usize {
        match self {
            Self::Code(p, _) | Self::Data(p, _) => p,
        }
    }

    pub fn unplaced(self, record: &bald_wasm_replace_state::Object) -> bool {
        let (slots, index) = match self {
            Self::Code(_, i) => (&record.unplaced.0, i),
            Self::Data(_, i) => (&record.unplaced.1, i),
        };
        slots.binary_search(&(index as u32)).is_ok()
    }
}

#[test]
fn unplaced_chunks_keep_separate_code_and_data_namespaces() {
    let record = bald_wasm_replace_state::Object { unplaced: (vec![1], vec![2]), ..Default::default() };
    assert!(ChunkRef::Code(0, 1).unplaced(&record));
    assert!(!ChunkRef::Data(0, 1).unplaced(&record));
    assert!(ChunkRef::Data(0, 2).unplaced(&record));
    assert!(!ChunkRef::Code(0, 2).unplaced(&record));
}

#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClaimedRange(u64);

#[derive(Clone, Copy)]
pub enum SegmentPlacement {
    Retained(ClaimedRange),
    Constant(ClaimedRange),
    Existing(u64),
    New(u64),
}
const _: () = assert!(size_of::<Option<SegmentPlacement>>() == size_of::<Option<u64>>());

impl SegmentPlacement {
    pub fn base(self) -> u64 {
        match self {
            Self::Retained(r) | Self::Constant(r) => r.0,
            Self::Existing(at) | Self::New(at) => at,
        }
    }
}
/// Data addresses claimed, as (start, end) by start.
#[derive(Default)]
pub struct Claimed(std::collections::BTreeMap<u64, u64>);

#[inline(always)]
fn claim_end(base: u64, len: u64, preceding_end: impl FnOnce(u64) -> Option<u64>) -> Option<u64> {
    let end = base.checked_add(len.max(1))?;
    if preceding_end(end).is_some_and(|prev| prev > base) {
        return None;
    }
    Some(end)
}

// Only the predecessor lookup and the final insertion depend on the
// ordered index. Keep admission and publication in one operation.
trait ClaimIndex {
    fn preceding_end(&self, bound: u64) -> Option<u64>;
    fn insert(&mut self, base: u64, end: u64);
}

impl ClaimIndex for Claimed {
    #[inline(always)]
    fn preceding_end(&self, bound: u64) -> Option<u64> {
        self.0.range(..bound).next_back().map(|(_, &e)| e)
    }

    #[inline(always)]
    fn insert(&mut self, base: u64, end: u64) {
        self.0.insert(base, end);
    }
}

#[inline(always)]
fn reserve(index: &mut impl ClaimIndex, base: u64, len: u64) -> Option<ClaimedRange> {
    let end = claim_end(base, len, |bound| index.preceding_end(bound))?;
    index.insert(base, end);
    Some(ClaimedRange(base))
}

impl Claimed {
    /// Claim `len` bytes at `base` unless another claim overlaps them.
    pub fn claim(&mut self, base: u64, len: u64) -> Option<ClaimedRange> {
        reserve(self, base, len)
    }
}

#[test]
fn distinct_claims_must_not_overlap() {
    let mut c = Claimed::default();
    assert!(c.claim(64, 8).is_some());
    assert!(c.claim(68, 4).is_none());
    assert!(c.claim(60, 8).is_none());
    assert!(c.claim(72, 4).is_some());
}

impl Claimed {
    /// Every claim, as (start, end) by start.
    pub fn ranges(&self) -> Vec<(u64, u64)> {
        self.0.iter().map(|(&start, &end)| (start, end)).collect()
    }

    /// Aliases within one segment must agree on its original base.
    pub fn retain(&mut self, slot: &mut Option<SegmentPlacement>, base: u64, len: u64) -> Result<(), &'static str> {
        match *slot {
            Some(SegmentPlacement::Retained(range)) if range.0 == base => Ok(()),
            Some(_) => Err("aliases disagree on the retained segment address"),
            None => {
                let range = self.claim(base, len).ok_or("retained data segments overlap")?;
                *slot = Some(SegmentPlacement::Retained(range));
                Ok(())
            }
        }
    }
}
#[test]
fn only_aliases_of_the_same_segment_can_share_a_claim() {
    let mut claims = Claimed::default();
    let mut first = None;
    let mut second = None;
    claims.retain(&mut first, 64, 8).unwrap();
    claims.retain(&mut first, 64, 8).unwrap();
    assert!(claims.retain(&mut first, 80, 8).is_err());
    assert!(claims.retain(&mut second, 68, 4).is_err());
    assert!(second.is_none());
}

#[test]
fn empty_claims_reserve_one_byte_and_overflow_leaves_no_claim() {
    let mut c = Claimed::default();
    assert!(c.claim(u64::MAX - 1, 2).is_none());
    assert!(c.claim(u64::MAX, 0).is_none());
    assert!(c.claim(u64::MAX - 1, 0).is_some());
    assert!(c.claim(u64::MAX - 1, 1).is_none());
    assert!(c.claim(u64::MAX - 2, 1).is_some());
}

#[test]
fn reverse_adjacent_claims_fill_the_ordered_map_across_nodes() {
    // Insert 128 touching intervals, alternating three-byte and empty
    // segments. Each reverse insertion ends exactly at the next start.
    for origin in [0, u64::MAX - 256] {
        let mut claims = Claimed::default();
        for i in (0..64).rev() {
            let at = origin + 4 * i;
            assert_eq!(claims.claim(at + 1, 3), Some(ClaimedRange(at + 1)));
            assert_eq!(claims.claim(at, 0), Some(ClaimedRange(at)));
            assert_eq!(claims.claim(at, 2), None);
            assert_eq!(claims.claim(at + 2, 1), None);
        }
        let expected = (0..64).flat_map(|i| {
            let at = origin + 4 * i;
            [(at, at + 1), (at + 1, at + 4)]
        });
        assert!(claims.0.into_iter().eq(expected));
    }
}
