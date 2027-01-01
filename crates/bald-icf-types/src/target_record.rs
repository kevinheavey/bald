//! Compact storage with full semantic target views and computation-local IDs.
use bald_input_types::{InputSectionId, InputSymbolId};

use crate::{CandidateId, Target, h};

type Pool = bald_par::Mutex<Vec<Target>>;

/// One computation's reversible section ordinals and exact rare wide values.
/// Records must always be interpreted with the context that constructed them.
pub struct TargetContext {
    starts: Vec<u32>,
    wide: Pool,
}

impl TargetContext {
    pub fn new(section_counts: impl IntoIterator<Item = usize>) -> Option<Self> {
        Some(Self { starts: starts(section_counts)?, wide: Pool::new(Vec::new()) })
    }

    fn ordinal(&self, section: InputSectionId) -> Option<u32> {
        let file = section.file().index();
        let start = *self.starts.get(file)?;
        let end = *self.starts.get(file + 1)?;
        let ordinal = start.checked_add(section.section().get())?;
        (ordinal < end).then_some(ordinal)
    }

    fn section(&self, ordinal: u32) -> InputSectionId {
        let file = self.starts.partition_point(|&start| start <= ordinal) - 1;
        InputSectionId::from_usize_unchecked(file, (ordinal - self.starts[file]) as usize)
    }

    #[cold]
    fn wide_identity(&self, index: u64) -> Target {
        self.wide.with(|values| values[usize::try_from(index).expect("live target pool index")])
    }

    #[cold]
    fn store(&self, target: Target) -> CompactTarget {
        let index = self.wide.with(|values| {
            let index = u64::try_from(values.len()).expect("target pool index fits u64");
            values.push(target);
            index
        });
        // A Vec<Target> cannot contain 2^60 entries in the address space.
        assert!(index <= u64::MAX >> 4);
        let kind = if matches!(target, Target::Cand(..)) { WIDE_CAND } else { WIDE };
        CompactTarget { head: (index << 4) | kind }
    }
}

/// The first number of each file's sections among those of all files, then the end.
fn starts(section_counts: impl IntoIterator<Item = usize>) -> Option<Vec<u32>> {
    let mut starts = Vec::new();
    let mut next = 0u32;
    for count in section_counts {
        starts.push(next);
        next = next.checked_add(u32::try_from(count).ok()?)?;
    }
    starts.push(next);
    Some(starts)
}

/// Copy records have no element destructor. Pool indices are never identities,
/// hashes or persisted fields, so this type deliberately has no bare equality.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct CompactTarget {
    head: u64,
}

const _: [(); 8] = [(); std::mem::size_of::<CompactTarget>()];

const WIDE: u64 = 15;
/// A candidate with an out-of-range offset must still contribute a
/// dependency. In both formats the low three bits are zero only for
/// candidates, so scanning dependencies skips the other pool entries.
const WIDE_CAND: u64 = 8;

/// Exact signed payload or a full-value pool fallback.
#[inline]
fn signed_payload<const BITS: u32>(value: u64) -> Option<u64> {
    let limit = 1i64 << (BITS - 1);
    (-limit..limit).contains(&(value as i64)).then_some(value & ((1u64 << BITS) - 1))
}

#[inline]
fn pair<const TAG: u64>(id: u32, offset: u64) -> Option<u64> {
    let high = signed_payload::<28>(offset)?;
    Some(TAG | (u64::from(id) << 4) | (high << 36))
}

#[inline]
fn triple<const TAG: u64>(id: u32, middle: u64, addend: u64) -> Option<u64> {
    if middle >= 1 << 20 {
        return None;
    }
    let high = signed_payload::<8>(addend)?;
    Some(TAG | (u64::from(id) << 4) | (middle << 36) | (high << 56))
}

impl CompactTarget {
    #[inline(always)]
    pub fn from_view(target: Target, context: &TargetContext) -> Self {
        let head = match target {
            Target::Cand(id, offset) => pair::<0>(id.index() as u32, offset),
            Target::Absolute(value, addend) => {
                let Ok(id) = u32::try_from(value) else { return context.store(target) };
                pair::<1>(id, addend)
            }
            Target::Global(id, addend) => pair::<2>(id, addend),
            Target::Section(section, offset) => {
                let Some(id) = context.ordinal(section) else { return context.store(target) };
                pair::<3>(id, offset)
            }
            // The namespace is a section-name index and a shard. Keep
            // the wider field for the output position within that shard.
            Target::Merge(namespace, offset, extra) => {
                let Ok(id) = u32::try_from(offset) else { return context.store(target) };
                triple::<4>(id, namespace, extra)
            }
            Target::UnmappedMerge(section, offset, extra) => {
                let Some(id) = context.ordinal(section) else { return context.store(target) };
                triple::<5>(id, offset, extra)
            }
            Target::Indirect(id, addend) => triple::<6>(id.sym.get(), u64::from(id.file.get()), addend),
            Target::Lsda(offset) => {
                let Some(value) = signed_payload::<60>(offset) else { return context.store(target) };
                Some(7 | (value << 4))
            }
        };
        match head {
            Some(head) => Self { head },
            None => context.store(target),
        }
    }

    #[inline]
    fn id(self) -> u32 {
        (self.head >> 4) as u32
    }

    #[inline]
    fn offset(self) -> u64 {
        ((self.head as i64) >> 36) as u64
    }

    #[inline]
    fn middle(self) -> u64 {
        (self.head >> 36) & 0x000f_ffff
    }

    #[inline]
    fn extra(self) -> u64 {
        ((self.head as i64) >> 56) as u64
    }

    // On the hot dependency walk, candidate() has already eliminated
    // every tag except 0 and WIDE_CAND. Let it discard the other arms.
    #[inline(always)]
    fn identity(self, context: &TargetContext) -> Target {
        match self.head & 15 {
            0 => Target::Cand(CandidateId::from_usize_unchecked(self.id() as usize), self.offset()),
            1 => Target::Absolute(u64::from(self.id()), self.offset()),
            2 => Target::Global(self.id(), self.offset()),
            3 => Target::Section(context.section(self.id()), self.offset()),
            4 => Target::Merge(self.middle(), u64::from(self.id()), self.extra()),
            5 => Target::UnmappedMerge(context.section(self.id()), self.middle(), self.extra()),
            6 => Target::Indirect(
                InputSymbolId::from_usize_unchecked(self.middle() as usize, self.id() as usize),
                self.extra(),
            ),
            7 => Target::Lsda(((self.head as i64) >> 4) as u64),
            WIDE_CAND | WIDE => context.wide_identity(self.head >> 4),
            _ => unreachable!("private target tag"),
        }
    }

    #[inline]
    pub fn candidate(self, context: &TargetContext) -> Option<(CandidateId, u64)> {
        if self.head & 7 != 0 {
            return None;
        }
        let Target::Cand(id, offset) = self.identity(context) else { unreachable!("candidate tag") };
        Some((id, offset))
    }

    #[inline]
    fn is_wide(self) -> bool {
        self.head & 8 != 0
    }

    /// The same word in the same context always means the same target.
    /// Two different pool indices can still name equivalent targets.
    #[inline]
    pub fn same_record(self, other: Self) -> bool {
        self.head == other.head
    }

    #[inline]
    pub fn same_static(self, other: Self, context: &TargetContext) -> bool {
        if self.is_wide() || other.is_wide() {
            self.identity(context) == other.identity(context)
        } else {
            self.same_record(other)
        }
    }

    #[inline]
    pub fn seed(self, context: &TargetContext) -> u64 {
        static_seed(self.identity(context))
    }
}

/// Encode each pushed full view immediately; never build an intermediate rich
/// target vector. The context outlives all hash, equality and persistence work.
pub struct TargetBuilder<'a> {
    values: Vec<CompactTarget>,
    seed: u64,
    context: &'a TargetContext,
}

impl<'a> TargetBuilder<'a> {
    #[inline]
    pub fn with_capacity(capacity: usize, context: &'a TargetContext) -> Self {
        Self { values: Vec::with_capacity(capacity), context, seed: 0 }
    }
    #[inline]
    pub fn reserve(&mut self, additional: usize) {
        self.values.reserve(additional);
    }
    #[inline(always)]
    pub fn push(&mut self, target: Target) {
        self.seed = h(self.seed, static_seed(target));
        self.values.push(CompactTarget::from_view(target, self.context));
    }
    /// Two successive uses of the same target. Pack it once, retaining
    /// both entries and the same ordered hash as two calls to `push`.
    #[inline(always)]
    pub fn push_twice(&mut self, target: Target) {
        let v = static_seed(target);
        self.seed = h(h(self.seed, v), v);
        let compact = CompactTarget::from_view(target, self.context);
        self.values.extend_from_slice(&[compact; 2]);
    }
    /// Ordered hash of the static parts of the targets so far. References
    /// to candidates contribute their offsets, leaving class IDs to refinement.
    #[inline]
    pub fn seed(&self) -> u64 {
        self.seed
    }
    #[inline]
    pub fn into_vec(self) -> Vec<CompactTarget> {
        self.values
    }
}

impl std::ops::Deref for TargetBuilder<'_> {
    type Target = [CompactTarget];
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.values
    }
}

#[inline]
fn static_seed(target: Target) -> u64 {
    match target {
        Target::Cand(_, offset) => h(1, offset),
        Target::Lsda(offset) => h(7, offset),
        Target::Absolute(value, addend) => h(h(2, value), addend),
        Target::Global(id, addend) => h(h(3, id as u64), addend),
        Target::Section(section, offset) => {
            h(h(h(4, section.file().get() as u64), section.section().get() as u64), offset)
        }
        Target::Merge(namespace, offset, extra) => h(h(h(5, namespace), offset), extra),
        Target::UnmappedMerge(section, offset, extra) => {
            h(h(h(h(8, section.file().get() as u64), section.section().get() as u64), offset), extra)
        }
        Target::Indirect(symbol, addend) => h(h(h(6, symbol.file.get() as u64), symbol.sym.get() as u64), addend),
    }
}

#[cfg(test)]
mod tests;
