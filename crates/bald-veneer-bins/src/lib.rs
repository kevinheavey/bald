//! Branch sites bucketed by output section and address, so that each thunk
//! group scans only the calls of its own batch rather than every call.
use bald_id::NonMaxU32;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use rayon::prelude::*;

const SHIFT: u32 = 20;
pub const ARM_CONDITIONAL_RANGE: i64 = (1 << 20) - 32;
pub const PPC64_CONDITIONAL_RANGE: i64 = 1 << 15;

/// One branch relocation of a thunk-capable output section.
#[derive(Clone, Copy)]
pub struct Call {
    pub out_sec: OutputSectionId,
    /// Position among all branches in command-line order; planning sets it
    /// for the calls it keeps.
    pub index: u32,
    pub site: u64,
    pub target: u64,
    pub origin: Origin,
}

/// Where an aarch64 branch comes from, so that routing can find it again in
/// another layout without walking every relocation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Origin {
    Known {
        shndx: u32,
        /// The relocation's offset in its input section.
        at: u32,
        sym: NonMaxU32,
        addend: i32,
    },
    /// A branch routing must find by walking the relocations.
    Unknown(Unknown),
}

/// What is known of a branch whose relocation routing must find again.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Unknown {
    Branch,
    /// An AArch64 PLT32 word has a signed 32-bit byte displacement.
    Aarch64Plt32,
    /// An ARM-state branch (BL, BLX or B), which reaches twice as far as a
    /// Thumb one.
    Wide,
    /// A PowerPC64 TOC interworking call needs a thunk at every distance.
    Forced,
    /// A Thumb conditional branch.
    ArmShort,
    /// A PowerPC64 conditional branch has a signed 16-bit displacement.
    Ppc64Short,
}

// The unknown kinds fill the never-`u32::MAX` symbol's niche.
const _: [(); 16] = [(); std::mem::size_of::<Origin>()];

impl Origin {
    pub const UNKNOWN: Self = Self::Unknown(Unknown::Branch);
    pub const UNKNOWN_AARCH64_PLT32: Self = Self::Unknown(Unknown::Aarch64Plt32);
    pub const UNKNOWN_WIDE: Self = Self::Unknown(Unknown::Wide);
    pub const UNKNOWN_FORCED: Self = Self::Unknown(Unknown::Forced);
    pub const UNKNOWN_SHORT: Self = Self::Unknown(Unknown::ArmShort);
    pub const UNKNOWN_PPC64_SHORT: Self = Self::Unknown(Unknown::Ppc64Short);

    #[inline]
    fn conditional_range(self) -> Option<i64> {
        match self {
            Self::Unknown(Unknown::ArmShort) => Some(ARM_CONDITIONAL_RANGE),
            Self::Unknown(Unknown::Ppc64Short) => Some(PPC64_CONDITIONAL_RANGE),
            Self::Known { .. }
            | Self::Unknown(Unknown::Branch | Unknown::Aarch64Plt32 | Unknown::Wide | Unknown::Forced) => None,
        }
    }

    #[inline]
    #[must_use]
    fn known(self) -> bool {
        matches!(self, Self::Known { .. })
    }
}

/// The target's original reach survives every reduction for shorter branches.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct WideBranchReach(i64);

/// A call needs both limits, even if the planner spaces islands more closely.
///
/// ```compile_fail,E0308
/// use bald_veneer_bins::{BranchReach, Call};
/// fn reaches(call: &Call, reach: BranchReach) -> bool {
///     call.in_reach(reach.ordinary())
/// }
/// ```
#[derive(Clone, Copy)]
pub struct BranchReach {
    ordinary: i64,
    wide: WideBranchReach,
}

impl WideBranchReach {
    #[inline]
    pub fn with_ordinary(self, ordinary: i64) -> BranchReach {
        BranchReach { ordinary, wide: self }
    }
}

impl BranchReach {
    #[inline]
    pub fn for_target(limit: i64, legacy_thumb: bool) -> Self {
        let ordinary = if legacy_thumb { limit.min((1 << 22) - 32) } else { limit };
        WideBranchReach(limit).with_ordinary(ordinary)
    }
    #[inline]
    pub fn ordinary(self) -> i64 {
        self.ordinary
    }
    #[inline]
    pub fn wide(self) -> WideBranchReach {
        self.wide
    }
    #[must_use]
    #[inline]
    pub fn with_margin(self) -> Self {
        let reduce = |n: i64| n - (n >> 3);
        Self { ordinary: reduce(self.ordinary), wide: WideBranchReach(reduce(self.wide.0)) }
    }
}

impl Call {
    /// Whether this branch reaches its target when the link plans thunks
    /// for `reach`, as GNU ld and lld check each branch by its own
    /// encoding: an ARM-state one reaches twice as far as a Thumb one. For
    /// the Thumb range less mold's 32 bytes, `(1 << 24) - 32`, a `bl`
    /// reaches `(1 << 25) - 8` bytes back from itself and `(1 << 25) + 4`
    /// ahead.
    #[inline]
    #[must_use]
    pub fn in_reach(&self, reach: BranchReach) -> bool {
        let BranchReach { ordinary: range, wide: WideBranchReach(wide_range) } = reach;
        let o = self.origin;
        if o == Origin::UNKNOWN_FORCED {
            return false;
        }
        if o == Origin::UNKNOWN_AARCH64_PLT32 {
            return i32::try_from(i128::from(self.target) - i128::from(self.site)).is_ok();
        }
        let wide = o == Origin::UNKNOWN_WIDE;
        let range = if wide { wide_range } else { o.conditional_range().map_or(range, |short| range.min(short)) };
        let (back, ahead) = if wide { (2 * range + 56, 2 * range + 68) } else { (range, range - 1) };
        let distance = i128::from(self.target) - i128::from(self.site);
        (-i128::from(back)..=i128::from(ahead)).contains(&distance)
    }

    /// Whether this is a conditional Thumb branch (`b<cond>.w`) for whose
    /// own ±1 MiB range the link must plan its thunk groups: one beyond an
    /// eighth short of that range, which islands might push out of it, or
    /// any when `every`. One well inside it never takes a thunk, and lets a
    /// far `bl` use groups `bl`'s 16 MiB apart, as lld does.
    #[inline]
    #[must_use]
    pub fn short_at_risk(&self, every: bool) -> bool {
        self.origin
            .conditional_range()
            .is_some_and(|range| every || !self.in_reach(BranchReach::for_target(range, false).with_margin()))
    }
}

/// Consecutive file ranges of about `size` calls each, given each file's
/// first call index and the total (`bases`): flattening millions
/// of calls costs more than walking them in place.
#[must_use]
pub fn call_chunks(bases: &[usize], size: usize) -> Vec<std::ops::Range<usize>> {
    let files = bases.len().saturating_sub(1);
    let mut chunks = Vec::new();
    let mut start = 0;
    for file in 0..files {
        if bases[file + 1] - bases[start] >= size || file + 1 == files {
            chunks.push(start..file + 1);
            start = file + 1;
        }
    }
    chunks
}

/// One branch in bin order, carried inline so that batch scans need not
/// index a flattened call list.
#[derive(Clone, Copy)]
pub struct Binned {
    pub site: u64,
    pub target: u64,
    pub index: u32,
    /// Whether it reaches its target without a thunk, islands aside.
    pub direct: bool,
    /// Whether it is a conditional branch, which reaches less far.
    pub short: bool,
}

pub struct Bins {
    /// Each planned output section's first bin and bin count.
    runs: Vec<(usize, usize)>,
    /// Rank of each output section in `runs`.
    ranks: Vec<u32>,
    /// `order[bounds[b]..bounds[b + 1]]` are bin `b`'s calls in call order.
    bounds: Vec<usize>,
    order: Vec<Binned>,
}

impl Bins {
    #[must_use]
    /// `by_file` indexes each file's calls within it; `branch_bases[file]`
    /// is the file's first index among all branches.
    pub fn new(
        par: &bald_par::Par,
        by_file: &[Vec<Call>],
        branch_bases: &[usize],
        outputs: &[OutputSectionId],
        outsecs: &[OutputSection],
        reach: BranchReach,
    ) -> Self {
        let mut ranks = vec![u32::MAX; outsecs.len()];
        let mut runs = Vec::with_capacity(outputs.len());
        let mut bins = 0usize;
        for (rank, output) in outputs.iter().enumerate() {
            ranks[output.index()] = rank as u32;
            let count = (outsecs[*output].size >> SHIFT) as usize + 1;
            runs.push((bins, count));
            bins += count;
        }
        let bin = |call: &Call| {
            let (first, count) = runs[ranks[call.out_sec.index()] as usize];
            let offset = call.site.wrapping_sub(outsecs[call.out_sec].addr);
            first + ((offset >> SHIFT) as usize).min(count - 1)
        };
        let mut bases = Vec::with_capacity(by_file.len() + 1);
        let mut total = 0;
        for calls in by_file {
            bases.push(total);
            total += calls.len();
        }
        bases.push(total);
        let size = total.div_ceil(rayon::current_num_threads()).max(1 << 16);
        let chunks = call_chunks(&bases, size);
        let histograms: Vec<Vec<usize>> = par
            .iter(&chunks)
            .map(|files| {
                let mut histogram = vec![0usize; bins];
                for call in by_file[files.clone()].iter().flatten() {
                    histogram[bin(call)] += 1;
                }
                histogram
            })
            .collect();
        let mut bounds = Vec::with_capacity(bins + 1);
        let mut cursors = vec![vec![0usize; bins]; histograms.len()];
        let mut at = 0usize;
        for b in 0..bins {
            bounds.push(at);
            for (cursor, histogram) in cursors.iter_mut().zip(&histograms) {
                cursor[b] = at;
                at += histogram[b];
            }
        }
        bounds.push(at);
        let kept = at;
        let mut order: Vec<Binned> = Vec::with_capacity(kept);
        let out = bald_parallel_write::SharedInit::new(&mut order.spare_capacity_mut()[..kept]);
        par.iter(&chunks).zip(cursors).for_each(|(files, mut cursor)| {
            let calls = (by_file[files.clone()].iter().zip(&branch_bases[files.clone()]))
                .flat_map(|(calls, &base)| calls.iter().map(move |call| (call, base as u32)));
            for (call, base) in calls {
                let slot = &mut cursor[bin(call)];
                let binned = Binned {
                    site: call.site,
                    target: call.target,
                    index: call.index + base,
                    direct: call.in_reach(reach),
                    short: call.origin.conditional_range().is_some(),
                };
                // SAFETY: each chunk owns its cursor ranges, which
                // partition `order`.
                unsafe { out.write(*slot, binned) };
                *slot += 1;
            }
        });
        // SAFETY: the cursor ranges cover every slot, each written once.
        unsafe { order.set_len(kept) };
        Self { runs, ranks, bounds, order }
    }
}

impl Bins {
    fn bin(&self, output: OutputSectionId, offset: u64) -> usize {
        let (first, count) = self.runs[self.ranks[output.index()] as usize];
        first + ((offset >> SHIFT) as usize).min(count - 1)
    }

    /// Calls whose bins overlap offsets `lower..upper` of `output`.
    pub fn between(&self, output: OutputSectionId, lower: u64, upper: u64) -> &[Binned] {
        let start = self.bounds[self.bin(output, lower)];
        let end = self.bounds[self.bin(output, upper.saturating_sub(1).max(lower)) + 1];
        &self.order[start..end]
    }

    /// Bins of `output` from the one holding `lower` onwards, in address order.
    pub fn from(&self, output: OutputSectionId, lower: u64) -> impl Iterator<Item = &[Binned]> + '_ {
        let (first, count) = self.runs[self.ranks[output.index()] as usize];
        (self.bin(output, lower)..first + count).map(|b| &self.order[self.bounds[b]..self.bounds[b + 1]])
    }
}

/// One file's branches as planning walks them.
pub struct FileWalk {
    pub count: usize,
    /// Calls that might leave the range, indexed within the file.
    pub far: Vec<Call>,
    pub out_of_range: bool,
    pub short: bool,
    /// Every far call's origin is known.
    pub exact: bool,
    /// The output sections holding far calls, perhaps repeated.
    pub outputs: Vec<OutputSectionId>,
}

impl FileWalk {
    #[inline(always)]
    pub fn observe(&mut self, mut call: Call, reach: BranchReach, near_limit: u64, skip_near: bool) {
        let range = reach.ordinary();
        let short = if let Some(reach) = call.origin.conditional_range() {
            let reach = reach.min(range);
            let safe = reach - (reach >> 3);
            if skip_near && call.target.abs_diff(call.site) < safe as u64 {
                self.count += 1;
                return;
            }
            true
        } else {
            false
        };
        self.short |= short;
        let in_reach = call.in_reach(reach);
        self.out_of_range |= !in_reach;
        if short || !in_reach || call.target.abs_diff(call.site) >= near_limit {
            call.index = self.count as u32;
            self.exact &= call.origin.known();
            // A few repeats cost less than searching a long list.
            let known = self.far.last().is_some_and(|last| last.out_sec == call.out_sec)
                || self.outputs.len() <= 8 && self.outputs.contains(&call.out_sec);
            if !known {
                self.outputs.push(call.out_sec);
            }
            self.far.push(call);
        }
        self.count += 1;
    }
}

#[cfg(test)]
fn section(addr: u64, size: u64) -> OutputSection {
    OutputSection {
        name: Box::default(),
        flags: 0,
        sh_type: 0,
        script_command: None,
        align: 1,
        size,
        entsize: 0,
        addr,
        lma: Default::default(),
        offset: Default::default(),
        rank: 0,
        mbind_node: 0,
        inputs: Default::default(),
        script_name_primary: false,
        backend_metadata: Default::default(),
        script_input_policy: Default::default(),
    }
}

#[cfg(test)]
mod tests {
    use super::{ARM_CONDITIONAL_RANGE, Call, Origin};
    use bald_layout_merge_types::OutputSectionId;

    #[test]
    fn binning_filtered_calls_across_workers_matches_a_serial_walk() {
        use super::{Bins, BranchReach, FileWalk, section};
        const FILE: usize = (1 << 16) + 1;
        let sections = [section(0x40_0000, (2 << 20) - 1), section(0x80_0000, (2 << 20) - 1)];
        let id = |i| OutputSectionId::from_u32(i as u32);
        let mut expected = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        // One skipped branch per file. Two full production chunks must
        // append to the same bins, in file order, retaining original indices.
        let files = [0, FILE].map(|base| {
            let mut walk = FileWalk {
                count: 0,
                far: Vec::with_capacity(FILE - 1),
                out_of_range: false,
                short: false,
                exact: true,
                outputs: Vec::new(),
            };
            for i in 0..FILE {
                let output = i % 2;
                let bin = (i / 2) % 2;
                let index = base + i;
                let site = sections[output].addr + ((bin as u64) << 20) + (index as u64 * 4);
                let target = if i == 0 { site } else { site + 1024 };
                let call = Call { out_sec: id(output), site, target, index: u32::MAX, origin: Origin::UNKNOWN };
                walk.observe(call, BranchReach::for_target(1 << 26, false), 1024, true);
                if i != 0 {
                    expected[output * 2 + bin].push((index as u32, site, target));
                }
            }
            walk.far
        });
        for workers in [1, 4] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            bald_test_support_par::install(&pool, |par| {
                let bins = Bins::new(
                    par,
                    &files,
                    &[0, FILE],
                    &[id(1), id(0)],
                    &sections,
                    BranchReach::for_target(1 << 26, false),
                );
                for (k, rows) in expected.iter().enumerate() {
                    let start = ((k % 2) as u64) << 20;
                    let got = bins.between(id(k / 2), start, start + (1 << 20));
                    assert!(got.iter().map(|row| (row.index, row.site, row.target)).eq(rows.iter().copied()));
                }
            });
        }
    }

    fn call(origin: Origin, distance: u64) -> Call {
        Call { out_sec: OutputSectionId::from_u32(0), index: 0, site: 0x1_0000, target: 0x1_0000 + distance, origin }
    }

    #[test]
    fn short_branch_at_risk_only_near_or_past_its_range() {
        let range = ARM_CONDITIONAL_RANGE as u64;
        let near = call(Origin::UNKNOWN_SHORT, 0x100);
        assert!(!near.short_at_risk(false));
        assert!(near.short_at_risk(true));
        assert!(call(Origin::UNKNOWN_SHORT, range - 0x100).short_at_risk(false));
        assert!(call(Origin::UNKNOWN_SHORT, 3 << 20).short_at_risk(false));
        assert!(!call(Origin::UNKNOWN_SHORT, 3 << 20).in_reach(super::BranchReach::for_target(1 << 24, false)));
        assert!(!call(Origin::UNKNOWN, 3 << 20).short_at_risk(true));
        assert!(call(Origin::UNKNOWN, 3 << 20).in_reach(super::BranchReach::for_target(1 << 24, false)));
    }
    #[test]
    fn arm_state_reach_does_not_inherit_legacy_thumb_or_conditional_spacing() {
        let reach = super::BranchReach::for_target((1 << 24) - 32, true);
        let site = 1_u64 << 28;
        assert_eq!(reach.ordinary(), (1 << 22) - 32);
        for spacing in [reach.ordinary(), super::ARM_CONDITIONAL_RANGE] {
            let reach = reach.wide().with_ordinary(spacing);
            for (delta, want) in
                [(-(1_i64 << 25) + 4, false), (-(1 << 25) + 8, true), ((1 << 25) + 4, true), ((1 << 25) + 8, false)]
            {
                let call = Call { site, target: site.wrapping_add_signed(delta), ..call(Origin::UNKNOWN_WIDE, 0) };
                assert_eq!(call.in_reach(reach), want, "{spacing} {delta}");
            }
            assert!(!call(Origin::UNKNOWN, 5 << 20).in_reach(reach));
            assert!(call(Origin::UNKNOWN_WIDE, 20 << 20).in_reach(reach));
            assert!(!call(Origin::UNKNOWN_FORCED, 0).in_reach(reach));
        }
        assert!(!call(Origin::UNKNOWN_WIDE, 20 << 20).in_reach(super::BranchReach::for_target(4096, true)));
        assert_eq!(std::mem::size_of::<super::BranchReach>(), std::mem::size_of::<(i64, i64)>());
    }
}
