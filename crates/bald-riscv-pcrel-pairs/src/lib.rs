//! Pair RISC-V `R_RISCV_PCREL_LO12_*` low parts with the labels of their
//! high instructions, so gp relaxation can rebase every low part that reads
//! a relaxed `auipc`.
use bald_elf_abi::{Rela, Sym};
use bald_elf_types::{R_RISCV_GOT_HI20, R_RISCV_PCREL_LO12_I, R_RISCV_PCREL_LO12_S, R_RISCV_RELAX};
use bald_layout_placement::RebaseKind;
use bald_ragged_table::dense::DenseRange;
use bald_reloc_records::Relocations;
use bald_riscv_encoding::is_pcrel_hi20;
use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;
/// `gp` as the base a relaxed PC-relative low part reads from.
const GP_REG: RebaseKind = RebaseKind::RiscvGp;
fn marked(relas: &Relocations<'_>, i: usize, offset: u64) -> bool {
    relas.get(i + 1).is_some_and(|next| next.rtype() == R_RISCV_RELAX && next.r_offset == offset)
}
fn pcrel_low_label(rela: &Rela, (symbols, extended): (&[Sym], &[u32]), shndx: usize) -> Option<u64> {
    if !matches!(rela.rtype(), R_RISCV_PCREL_LO12_I | R_RISCV_PCREL_LO12_S) {
        return None;
    }
    symbols
        .get(rela.sym() as usize)
        .filter(|label| {
            let index = if label.st_shndx == bald_elf_types::SHN_XINDEX {
                extended.get(rela.sym() as usize).copied().map(|index| index as usize)
            } else {
                Some(label.st_shndx as usize)
            };
            index == Some(shndx)
        })
        .map(|label| label.st_value)
}
/// Where the high part of a pair is `R_RISCV_GOT_HI20`, in ascending order.
/// The first high part at an offset decides.
pub fn got_highs(relas: &Relocations<'_>) -> Vec<u64> {
    let highs = relas.iter().filter(|rela| is_pcrel_hi20(rela.rtype()));
    let mut highs: Vec<(u64, bool)> = highs.map(|high| (high.r_offset, high.rtype() == R_RISCV_GOT_HI20)).collect();
    highs.sort_by_key(|&(offset, _)| offset);
    highs.dedup_by_key(|&mut (offset, _)| offset);
    highs.into_iter().filter_map(|(offset, got)| got.then_some(offset)).collect()
}
/// Section-local lookup for PC-relative gp relaxation. A low part names a
/// label at its high instruction, rather than the high part's target symbol.
#[derive(Default)]
pub struct PcRelPairs {
    lows: LabelIndex<u32>,
    extras: FxHashMap<u64, Vec<u32>>,
    /// The nonzero addends of a label's low parts, which GNU ld adds to the
    /// high part's value. Compilers emit none.
    addends: FxHashMap<u64, Vec<i64>>,
}
enum LabelIndex<T> {
    // Odd instruction labels must not alias a halfword-normalized key.
    Dense(DenseRange<T>),
    Sparse(FxHashMap<u64, T>),
}
impl<T> Default for LabelIndex<T> {
    fn default() -> Self {
        Self::Sparse(FxHashMap::default())
    }
}
#[inline(always)]
fn halfword(offset: u64) -> Option<u64> {
    offset.is_multiple_of(2).then_some(offset / 2)
}
#[inline(always)]
fn insert_halfword<T>(entries: &mut DenseRange<T>, offset: u64, low: T) -> bool {
    let key = offset / 2;
    if entries.get(key).is_some() {
        return false;
    }
    entries.insert(key, low);
    true
}
impl<T: Copy> LabelIndex<T> {
    fn with_bounds(first: u64, last: u64, aligned: bool, count: usize) -> Self {
        // Bound direct storage by membership, even for arbitrary input offsets.
        aligned
            .then(|| DenseRange::with_bounds(first / 2, last / 2, count.saturating_mul(8)))
            .flatten()
            .map_or_else(|| Self::Sparse(FxHashMap::with_capacity_and_hasher(count, Default::default())), Self::Dense)
    }
    fn insert_first(&mut self, offset: u64, low: T) -> bool {
        match self {
            Self::Dense(entries) => insert_halfword(entries, offset, low),
            Self::Sparse(entries) => match entries.entry(offset) {
                Entry::Vacant(entry) => {
                    entry.insert(low);
                    true
                }
                Entry::Occupied(_) => false,
            },
        }
    }
    #[inline]
    fn get(&self, offset: u64) -> Option<T> {
        match self {
            Self::Dense(entries) => halfword(offset).and_then(|key| entries.get(key)).copied(),
            Self::Sparse(entries) => entries.get(&offset).copied(),
        }
    }
    fn remove(&mut self, offset: u64) {
        match self {
            Self::Dense(entries) => {
                if let Some(key) = halfword(offset) {
                    entries.remove(key);
                }
            }
            Self::Sparse(entries) => {
                entries.remove(&offset);
            }
        }
    }
}
impl PcRelPairs {
    fn new(relas: &Relocations<'_>, symbols: (&[Sym], &[u32]), shndx: usize) -> Self {
        let mut lows = 0usize;
        let mut first = u64::MAX;
        let mut last = 0u64;
        let mut aligned = true;
        for rela in relas {
            if let Some(label) = pcrel_low_label(&rela, symbols, shndx) {
                lows += 1;
                first = first.min(label);
                last = last.max(label);
                aligned &= label.is_multiple_of(2);
            }
        }
        // Reuse Wasm's bounded direct slots for dense labels. Mixed-width
        // instruction sequences can span more than four halfwords per low.
        // Sparse/odd labels retain hashing; arbitrary offsets cannot grow
        // the membership-based slot budget.
        let mut index = Self { lows: LabelIndex::with_bounds(first, last, aligned, lows), ..Self::default() };
        for rela in relas {
            if let Some(label) = pcrel_low_label(&rela, symbols, shndx) {
                if !index.lows.insert_first(label, rela.r_offset as u32) {
                    index.extras.entry(label).or_default().push(rela.r_offset as u32);
                }
                if rela.r_addend != 0 {
                    index.addends.entry(label).or_default().push(rela.r_addend);
                }
            }
        }
        // Preserve the planner's conservative policy for adjacent high parts.
        // Remove their labels directly without a second index or a scan of holes.
        // Apply pairs by input offset even when other deletions collapse labels.
        // A single unmarked low keeps the entire group, even if other
        // lows at the same label carry R_RISCV_RELAX.
        for (i, rela) in relas.iter().enumerate() {
            let label = if is_pcrel_hi20(rela.rtype()) {
                rela.r_offset.wrapping_sub(4)
            } else if matches!(rela.rtype(), R_RISCV_PCREL_LO12_I | R_RISCV_PCREL_LO12_S)
                && !marked(relas, i, rela.r_offset)
                && let Some(label) = pcrel_low_label(&rela, symbols, shndx)
            {
                label
            } else {
                continue;
            };
            index.lows.remove(label);
            index.extras.remove(&label);
        }
        index
    }
    /// The low parts of the label at `offset`. Only the first of them when
    /// asked again: a second high part there deletes its instruction twice,
    /// which is an error, and listing all for each would be quadratic.
    fn take_lows(&mut self, offset: u64) -> impl Iterator<Item = u32> {
        self.lows.get(offset).into_iter().chain(self.extras.remove(&offset).into_iter().flatten())
    }
}
/// Rebase every low part of the high part at `offset`, unless one lacks
/// a relaxation marker or its addend puts it beyond gp's reach.
// One or two pairs do not repay heap allocations for a hash index.
pub fn collect_pcrel_rebases(
    relas: &Relocations<'_>,
    symbols: (&[Sym], &[u32]),
    shndx: usize,
    offset: u64,
    cache: &mut Option<PcRelPairs>,
    rebase: &mut Vec<(u32, RebaseKind)>,
    mut reaches: impl FnMut(i64) -> bool,
) -> bool {
    let start = rebase.len();
    if relas.len() <= 8 {
        if !relas.iter().any(|rela| rela.r_offset == offset + 4 && is_pcrel_hi20(rela.rtype())) {
            for (i, rela) in relas.iter().enumerate() {
                if pcrel_low_label(&rela, symbols, shndx) != Some(offset) {
                    continue;
                }
                if !marked(relas, i, rela.r_offset) || (rela.r_addend != 0 && !reaches(rela.r_addend)) {
                    rebase.truncate(start);
                    return false;
                }
                rebase.push((rela.r_offset as u32, GP_REG));
            }
        }
    } else {
        let pairs = cache.get_or_insert_with(|| PcRelPairs::new(relas, symbols, shndx));
        if !pairs.addends.is_empty()
            && pairs.addends.get(&offset).is_some_and(|addends| !addends.iter().all(|&addend| reaches(addend)))
        {
            return false;
        }
        rebase.extend(pairs.take_lows(offset).map(|low| (low, GP_REG)));
    }
    rebase.len() > start
}
#[cfg(test)]
mod tests {
    use super::*;
    use bald_elf_types::{
        R_RISCV_GOT_HI20, R_RISCV_LO12_I, R_RISCV_PCREL_HI20, R_RISCV_RELAX, R_RISCV_TLS_GD_HI20, R_RISCV_TLS_GOT_HI20,
    };

    fn symbol(st_shndx: u16, st_value: u64) -> Sym {
        Sym { st_name: 0, st_info: 0, st_other: 0, st_shndx, st_value, st_size: 0 }
    }

    fn rela(r_offset: u64, kind: u32, symbol: u32) -> Rela {
        Rela { r_offset, r_info: (u64::from(symbol) << 32) | u64::from(kind), r_addend: 0 }
    }

    fn marked_lows(relas: &[Rela]) -> Vec<Rela> {
        let mut rows = Vec::new();
        for &r in relas {
            rows.push(r);
            if matches!(r.rtype(), R_RISCV_PCREL_LO12_I | R_RISCV_PCREL_LO12_S) {
                rows.push(rela(r.r_offset, R_RISCV_RELAX, 0));
            }
        }
        rows
    }

    #[test]
    fn pcrel_index_preserves_aliases_multiple_lows_and_section_boundaries() {
        let symbols = [symbol(3, 8), symbol(3, 8), symbol(4, 8), symbol(3, 40)];
        let mut relas = vec![
            rela(8, R_RISCV_PCREL_HI20, 0),
            rela(64, R_RISCV_GOT_HI20, 0),
            rela(16, R_RISCV_TLS_GOT_HI20, 0),
            rela(20, R_RISCV_TLS_GD_HI20, 0),
            rela(24, R_RISCV_PCREL_LO12_I, 0),
            rela(28, R_RISCV_PCREL_LO12_S, 1),
            rela(32, R_RISCV_PCREL_LO12_I, 2),  // label in another section
            rela(36, R_RISCV_PCREL_LO12_I, 99), // invalid symbol is not indexed
            rela(44, R_RISCV_PCREL_LO12_I, 3),
            rela(48, R_RISCV_LO12_I, 0), // absolute low part is unrelated
        ];
        for _ in 0..relas.len() {
            relas.rotate_left(1);
            let mut pairs = PcRelPairs::new(&Relocations::Full(&marked_lows(&relas)), (&symbols, &[]), 3);
            let mut lows: Vec<_> = pairs.take_lows(8).collect();
            lows.sort_unstable();
            assert_eq!(lows, [24, 28]);
            assert_eq!(pairs.take_lows(40).collect::<Vec<_>>(), [44]);
            assert!(pairs.take_lows(0).next().is_none());
            assert!(pairs.take_lows(9).next().is_none());
            assert!(pairs.take_lows(41).next().is_none());
        }
    }
    #[test]
    fn dense_and_sparse_pairs_match_unindexed_lookup_at_boundaries() {
        for labels in [
            [8, 16, 24, 40],
            [2, 12, 22, 32],
            [4, 16, 28, 40],
            [8, 24, 40, 56],
            [9, 17, 25, 41],
            [8, 16, 24, 1 << 40],
            [u64::MAX - 25, u64::MAX - 17, u64::MAX - 9, u64::MAX - 1],
            [u64::MAX - 13, u64::MAX - 1, u64::MAX - 9, u64::MAX - 5],
        ] {
            let symbols = labels.map(|value| symbol(3, value));
            let mut relas = Vec::new();
            for (symbol, &label) in labels.iter().enumerate() {
                relas.push(rela(label, R_RISCV_PCREL_HI20, 0));
                relas.push(rela(label.wrapping_add(4), R_RISCV_PCREL_LO12_I, symbol as u32));
            }
            relas.push(rela(128, R_RISCV_PCREL_LO12_S, 0));
            relas.push(rela(labels[1].wrapping_add(4), R_RISCV_GOT_HI20, 0));
            for _ in 0..relas.len() {
                relas.rotate_left(1);
                let mut pairs = PcRelPairs::new(&Relocations::Full(&marked_lows(&relas)), (&symbols, &[]), 3);
                if labels == [8, 24, 40, 56] {
                    assert!(matches!(&pairs.lows, LabelIndex::Dense(_)));
                }
                for query in labels.into_iter().flat_map(|label| [label, label ^ 1]) {
                    let collision =
                        relas.iter().any(|r| r.r_offset == query.wrapping_add(4) && is_pcrel_hi20(r.rtype()));
                    let mut expected: Vec<_> = relas
                        .iter()
                        .filter(|r| !collision && pcrel_low_label(r, (&symbols, &[]), 3) == Some(query))
                        .map(|r| r.r_offset as u32)
                        .collect();
                    let mut actual: Vec<_> = pairs.take_lows(query).collect();
                    expected.sort_unstable();
                    actual.sort_unstable();
                    assert_eq!(actual, expected, "labels={labels:?}, query={query}");
                }
            }
        }
    }

    #[test]
    fn got_highs_are_those_whose_first_high_part_is_one() {
        let kinds = [R_RISCV_GOT_HI20, R_RISCV_PCREL_HI20, R_RISCV_RELAX, R_RISCV_TLS_GOT_HI20];
        let mut state = 1u32;
        let mut next = |bound: u32| {
            state = state.wrapping_mul(1_103_515_245).wrapping_add(12345);
            (state >> 16) % bound
        };
        for _ in 0..500 {
            let relas: Vec<_> =
                (0..next(12)).map(|_| rela(u64::from(next(6)) * 2, kinds[next(4) as usize], 0)).collect();
            let expected: Vec<u64> = (0..12)
                .filter(|&offset| {
                    let first = relas.iter().find(|high| high.r_offset == offset && is_pcrel_hi20(high.rtype()));
                    first.is_some_and(|high| high.rtype() == R_RISCV_GOT_HI20)
                })
                .collect();
            assert_eq!(got_highs(&Relocations::Full(&relas)), expected, "{relas:?}");
        }
    }

    #[test]
    fn small_and_indexed_pairs_share_alias_and_collision_rules() {
        let symbols = [symbol(3, 8), symbol(3, 8), symbol(4, 8)];
        for length in [8, 9] {
            for collision in [
                None,
                Some(R_RISCV_PCREL_HI20),
                Some(R_RISCV_GOT_HI20),
                Some(R_RISCV_TLS_GOT_HI20),
                Some(R_RISCV_TLS_GD_HI20),
            ] {
                let mut relas = vec![
                    rela(8, R_RISCV_PCREL_HI20, 0),
                    rela(16, R_RISCV_PCREL_LO12_I, 0),
                    rela(16, R_RISCV_RELAX, 0),
                    rela(20, R_RISCV_PCREL_LO12_S, 1),
                    rela(20, R_RISCV_RELAX, 0),
                    rela(24, R_RISCV_PCREL_LO12_I, 2),
                    rela(28, R_RISCV_PCREL_LO12_I, 99),
                ];
                if let Some(kind) = collision {
                    relas.push(rela(12, kind, 0));
                }
                relas.resize_with(length, || rela(40, R_RISCV_RELAX, 0));
                let mut cache = None;
                for again in [false, true] {
                    let mut rebases = Vec::new();
                    assert_eq!(
                        collect_pcrel_rebases(
                            &Relocations::Full(&relas),
                            (&symbols, &[]),
                            3,
                            8,
                            &mut cache,
                            &mut rebases,
                            |_| unreachable!("no low part has an addend")
                        ),
                        collision.is_none()
                    );
                    rebases.sort_unstable_by_key(|e| e.0);
                    let expected: &[_] = match collision {
                        Some(_) => &[],
                        None if again && length == 9 => &[(16, GP_REG)],
                        None => &[(16, GP_REG), (20, GP_REG)],
                    };
                    assert_eq!(rebases, expected);
                }
            }
        }
    }

    #[test]
    fn a_low_addend_out_of_reach_keeps_the_whole_pair() {
        let symbols = [symbol(3, 8)];
        for length in [5, 9] {
            let mut relas = marked_lows(&[
                rela(8, R_RISCV_PCREL_HI20, 0),
                rela(16, R_RISCV_PCREL_LO12_I, 0),
                Rela { r_addend: 4, ..rela(20, R_RISCV_PCREL_LO12_I, 0) },
            ]);
            relas.resize_with(length, || rela(40, R_RISCV_RELAX, 0));
            for reach in [4, 3] {
                let mut rebases = Vec::new();
                let relaxed = collect_pcrel_rebases(
                    &Relocations::Full(&relas),
                    (&symbols, &[]),
                    3,
                    8,
                    &mut None,
                    &mut rebases,
                    |addend| addend <= reach,
                );
                assert_eq!((relaxed, rebases.len()), if reach == 4 { (true, 2) } else { (false, 0) });
            }
        }
    }

    #[test]
    fn many_high_parts_at_one_offset_list_its_low_parts_once() {
        const PARTS: u32 = 30_000;
        let symbols = [symbol(3, 0)];
        let highs = (0..PARTS).map(|_| rela(0, R_RISCV_PCREL_HI20, 0));
        let relas: Vec<_> =
            highs.chain((0..PARTS).map(|low| rela(8 + 4 * u64::from(low), R_RISCV_PCREL_LO12_I, 0))).collect();
        let relas = marked_lows(&relas);
        let (mut cache, mut rebases) = (None, Vec::new());
        for _ in 0..PARTS {
            let relas = Relocations::Full(&relas);
            assert!(collect_pcrel_rebases(&relas, (&symbols, &[]), 3, 0, &mut cache, &mut rebases, |_| true));
        }
        assert_eq!(rebases.len(), 2 * PARTS as usize - 1);
    }
}
