//! Runtime relocation order: resolvers may read slots filled by earlier records.
use bald_elf_abi::Sym;
use bald_elf_types::{Arch, SHN_UNDEF, STT_GNU_IFUNC};

struct Order<'a> {
    relative: u32,
    irelative: u32,
    auth_irelative: u32,
    symbols: &'a [Sym],
    lld: bool,
    combine: bool,
}

pub fn sort(par: &bald_par::Par, bytes: &mut [u8], arch: Arch, symbols: &[Sym], lld: bool, combine: bool) {
    let irelative = bald_elf_arch_dynamic::r_irelative(arch);
    let order = Order {
        relative: bald_elf_arch_dynamic::r_relative(arch),
        irelative,
        auth_irelative: if arch.is_aarch64() { 1044 } else { irelative },
        symbols,
        lld,
        combine,
    };
    // Dynamic records are staged little-endian, even for a big-endian target;
    // their owner swaps the complete table after ordering. Constant widths let
    // LLVM use direct integer loads in the repeatedly evaluated key.
    match arch.reloc_entry_size() {
        8 => records::<8, false>(par, bytes, &order),
        12 => records::<12, false>(par, bytes, &order),
        16 => records::<16, false>(par, bytes, &order),
        24 => records::<24, false>(par, bytes, &order),
        _ => unreachable!("ELF relocation record size"),
    }
}

// Only REL and RELA layouts can enter the sorter. Record size fixes the ELF word width.
trait Layout {
    const WIDTH: usize;
}
impl Layout for [u8; 8] {
    const WIDTH: usize = 4;
}
impl Layout for [u8; 12] {
    const WIDTH: usize = 4;
}
impl Layout for [u8; 16] {
    const WIDTH: usize = 8;
}
impl Layout for [u8; 24] {
    const WIDTH: usize = 8;
}
fn records<const N: usize, const BIG: bool>(par: &bald_par::Par, bytes: &mut [u8], order: &Order<'_>)
where
    [u8; N]: Layout,
{
    let key = |record: &[u8; N]| {
        let width = <[u8; N]>::WIDTH;
        let word = |at: usize| {
            if width == 4 {
                let bytes = record[at..at + 4].try_into().unwrap();
                u64::from(if BIG { u32::from_be_bytes(bytes) } else { u32::from_le_bytes(bytes) })
            } else {
                let bytes = record[at..at + 8].try_into().unwrap();
                if BIG { u64::from_be_bytes(bytes) } else { u64::from_le_bytes(bytes) }
            }
        };
        let offset = word(0);
        let info = word(width);
        let (symbol, kind) = if width == 4 { (info >> 8, info as u32 & 255) } else { (info >> 32, info as u32) };
        let category = if kind == order.irelative || kind == order.auth_irelative {
            3
        } else if !order.lld
            && order
                .symbols
                .get(symbol as usize)
                .is_some_and(|sym| sym.sym_type() == STT_GNU_IFUNC && sym.st_shndx != SHN_UNDEF)
        {
            2
        } else if kind == order.relative {
            0
        } else {
            1
        };
        if order.lld && order.combine { (category, symbol, offset) } else { (category, 0, 0) }
    };
    let (records, remainder) = bytes.as_chunks_mut::<N>();
    debug_assert!(remainder.is_empty());
    if !(order.lld && order.combine) {
        // The key is the category alone: a stable partition into four.
        return partition(par, records, |record| key(record).0);
    }
    if !records.is_sorted_by_key(&key) {
        // Each key reads the symbol table: compute it once per record, and
        // sort in parallel. The index breaks ties, so the order is stable,
        // as GNU ordering requires. Gathering into a copy keeps the
        // permutation parallel; applying it in place walks cycles serially.
        use rayon::prelude::*;
        let mut keyed: Vec<_> = par.iter(&*records).enumerate().map(|(index, record)| (key(record), index)).collect();
        par.sort_unstable(&mut keyed);
        let sorted: Vec<[u8; N]> = par.iter(&keyed).map(|&(_, index)| records[index]).collect();
        par.iter_mut(records).zip(sorted).for_each(|(record, sorted)| *record = sorted);
    }
}

/// Stably reorder `records` by `category` (below four), in parallel: each
/// chunk's records go to its own range of each category's run.
fn partition<const N: usize>(par: &bald_par::Par, records: &mut [[u8; N]], category: impl Fn(&[u8; N]) -> u32 + Sync) {
    use rayon::prelude::*;
    const CHUNK: usize = 1 << 14;
    let categories: Vec<u8> = par.iter(&*records).with_min_len(CHUNK).map(|record| category(record) as u8).collect();
    if par.windows(&categories, 2).all(|pair| pair[0] <= pair[1]) {
        return;
    }
    let counts: Vec<[usize; 4]> = (par.chunks(&categories, CHUNK))
        .map(|chunk| {
            let mut counts = [0; 4];
            for &category in chunk {
                counts[usize::from(category)] += 1;
            }
            counts
        })
        .collect();
    let starts = chunk_starts(&counts);
    let mut sorted = bald_parallel_write::UninitVec::<[u8; N]>::new(records.len());
    let writer = sorted.writer();
    (par.chunks(records, CHUNK).zip(par.chunks(&categories, CHUNK)).zip(&starts)).for_each(
        |((records, categories), &start)| {
            // SAFETY: the chunks' ranges are disjoint and together cover every slot.
            scatter(records, categories, start, |slot, record| unsafe { writer.write(slot, *record) });
        },
    );
    // SAFETY: every record was written to exactly one slot.
    let sorted = unsafe { sorted.assume_init() };
    par.chunks_mut(records, CHUNK)
        .zip(par.chunks(&sorted, CHUNK))
        .for_each(|(out, sorted)| out.copy_from_slice(sorted));
}

#[inline(always)]
fn chunk_starts(counts: &[[usize; 4]]) -> Vec<[usize; 4]> {
    // Each chunk's first slot in each category's run.
    let mut next = [0usize; 4];
    let mut total = 0;
    for category in 0..4 {
        next[category] = total;
        total += counts.iter().map(|counts| counts[category]).sum::<usize>();
    }
    counts
        .iter()
        .map(|counts| {
            let start = next;
            for (next, count) in next.iter_mut().zip(counts) {
                *next += count;
            }
            start
        })
        .collect()
}

#[inline(always)]
fn scatter<T>(records: &[T], categories: &[u8], mut next: [usize; 4], mut write: impl FnMut(usize, &T)) {
    for (record, &category) in records.iter().zip(categories) {
        let slot = &mut next[usize::from(category)];
        write(*slot, record);
        *slot += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::{Order, records};

    #[test]
    fn partition_is_a_stable_sort_by_category() {
        // Records of 8 bytes: a category, then the original index.
        let count = 100_000u32;
        let mut records: Vec<[u8; 8]> = (0..count)
            .map(|index| {
                let category = (index.wrapping_mul(2_654_435_761) >> 30) % 4;
                let mut record = [0; 8];
                record[..4].copy_from_slice(&category.to_le_bytes());
                record[4..].copy_from_slice(&index.to_le_bytes());
                record
            })
            .collect();
        let mut expected = records.clone();
        expected.sort_by_key(|record| record[0]);
        bald_test_support_par::par(|par| super::partition(par, &mut records, |record| u32::from(record[0])));
        assert_eq!(records, expected);
        bald_test_support_par::par(|par| super::partition(par, &mut records, |record| u32::from(record[0])));
        assert_eq!(records, expected);
    }

    #[test]
    fn elf64_rel_decoder_retains_both_byte_orders() {
        for big in [false, true] {
            let order = Order { relative: 1, irelative: 2, auth_irelative: 3, symbols: &[], lld: true, combine: true };
            let mut input = Vec::new();
            let mut expected = Vec::new();
            for (kinds, output) in [([3u64, 1, 2, 4], &mut input), ([1, 4, 2, 3], &mut expected)] {
                for kind in kinds {
                    for value in [kind * 8, kind] {
                        output.extend(if big { value.to_be_bytes() } else { value.to_le_bytes() });
                    }
                }
            }
            bald_test_support_par::par(|par| {
                if big {
                    records::<16, true>(par, &mut input, &order);
                } else {
                    records::<16, false>(par, &mut input, &order);
                }
            });
            assert_eq!(input, expected);
        }
    }
}

#[cfg(kani)]
mod proofs;
