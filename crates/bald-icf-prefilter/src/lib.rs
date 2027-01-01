//! Reject code fingerprints that occur once before resolving ICF targets.
//! Hash the bytes that survive relocation, ignoring whole fields where
//! a coarser filter is cheaper. Collisions keep extra candidates. Exact
//! comparison still decides whether two sections may fold.

mod adjacent;
pub mod stream;

use bald_elf_types::Arch;
use bald_input_types::{FileRef, SectionId};
use bald_reloc_records::Relocations;
use rayon::prelude::*;
use std::hash::Hasher;
use std::sync::atomic::{AtomicU64, Ordering};

pub mod addrsig;
mod duplicates;
use duplicates::repeated;

const MAX_COPY: usize = 64 * 1024;

#[derive(Clone, Copy)]
struct Field {
    width: u32,
    keep: u32,
}

#[inline]
fn decode(arch: Arch, kind: u32) -> Field {
    let (width, survives) = bald_icf_relocations::field(arch, kind);
    // Only AArch64 instruction fields need a mask in this pass.
    // They are four bytes wide on both endian variants.
    let keep = if arch.is_aarch64() && width == 4 { survives as u32 } else { 0 };
    Field { width: width as u32, keep }
}

fn fingerprint_inner<const INSTRUCTIONS: bool>(
    arch: Arch,
    bytes: &[u8],
    relas: &Relocations<'_>,
    fields: &[Field],
    scratch: &mut Vec<u8>,
) -> u64 {
    // Hash the code in one pass when many short spans would each need a
    // keyed hash. Limit scratch space per job. Equal candidates have the
    // same lengths and relocation counts, so always take the same path.
    let whole = INSTRUCTIONS || (relas.len() >= 3 && bytes.len() <= MAX_COPY);
    scratch.clear();
    let mut hash = bald_name_table::KeyedHasher::default();
    hash.write_usize(bytes.len());
    let mut position = 0usize;
    for rela in relas {
        let Ok(offset) = usize::try_from(rela.r_offset) else {
            return 0;
        };
        let end = offset.min(bytes.len());
        if !whole {
            hash.write(&bytes[position.min(end)..end]);
        }
        hash.write_u64(rela.r_offset);
        hash.write_u32(rela.rtype());
        let field = fields.get(rela.rtype() as usize).copied().unwrap_or_else(|| decode(arch, rela.rtype()));
        let Some(next) = offset.checked_add(field.width as usize) else {
            return 0;
        };
        if !whole {
            position = position.max(next);
            continue;
        }
        // A compiler normally leaves all destination bits clear. A
        // previous, overlapping site can only have cleared more bits.
        if field.width == 4 && next <= bytes.len() {
            let word = u32::from_le_bytes(bytes[offset..next].try_into().unwrap());
            if word & !field.keep == 0 {
                continue;
            }
        }
        if scratch.is_empty() {
            scratch.extend_from_slice(bytes);
        }
        let dst = &mut scratch[end..next.min(bytes.len())];
        if INSTRUCTIONS && dst.len() == 4 {
            let word = u32::from_le_bytes(dst[..].try_into().unwrap());
            dst.copy_from_slice(&(word & field.keep).to_le_bytes());
        } else {
            dst.fill(0);
        }
    }
    if whole && !scratch.is_empty() {
        hash.write(scratch);
    } else {
        hash.write(&bytes[position.min(bytes.len())..]);
    }
    // Zero means unpriced or too small. Coalescing zero with one can only
    // keep extra candidates, just like any other fingerprint collision.
    hash.finish().max(1)
}

// When the destination bits are already clear we can hash the code as
// stored. Choose the relocation representation once per section. The OR
// detects a change at any site, including overlapping ones. On a miss
// restart from the beginning to apply the masks in their original order.
#[inline(always)]
fn clear_fields<T: Copy>(
    rows: &[T],
    decode: impl Fn(T) -> bald_elf_abi::Rela,
    bytes: &[u8],
    fields: &[Field],
) -> Option<u64> {
    let mut hash = bald_name_table::KeyedHasher::default();
    hash.write_usize(bytes.len());
    let mut dirty = 0u32;
    for &record in rows {
        let row = decode(record);
        let field = fields.get(row.rtype() as usize)?;
        if field.width != 4 {
            return None;
        }
        let offset = usize::try_from(row.r_offset).ok()?;
        let word = u32::from_le_bytes(*bytes.get(offset..)?.first_chunk()?);
        dirty |= word & !field.keep;
        hash.write_u64(row.r_offset);
        hash.write_u32(row.rtype());
    }
    if dirty != 0 {
        return None;
    }
    hash.write(bytes);
    Some(hash.finish().max(1))
}

#[inline]
fn fingerprint(arch: Arch, bytes: &[u8], relas: &Relocations<'_>, fields: &[Field], scratch: &mut Vec<u8>) -> u64 {
    // Only try forms that fingerprint_inner hashes as a whole.
    if bytes.len() <= MAX_COPY && (arch.is_aarch64() || (arch.is_x86_64() && relas.len() >= 3)) && !fields.is_empty() {
        let direct = match *relas {
            Relocations::Compact(rows) => clear_fields(rows, bald_reloc_records::CompactRela::decode, bytes, fields),
            Relocations::Full(rows) => clear_fields(rows, |r| r, bytes, fields),
        };
        if let Some(value) = direct {
            scratch.clear();
            return value;
        }
    }
    if covers_instructions(arch, bytes.len()) {
        fingerprint_inner::<true>(arch, bytes, relas, fields, scratch)
    } else {
        fingerprint_inner::<false>(arch, bytes, relas, fields, scratch)
    }
}

/// Whether the prefilter hashes the instruction bits outside the
/// relocation field. Larger sections use a stream of unchanged spans.
#[inline]
pub fn covers_instructions(arch: Arch, len: usize) -> bool {
    arch.is_aarch64() && len <= MAX_COPY
}

// For a section with many relocations, try to disprove equality without
// reading any instructions. The exact comparison needs the same length,
// relocation count and ordered (offset, kind) pairs. Ignore symbol numbers
// and addends: two different symbols may themselves fold.
const SAMPLE_AT: usize = 32;
fn sample(len: usize, relas: Relocations<'_>) -> u64 {
    let n = relas.len();
    debug_assert!(n >= SAMPLE_AT);
    let mut key = bald_name_table::KeyedHasher::default();
    key.write_usize(len);
    key.write_usize(n);
    for i in [0, n / 3, n - 1 - n / 3, n - 1] {
        let rela = relas.at(i);
        key.write_u64(rela.r_offset);
        key.write_u32(rela.rtype());
    }
    key.finish().max(1)
}

// A single object can supply nearly the whole link. Keep a bound on
// the number of sections a worker must hash without help.
const BATCH: usize = 1024;

struct Batch<'a> {
    start: usize,
    file: usize,
    sections: &'a [SectionId],
}

fn batches(per_file: &[Vec<SectionId>]) -> (Vec<usize>, Vec<Batch<'_>>) {
    let mut starts = Vec::with_capacity(per_file.len());
    let mut work = Vec::with_capacity(per_file.len());
    let mut start = 0;
    for (file, sections) in per_file.iter().enumerate() {
        starts.push(start);
        for sections in sections.chunks(BATCH) {
            work.push(Batch { start, file, sections });
            start += sections.len();
        }
    }
    (starts, work)
}

// A bucket has two bits, seen once and seen again. Defer only its
// first section. Every later section can hash its code immediately,
// even while another worker is still going through the same pattern.
// A collision simply sends both sections to the full filter.
struct Samples(Vec<AtomicU64>);

impl Samples {
    fn new(count: usize) -> Self {
        // Sixteen buckets per candidate, rounded up. Cap the table
        // at 4 MiB. Typically only a fraction of candidates use it.
        let words = count.div_ceil(2).min(1 << 19).next_power_of_two();
        Self((0..words).map(|_| AtomicU64::new(0)).collect())
    }

    fn bucket(&self, key: u64) -> (&AtomicU64, u64) {
        let index = (key as usize >> 5) & (self.0.len() - 1);
        (&self.0[index], 1 << (2 * (key & 31)))
    }

    fn first(&self, key: u64) -> bool {
        let (word, once) = self.bucket(key);
        let twice = once << 1;
        // Keep a frequent pattern read-only once it has repeated.
        if word.load(Ordering::Relaxed) & twice != 0 {
            return false;
        }
        if word.fetch_or(once, Ordering::Relaxed) & once == 0 {
            return true;
        }
        word.fetch_or(twice, Ordering::Relaxed);
        false
    }

    fn shared(&self, key: u64) -> bool {
        let (word, once) = self.bucket(key);
        word.load(Ordering::Relaxed) & (once << 1) != 0
    }
}

fn filter_sections<'a>(
    par: &bald_par::Par,
    work: &[Batch<'_>],
    count: usize,
    arch: Arch,
    read: impl Fn(usize, SectionId) -> Option<(&'a [u8], &'a Relocations<'a>)> + Sync,
) -> (Vec<u64>, Vec<bool>) {
    let locate = |i| {
        let batch = &work[work.partition_point(|b| b.start <= i) - 1];
        (batch.file, batch.sections[i - batch.start])
    };
    // Sample up to 128 sections. Stop at the first evidence of
    // different layouts among the long relocation lists.
    let mut pilot = (0..count).step_by(count.div_ceil(128).max(1)).filter_map(|i| {
        let (file, section) = locate(i);
        let (bytes, relas) = read(file, section)?;
        (relas.len() >= SAMPLE_AT).then(|| sample(bytes.len(), *relas))
    });
    // Hash directly into the final ranges, in file and section order.
    let offset = |i| work.get(i).map_or(count, |batch: &Batch<'_>| batch.start);
    let fields: &[Field; 2048] = &std::array::from_fn(|kind| decode(arch, kind as u32));
    let full = &|file, section, scratch: &mut Vec<u8>| {
        read(file, section).map_or(0, |(bytes, relas)| fingerprint(arch, bytes, relas, fields, scratch))
    };
    // Keep the one-pass path without a deferred column for uniform inputs.
    if pilot.next().is_none_or(|first| pilot.all(|key| key == first)) {
        let runs = par.iter(work).map(|batch| {
            let mut scratch = Vec::new();
            batch.sections.iter().map(move |&section| full(batch.file, section, &mut scratch))
        });
        let hashes = bald_parallel_write::runs::collect(runs, offset);
        let keep = repeated(par, &hashes);
        return (hashes, keep);
    }
    let samples = Samples::new(count);
    let (read, table) = (&read, &samples);
    let runs = par.iter(work).map(|batch| {
        let mut scratch = Vec::new();
        batch.sections.iter().map(move |&section| {
            let Some((bytes, relas)) = read(batch.file, section) else {
                return (0, false);
            };
            if relas.len() >= SAMPLE_AT {
                let key = sample(bytes.len(), *relas);
                if table.first(key) {
                    return (key, true);
                }
            }
            (fingerprint(arch, bytes, relas, fields, &mut scratch), false)
        })
    });
    let (mut hashes, mut deferred): (Vec<_>, Vec<_>) = bald_parallel_write::runs::ordered(runs, &offset).unzip();
    // After the barrier, complete the first fingerprint in every
    // shared bucket, regardless of which worker saw that section.
    par.iter_mut(&mut hashes).zip(par.iter_mut(&mut deferred)).enumerate().with_min_len(4096).for_each_init(
        Vec::new,
        |scratch, (i, (hash, first))| {
            if *first && table.shared(*hash) {
                let (file, section) = locate(i);
                *hash = full(file, section, scratch);
                *first = false;
            } else if *first {
                *hash = 0; // Keep unique samples out of the full counters.
            }
        },
    );
    drop(samples);
    // Zero normally means unpriced and survives. Exclude the entries
    // left deferred because their samples prove uniqueness.
    let mut keep = repeated(par, &hashes);
    par.iter_mut(&mut keep).zip(par.iter(&deferred)).with_min_len(4096).for_each(|(k, &d)| *k &= !d);
    (hashes, keep)
}

/// Preserve order while pruning uniquely fingerprinted, nontrivial sections.
/// Tiny sections remain on the original path: they are cheap to analyze and
/// common short instruction sequences are especially likely to repeat.
/// Return fingerprints in surviving order, or empty when the filter is off.
pub fn retain(par: &bald_par::Par, files: &[FileRef<'_>], per_file: &mut [Vec<SectionId>], arch: Arch) -> Vec<u64> {
    let count: usize = per_file.iter().map(Vec::len).sum();
    if count < 65_536 {
        return Vec::new();
    }
    let (starts, work) = batches(per_file);
    let (hashes, keep) = filter_sections(par, &work, count, arch, |file, section| {
        let object = files[file];
        let bytes = object.section_bytes(section.index()).ok()?;
        // Below 16 bytes almost all functions still have twins.
        if bytes.len() < 16 {
            return None;
        }
        Some((bytes, object.relas_for(section.index()).ok()?))
    });
    drop(work);
    par.iter_mut(per_file).zip(par.iter(&starts)).for_each(|(sections, &start)| {
        let mut position = start;
        sections.retain(|_| {
            let keep = keep[position];
            position += 1;
            keep
        });
    });
    // Compact in the same file/section order as the retained candidate list.
    // Zero remains an unpriced entry and takes the original hashing path.
    const RUN: usize = 1 << 15;
    let kept = |(hashes, keep): (&[u64], &[bool])| -> Vec<u64> {
        hashes.iter().zip(keep).filter(|&(_, &keep)| keep).map(|(&hash, _)| hash).collect()
    };
    let runs = par.chunks(&hashes, RUN).zip(par.chunks(&keep, RUN)).map(kept).collect();
    bald_parallel_write::par_flatten(par, runs)
}

#[cfg(test)]
mod tests {
    use super::{Field, MAX_COPY, decode, fingerprint, repeated};
    use bald_binary_read::endian::{ByteOrder, Le};
    use bald_elf_abi::Rela;
    use bald_elf_types::{Arch, R_AARCH64_CALL26, R_X86_64_PC32};
    use bald_reloc_records::Relocations;

    #[test]
    fn unpriced_and_repeated_sections_survive_unique_layouts() {
        use bald_input_types::SectionId;
        let rows = [Rela { r_offset: 4, r_info: u64::from(R_X86_64_PC32), r_addend: 0 }; 32];
        let relas = Relocations::Full(&rows);
        let files = [(0..128).map(SectionId::from_usize_unchecked).collect()];
        let (_, work) = super::batches(&files);
        let read = |_, id: SectionId| (id.index() > 0).then_some((&[0; 142][..(16 + id.index()).min(142)], &relas));
        let (hashes, keep) = bald_test_support_par::par(|p| super::filter_sections(p, &work, 128, Arch::X86_64, read));
        let full = fingerprint(Arch::X86_64, &[0; 142], &relas, &[], &mut Vec::new());
        assert!(keep[0] && keep[126] && keep[127]);
        assert_eq!((hashes[0], hashes[126], hashes[127]), (0, full, full));
    }

    #[test]
    fn colliding_sample_keys_only_defer_one_section() {
        use rayon::prelude::*;
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let table = super::Samples::new(1);
            let first = par.into_iter(0..65_536usize).filter(|&i| table.first(i as u64)).count();
            assert_eq!(first, 32);
            assert!((0..65_536).all(|key| table.shared(key)));
        });
    }

    #[test]
    fn direct_hash_matches_masking_for_full_and_compact_rows() {
        use bald_reloc_records::CompactRela;

        for (arch, kind, opcode) in [
            (Arch::X86_64, R_X86_64_PC32, 0u32),
            (Arch::Aarch64, R_AARCH64_CALL26, 0x9400_0000),
            (Arch::Aarch64Be, R_AARCH64_CALL26, 0x9400_0000),
        ] {
            let fields: [Field; 2048] = std::array::from_fn(|kind| decode(arch, kind as u32));
            let record = |r_offset| Rela { r_offset, r_info: (17 << 32) | u64::from(kind), r_addend: -4 };
            let mut scratch = vec![0x55; 32];
            let mut check = |rows: [Rela; 3], bytes: &[u8], direct: bool| {
                let slim = rows.map(|row| CompactRela::encode(row).unwrap());
                let expected = fingerprint(arch, bytes, &Relocations::Full(&rows), &[], &mut Vec::new());
                assert_eq!(super::clear_fields(&slim, CompactRela::decode, bytes, &fields), direct.then_some(expected));
                for relas in [Relocations::Compact(&slim), Relocations::Full(&rows)] {
                    assert_eq!(fingerprint(arch, bytes, &relas, &fields, &mut scratch), expected);
                    if direct {
                        assert!(scratch.is_empty());
                    }
                }
            };
            let mut bytes = [0; 24];
            bytes[1..5].copy_from_slice(&opcode.to_le_bytes());
            bytes[9..13].copy_from_slice(&opcode.to_le_bytes());
            bytes[19] = 0xff;
            let rows = [record(9), record(1), record(9)];
            check(rows, &bytes, true);
            // Any nonzero destination bit requires normalization, even in
            // the middle of a sequence of otherwise clear words.
            bytes[1] = 2;
            check(rows, &bytes, false);
            bytes[1] = 0;
            check([record(1), record(9), record(21)], &bytes, false);
            check([record(1), record(9), record(u64::from(u32::MAX))], &bytes, false);
            bytes.fill(0);
            let overlap = [record(5), record(4), record(7)];
            check(overlap, &bytes, true);
            bytes[6] = 1;
            check(overlap, &bytes, false);
        }
    }

    #[test]
    fn direct_hash_declines_unknown_and_wide_fields() {
        use bald_elf_types::R_X86_64_64;
        let fields: [Field; 2048] = std::array::from_fn(|kind| decode(Arch::X86_64, kind as u32));
        for (r_info, r_offset) in [(R_X86_64_64, 0), (u32::MAX, 0), (R_X86_64_PC32, u64::MAX)] {
            let rows = [Rela { r_offset, r_info: u64::from(r_info), r_addend: 0 }; 3];
            let bytes = [0u8; 16];
            assert_eq!(super::clear_fields(&rows, |r| r, &bytes, &fields), None);
            let relas = Relocations::Full(&rows);
            assert_eq!(
                fingerprint(Arch::X86_64, &bytes, &relas, &fields, &mut Vec::new()),
                fingerprint(Arch::X86_64, &bytes, &relas, &[], &mut Vec::new())
            );
        }
    }

    #[test]
    fn cached_fields_preserve_fingerprints_across_architectures_and_fallbacks() {
        let bytes: Vec<u8> = (0..128).map(|i| (i * 37) as u8).collect();
        for arch in [
            Arch::X86_64,
            Arch::Aarch64,
            Arch::Aarch64Be,
            Arch::Riscv64,
            Arch::LoongArch64,
            Arch::Ppc64,
            Arch::Sh4,
            Arch::Arm,
        ] {
            let fields: [Field; 2048] = std::array::from_fn(|kind| decode(arch, kind as u32));
            for kind in (0..2051).chain([u32::MAX]) {
                // Include overlapping and decreasing sites. The prefilter's
                // coarse byte masking must remain identical even there.
                let records = [
                    Rela { r_offset: 4, r_info: u64::from(kind), r_addend: 9 },
                    Rela { r_offset: 2, r_info: u64::from(kind), r_addend: -1 },
                ];
                for records in [&records[..], &[records[0], records[1], records[0]]] {
                    let relas = Relocations::Full(records);
                    assert_eq!(
                        fingerprint(arch, &bytes, &relas, &fields, &mut Vec::new()),
                        fingerprint(arch, &bytes, &relas, &[], &mut Vec::new()),
                        "{arch:?}, {kind}"
                    );
                }
            }
        }
    }

    #[test]
    fn only_relocation_fields_disappear_across_the_copy_limit() {
        let mut scratch = Vec::new();
        for size in [16, 63, 64, MAX_COPY, MAX_COPY + 1] {
            let at = |r_offset| Rela { r_offset, r_info: u64::from(R_X86_64_PC32), r_addend: 0 };
            // Out of order, overlapping and truncated at the section end.
            let records = [at(6), at(8), at(6), at(size as u64 - 2)];
            let mut hash =
                |bytes: &[u8]| fingerprint(Arch::X86_64, bytes, &Relocations::Full(&records), &[], &mut scratch);
            let mut body = vec![0; size];
            let plain = hash(&body);
            body[6..12].fill(0xff);
            body[size - 2..].fill(0x55);
            assert_eq!(plain, hash(&body));
            body[12] = 1;
            assert_ne!(plain, hash(&body));
            body.fill(0);
            assert_eq!(plain, hash(&body));
            let complete = Relocations::Full(&records[..3]);
            let zero = fingerprint(Arch::X86_64, &body, &complete, &[], &mut scratch);
            body[11] = 7;
            assert_eq!(zero, fingerprint(Arch::X86_64, &body, &complete, &[], &mut scratch));
        }
    }

    #[test]
    fn one_large_object_splits_without_losing_file_or_section_order() {
        use super::{BATCH, batches};
        use bald_input_types::SectionId;

        let n = 65 * BATCH + 3;
        let large = (0..n).map(SectionId::from_usize_unchecked).collect();
        let files = [vec![], large, vec![], vec![SectionId::from_usize_unchecked(7)], vec![]];
        let (starts, work) = batches(&files);
        assert_eq!(starts, [0, 0, n, n, n + 1]);
        let mut next = 0;
        for batch in work {
            assert_eq!(batch.start, next);
            assert!((1..=BATCH).contains(&batch.sections.len()));
            let file = if next < n { 1 } else { 3 };
            assert_eq!(batch.file, file);
            let offset = next - starts[file];
            assert_eq!(batch.sections, &files[file][offset..offset + batch.sections.len()]);
            next += batch.sections.len();
        }
        assert_eq!(next, n + 1);
    }

    #[test]
    fn collisions_and_unpriced_sections_survive_every_partition() {
        let mut hashes: Vec<_> = (1..70_001).collect();
        hashes[0] = 0;
        hashes[3] = hashes[60_000];
        hashes[16_383] = hashes[16_384];
        hashes[40_000] = u64::MAX;
        hashes[40_001] = u64::MAX;
        let mut expected = vec![false; hashes.len()];
        for index in [0, 3, 60_000, 16_383, 16_384, 40_000, 40_001] {
            expected[index] = true;
        }
        for threads in [1, 4, 16] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
            assert_eq!(bald_test_support_par::install(&pool, |par| repeated(par, &hashes)), expected);
        }
    }

    #[test]
    fn aarch64_ignores_immediates_targets_and_addends_but_keeps_opcodes() {
        let a = Rela { r_offset: 4, r_info: (17u64 << 32) | u64::from(R_AARCH64_CALL26), r_addend: 0 };
        let b = Rela { r_info: (29u64 << 32) | u64::from(R_AARCH64_CALL26), r_addend: 91, ..a };
        let sample = |rows: &[Rela]| super::sample(512, Relocations::Full(rows));
        assert_eq!(sample(&[a; 32]), sample(&[b; 32]));
        // AArch64 instructions are little endian even in a big endian file.
        for arch in [Arch::Aarch64, Arch::Aarch64Be] {
            for len in [16, MAX_COPY, MAX_COPY + 1] {
                let mut scratch = Vec::new();
                let mut body = vec![0; len];
                Le::put_at::<u32>(&mut body, 4, 0x9400_0000);
                let plain = fingerprint(arch, &body, &Relocations::Full(&[a]), &[], &mut scratch);
                assert!(scratch.is_empty());
                let mut hash = |bytes: &[u8]| fingerprint(arch, bytes, &Relocations::Full(&[b]), &[], &mut scratch);
                Le::put_at::<u32>(&mut body, 4, 0x97ff_ffff);
                assert_eq!(plain, hash(&body));
                Le::put_at::<u32>(&mut body, 4, 0x17ff_ffff);
                assert_eq!(plain != hash(&body), super::covers_instructions(arch, len));
                Le::put_at::<u32>(&mut body, 4, 0x9400_0000);
                body[8] = 1;
                assert_ne!(plain, hash(&body));
                assert_ne!(plain, hash(&body[..len - 1]));
            }
        }
    }

    #[test]
    fn aarch64_preserves_registers_and_clears_only_the_written_bits() {
        use bald_elf_types::{R_AARCH64_ADD_ABS_LO12_NC, R_AARCH64_ADR_PREL_PG_HI21};
        let at = |r_offset, kind| Rela { r_offset, r_info: u64::from(kind), r_addend: 0 };
        let records = [at(1, R_AARCH64_ADR_PREL_PG_HI21), at(5, R_AARCH64_ADD_ABS_LO12_NC)];
        let relas = Relocations::Full(&records);
        let mut bytes = [0; 16];
        Le::put_at::<u32>(&mut bytes, 1, 0x9000_0008);
        Le::put_at::<u32>(&mut bytes, 5, 0x9100_0108);
        let mut scratch = Vec::new();
        let plain = fingerprint(Arch::Aarch64, &bytes, &relas, &[], &mut scratch);
        assert!(scratch.is_empty());
        let mut changed = bytes;
        Le::put_at::<u32>(&mut changed, 1, 0xf0ff_ffe8);
        Le::put_at::<u32>(&mut changed, 5, 0x913f_fd08);
        assert_eq!(plain, fingerprint(Arch::Aarch64, &changed, &relas, &[], &mut scratch));
        assert_eq!(scratch, bytes);
        for offset in [1, 5] {
            let mut other_register = bytes;
            other_register[offset] ^= 1;
            assert_ne!(plain, fingerprint(Arch::Aarch64, &other_register, &relas, &[], &mut scratch));
        }
    }

    #[test]
    fn overlapping_sites_never_restore_bits_and_short_fields_are_ignored() {
        let call = |r_offset| Rela { r_offset, r_info: u64::from(R_AARCH64_CALL26), r_addend: 0 };
        let bytes = [0xff; 16];
        // The byte at 6 is an opcode at 3 and an immediate at 6.
        for records in [[call(6), call(3), call(14)], [call(3), call(6), call(14)]] {
            let mut scratch = Vec::new();
            let relas = Relocations::Full(&records);
            let hash = fingerprint(Arch::Aarch64, &bytes, &relas, &[], &mut scratch);
            let mut expected = bytes;
            expected[3..9].fill(0);
            expected[9] = 0xfc;
            expected[14..].fill(0);
            assert_eq!(scratch, expected);
            assert_eq!(hash, fingerprint(Arch::Aarch64, &expected, &relas, &[], &mut scratch));
        }
    }
}
