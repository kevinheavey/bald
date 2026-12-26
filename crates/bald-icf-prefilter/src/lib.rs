//! Reject code fingerprints that occur once before resolving ICF targets.
//! A fingerprint is only a necessary condition for equality: all relocation
//! fields are ignored, including their surviving instruction bits. Collisions
//! keep extra candidates; they never decide that two sections may fold.

use bald_elf_types::Arch;
use bald_input_types::{FileId, FileRef, InputSectionId, SectionId};
use bald_reloc_records::Relocations;
use rayon::prelude::*;
use std::hash::Hasher;

mod duplicates;
use duplicates::repeated;

const MAX_COPY: usize = 64 * 1024;

fn fingerprint(arch: Arch, bytes: &[u8], relas: &Relocations<'_>, widths: &[usize], scratch: &mut Vec<u8>) -> u64 {
    // Hash the code in one pass when many short spans would each need a
    // keyed hash. Limit scratch space per job. Equal candidates have the
    // same lengths and relocation counts, so always take the same path.
    let whole = relas.len() >= 3 && bytes.len() <= MAX_COPY;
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
        let width = widths
            .get(rela.rtype() as usize)
            .copied()
            .unwrap_or_else(|| bald_icf_relocations::field(arch, rela.rtype()).0);
        let Some(next) = offset.checked_add(width) else {
            return 0;
        };
        if !whole {
            position = position.max(next);
            continue;
        }
        let field = end..next.min(bytes.len());
        // Ordinary x86-64 code already has zeroes in its rel32 fields.
        if scratch.is_empty() {
            if bytes[field.clone()] == [0; 4] {
                continue;
            }
            scratch.extend_from_slice(bytes);
        }
        let dst = &mut scratch[field];
        if dst.len() == 4 {
            dst.copy_from_slice(&[0; 4]);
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

/// Preserve order while pruning uniquely fingerprinted, nontrivial sections.
/// Tiny sections remain on the original path: they are cheap to analyze and
/// common short instruction sequences are especially likely to repeat.
/// Return fingerprints in surviving order, or empty when the filter is off.
pub fn retain(par: &bald_par::Par, files: &[FileRef<'_>], per_file: &mut [Vec<SectionId>], arch: Arch) -> Vec<u64> {
    let count: usize = per_file.iter().map(Vec::len).sum();
    if count < 65_536 {
        return Vec::new();
    }
    // Decode the architecture once per large pass. Unusual relocation kinds
    // still use the authoritative field decoder; fingerprints stay identical.
    let widths: [usize; 2048] = std::array::from_fn(|kind| bald_icf_relocations::field(arch, kind as u32).0);
    let mut starts = Vec::with_capacity(per_file.len());
    let mut total = 0;
    for sections in &*per_file {
        starts.push(total);
        total += sections.len();
    }
    let sections = bald_parallel_write::par_flatten(
        par,
        par.iter(&*per_file)
            .enumerate()
            .map(|(file, sections)| {
                sections
                    .iter()
                    .map(|&section| InputSectionId::new(FileId::from_usize_unchecked(file), section))
                    .collect()
            })
            .collect(),
    );
    let hashes: Vec<_> = par
        .iter(&sections)
        .map_init(Vec::new, |scratch, section| {
            let object = files[section.file().index()];
            let Ok(bytes) = object.section_bytes(section.section().index()) else {
                return 0;
            };
            if bytes.len() < 64 {
                return 0;
            }
            let Ok(relas) = object.relas_for(section.section().index()) else {
                return 0;
            };
            fingerprint(arch, bytes, relas, &widths, scratch)
        })
        .collect();
    let keep = repeated(par, &hashes);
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
    use super::{MAX_COPY, fingerprint, repeated};
    use bald_binary_read::endian::{ByteOrder, Le};
    use bald_elf_abi::Rela;
    use bald_elf_types::{Arch, R_AARCH64_CALL26, R_X86_64_PC32};
    use bald_reloc_records::Relocations;

    #[test]
    fn cached_widths_preserve_fingerprints_across_architectures_and_fallbacks() {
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
            let widths: [usize; 2048] = std::array::from_fn(|kind| bald_icf_relocations::field(arch, kind as u32).0);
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
                        fingerprint(arch, &bytes, &relas, &widths, &mut Vec::new()),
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
        for size in [64, MAX_COPY, MAX_COPY + 1] {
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
    fn relocation_fields_targets_and_addends_are_only_coarse_filters() {
        let mut left = [0u8; 64];
        let mut right = left;
        Le::put_at::<u32>(&mut left, 4, 0x9400_0000u32);
        Le::put_at::<u32>(&mut right, 4, 0x17ff_ffffu32);
        let a = Rela { r_offset: 4, r_info: (17u64 << 32) | u64::from(R_AARCH64_CALL26), r_addend: 0 };
        let b = Rela { r_info: (29u64 << 32) | u64::from(R_AARCH64_CALL26), r_addend: 91, ..a };
        assert_eq!(
            fingerprint(Arch::Aarch64, &left, &Relocations::Full(&[a]), &[], &mut Vec::new()),
            fingerprint(Arch::Aarch64, &right, &Relocations::Full(&[b]), &[], &mut Vec::new())
        );
        right[32] = 1;
        assert_ne!(
            fingerprint(Arch::Aarch64, &left, &Relocations::Full(&[a]), &[], &mut Vec::new()),
            fingerprint(Arch::Aarch64, &right, &Relocations::Full(&[b]), &[], &mut Vec::new())
        );
        assert_ne!(
            fingerprint(Arch::Aarch64, &left, &Relocations::Full(&[a]), &[], &mut Vec::new()),
            fingerprint(Arch::Aarch64, &left[..63], &Relocations::Full(&[a]), &[], &mut Vec::new())
        );
    }
}
