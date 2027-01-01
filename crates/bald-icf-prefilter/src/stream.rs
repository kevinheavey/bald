//! Finish the fingerprint of a retained section and collect the targets
//! for exact comparison. Small links may have skipped the first filter.

use crate::adjacent;
use bald_elf_abi::Rela;
use bald_elf_types::Arch;
use bald_failure::{Done, Failure::Unproven};
use bald_icf_relocations::{field, preserved};
use bald_icf_types::{Target, h, target_record::TargetBuilder};
use bald_name_table::keyed::Keys;
use bald_reloc_records::Relocations;

/// Route exact ICF checks by hashing contiguous bytes in machine-word blocks.
#[inline]
pub fn hash_bytes(keys: Keys, seed: &mut u64, bytes: &[u8]) {
    if !bytes.is_empty() {
        *seed = h(*seed, keys.hash(bytes));
    }
}

/// A nonzero fingerprint was computed by the first filter with this
/// architecture, byte slice and relocation stream. On AArch64 `resolve`
/// must give the same result for a given symbol and addend.
#[inline]
pub fn hash(
    arch: Arch,
    bytes: &[u8],
    relas: &Relocations<'_>,
    fingerprint: u64,
    seed: &mut u64,
    targets: &mut TargetBuilder<'_>,
    resolve: impl Fn(&Rela) -> Option<Target>,
) -> Done {
    if fingerprint == 0 {
        scan::<false>(arch, bytes, relas, fingerprint, seed, targets, resolve)
    } else {
        scan::<true>(arch, bytes, relas, fingerprint, seed, targets, resolve)
    }
}

fn scan<const PRICED: bool>(
    arch: Arch,
    bytes: &[u8],
    relas: &Relocations<'_>,
    fingerprint: u64,
    seed: &mut u64,
    targets: &mut TargetBuilder<'_>,
    resolve: impl Fn(&Rela) -> Option<Target>,
) -> Done {
    // The fingerprint covers length, unchanged bytes, offsets and types.
    // Add each target and any surviving instruction bits left out by
    // the prefilter. Exact comparison still checks each original site.
    *seed = h(*seed, if PRICED { fingerprint } else { bytes.len() as u64 });
    let (mut position, keys) = (0usize, Keys::get());
    targets.reserve(relas.len());
    let hash_preserved = !(arch.is_x86_family() || PRICED && crate::covers_instructions(arch, bytes.len()));
    if PRICED && !hash_preserved {
        if arch.is_aarch64() {
            return match relas {
                Relocations::Full(rows) => adjacent::aarch64(rows, |row| row, resolve, targets),
                Relocations::Compact(rows) => {
                    adjacent::aarch64(rows, bald_reloc_records::CompactRela::decode, resolve, targets)
                }
            };
        }
        for rela in relas {
            targets.push(resolve(&rela).ok_or(Unproven)?);
        }
        return Ok(());
    }
    for rela in relas {
        let offset = rela.r_offset as usize;
        let end = offset.min(bytes.len());
        if !PRICED {
            hash_bytes(keys, seed, &bytes[position.min(end)..end]);
            position = position.max(offset + field(arch, rela.rtype()).0);
        }
        if hash_preserved {
            *seed = h(*seed, preserved(arch, rela.rtype(), bytes, offset));
        }
        if !PRICED {
            *seed = h(*seed, rela.r_offset);
            *seed = h(*seed, rela.rtype() as u64);
        }
        targets.push(resolve(&rela).ok_or(Unproven)?);
    }
    if !PRICED {
        hash_bytes(keys, seed, &bytes[position.min(bytes.len())..]);
    }
    Ok(())
}
