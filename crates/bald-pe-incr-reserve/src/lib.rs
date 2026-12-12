//! Tail reserves: room at the end of the output sections hot objects
//! contribute to, where a patch places what no longer fits in its slot.
use bald_coff::CoffObject;
use bald_pe_write_prepare::Prepared;
use rustc_hash::FxHashSet;

/// Output sections a re-placing patch may add to.
/// `.idata` takes the import directories of patches that add imports.
const RESERVED: [&[u8]; 7] = [b".text", b".rdata", b".data", b".xdata", b".pdata", b".bss", b".idata"];

/// Room for moved and new contributions, beyond what the hot objects
/// already occupy: as much again, plus a fixed amount for new ones, plus
/// room for other objects' first edits to move contributions there whole
/// (they have no growth slots): a sixteenth of `.text` (Blender's first
/// commit after a full link moved a thirty-second's worth and 512 bytes
/// more), an eighth of the smaller sections (unwind data moves with any
/// changed code), from 256 KiB to 16 MiB, times the section's scale where
/// patches ran out of room before.
fn reserve_for(name: &[u8], hot: u64, section: u64, scale: u64) -> u64 {
    let share = if name == b".text" { section / 16 } else { section / 8 };
    (hot + (64 << 10) + share.clamp(256 << 10, 16 << 20) * scale).next_multiple_of(4096)
}

#[inline(always)]
fn tail_shift(prefix: u64, end: u64, alignment: u64) -> u64 {
    (end - prefix).next_multiple_of(alignment)
}

#[inline(always)]
fn shift_offset(offset: &mut u64, prefix: u64, shift: u64) {
    if *offset >= prefix {
        *offset += shift;
    }
}

/// Give each reservable output section a tail reserve sized from the
/// slotted objects' contributions to it. Runs after every synthetic table
/// is appended and before the sections get addresses.
pub fn reserve(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    prepared: &mut Prepared<'_>,
    slotted: &FxHashSet<String>,
    scales: &[(Vec<u8>, u32)],
) {
    // Over every placement of a large link's millions: in parallel.
    use rayon::prelude::*;
    let outputs = prepared.outsecs.len();
    // Per output: the slotted objects' initialized slots, and the largest
    // uninitialized contribution of any object. A first edit of an archive
    // member moves one without a public definition (a static array) into
    // the reserve: it must fit there.
    let (hot, largest) = par
        .iter(objects)
        .zip(&prepared.placements)
        .fold(
            || (vec![0u64; outputs], vec![0u64; outputs]),
            |(mut hot, mut largest), (object, placements)| {
                let slotted = slotted.contains(&object.name);
                for (section, placement) in placements.iter().enumerate() {
                    if placement.dropped() || placement.folded {
                        continue;
                    }
                    let header = &object.sections[section];
                    let out = placement.out.index();
                    if header.characteristics & bald_coff_types::IMAGE_SCN_CNT_UNINITIALIZED_DATA == 0 {
                        if slotted {
                            hot[out] += bald_pe_write_plan::incremental_slot(object, section);
                        }
                    } else {
                        largest[out] = largest[out].max(u64::from(header.size_of_raw_data.max(header.virtual_size)));
                    }
                }
                (hot, largest)
            },
        )
        .reduce(
            || (vec![0u64; outputs], vec![0u64; outputs]),
            |(mut sum, mut most), (part, large)| {
                sum.iter_mut().zip(part).for_each(|(sum, part)| *sum += part);
                most.iter_mut().zip(large).for_each(|(most, large)| *most = (*most).max(large));
                (sum, most)
            },
        );
    // Keep the complete reserve application in one block, so the proof
    // can run it against small placement and alias tables.
    include!("translate.rs");
}

#[cfg(kani)]
mod proofs;
