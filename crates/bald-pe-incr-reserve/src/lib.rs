//! Tail reserves: room at the end of the output sections hot objects
//! contribute to, where a patch places what no longer fits in its slot.
use bald_coff::CoffObject;
use bald_pe_write_prepare::Prepared;
use rustc_hash::FxHashSet;

pub mod reach;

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
/// patches ran out of room before. With `small`, a section smaller than
/// those amounts gets its own size instead, but at least 16 KiB, and the hot
/// objects a quarter of theirs, but enough for their largest slot, `peak`:
/// nothing takes this room out of an image again, and a 40 KiB program
/// became 2 MB.
fn reserve_for(name: &[u8], (hot, peak): (u64, u64), section: u64, scale: u64, small: bool) -> u64 {
    let hot = if small { hot.min((hot / 4).max(peak + peak / 8) * scale) } else { hot };
    let share = if name == b".text" { section / 16 } else { section / 8 };
    let least = |usual: u64| if small { section.clamp(16 << 10, usual) } else { usual };
    (hot + least(64 << 10) + share.clamp(least(256 << 10), 16 << 20) * scale).next_multiple_of(4096)
}

#[test]
fn small_sections_get_little_room_only_if_asked() {
    assert_eq!(reserve_for(b".data", (0, 0), 100, 1, false), 320 << 10);
    assert_eq!(reserve_for(b".data", (0, 0), 100, 1, true), 32 << 10);
    assert_eq!(reserve_for(b".data", (0, 0), 100, 4, true), 80 << 10);
    for name in [b".text".as_slice(), b".data"] {
        assert_eq!(reserve_for(name, (9, 9), 9 << 20, 2, false), reserve_for(name, (9, 9), 9 << 20, 2, true));
    }
    // Room for all hot objects to move, for a quarter of them, and for the largest.
    let hot = |sizes, scale, small| {
        reserve_for(b".text", sizes, 0, scale, small) - reserve_for(b".text", (0, 0), 0, scale, small)
    };
    assert_eq!(hot((64 << 20, 1 << 20), 1, false), 64 << 20);
    assert_eq!(hot((64 << 20, 1 << 20), 1, true), 16 << 20);
    assert_eq!(hot((64 << 20, 1 << 20), 8, true), 64 << 20);
    assert_eq!(hot((64 << 20, 32 << 20), 1, true), 36 << 20);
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
    small: bool,
) {
    // Over every placement of a large link's millions: in parallel.
    use rayon::prelude::*;
    let outputs = prepared.outsecs.len();
    // Per output: the slotted objects' initialized slots and the largest, and the largest
    // uninitialized contribution of any object. A first edit of an archive
    // member moves one without a public definition (a static array) into
    // the reserve: it must fit there.
    let (hot, largest) = par
        .iter(objects)
        .zip(&prepared.placements)
        .fold(
            || (vec![(0u64, 0u64); outputs], vec![0u64; outputs]),
            |(mut hot, mut largest), (object, placements)| {
                let slotted = slotted.contains(&object.name);
                for (section, placement) in placements.iter().enumerate() {
                    if placement.dropped() || placement.folded {
                        continue;
                    }
                    let header = &object.sections[section];
                    let out = placement.out.index();
                    if header.characteristics & bald_coff_types::IMAGE_SCN_CNT_UNINITIALIZED_DATA == 0 {
                        // A large contribution grows in place only.
                        if slotted && u64::from(header.size_of_raw_data) < bald_incremental_slots::LARGE_PE_SLOT {
                            let slot = bald_pe_write_plan::incremental_slot(object, section);
                            hot[out] = (hot[out].0 + slot, hot[out].1.max(slot));
                        }
                    } else {
                        largest[out] = largest[out].max(u64::from(header.size_of_raw_data.max(header.virtual_size)));
                    }
                }
                (hot, largest)
            },
        )
        .reduce(
            || (vec![(0u64, 0u64); outputs], vec![0u64; outputs]),
            |(mut sum, mut most), (part, large)| {
                sum.iter_mut().zip(part).for_each(|(sum, part)| *sum = (sum.0 + part.0, sum.1.max(part.1)));
                most.iter_mut().zip(large).for_each(|(most, large)| *most = (*most).max(large));
                (sum, most)
            },
        );
    {
        prepared.reserves = vec![(0, 0); prepared.outsecs.len()];
        let common_output = prepared.common_out.map(|id| prepared.canonical(id).index());
        for (index, outsec) in prepared.outsecs.iter_mut().enumerate() {
            // Every reservable section gets room: a new section may need it.
            // Uninitialized data reserves address space only.
            if !RESERVED.contains(&outsec.name.as_slice())
                || (outsec.size == 0
                    && prepared.out_index.get(outsec.name.as_slice()).is_some_and(|id| id.index() != index))
            {
                continue;
            }
            let prefix = outsec.raw_size();
            let virtual_tail = prefix < outsec.size && (outsec.has_raw || outsec.name != b".bss");
            let alignment = outsec.align.max(1);
            let start = if virtual_tail { prefix } else { outsec.size }.next_multiple_of(alignment);
            let scale = scales.iter().find(|(name, _)| *name == outsec.name).map_or(1, |&(_, scale)| u64::from(scale));
            // Room for the largest uninitialized contribution to move with its
            // growth (`place`'s for a large section), up to 16 MiB of file.
            let uninitialized = match largest[index] {
                0 => 0,
                size => (size + (size / 16).max(4096)).min(16 << 20),
            };
            let len = (reserve_for(&outsec.name, hot[index], outsec.size, scale, small) + uninitialized)
                .next_multiple_of(4096);
            prepared.reserves[index] = (start, len);
            if virtual_tail {
                let shift = tail_shift(prefix, start + len, alignment);
                outsec.size += shift;
                outsec.initialized_size = Some(start + len);
                par.iter_mut(&mut prepared.placements).zip(objects).for_each(|(placements, object)| {
                    for (section, placement) in placements.iter_mut().enumerate() {
                        if !placement.dropped()
                            && placement.out.index() == index
                            && placement.off >= prefix
                            && !bald_pe_section_plan::zeros::stays(object, section)
                        {
                            shift_offset(&mut placement.off, prefix, shift);
                        }
                    }
                });
                if common_output == Some(index) {
                    for offset in prepared.common_place.values_mut() {
                        shift_offset(offset, prefix, shift);
                    }
                    for (offset, _) in &mut prepared.common_spans {
                        shift_offset(offset, prefix, shift);
                    }
                }
                for merged in prepared.merged.iter_mut().flatten() {
                    if merged.target.index() == index {
                        shift_offset(&mut merged.offset, prefix, shift);
                    }
                }
            } else {
                outsec.size = start + len;
                if outsec.has_raw {
                    outsec.initialized_size = None;
                }
            }
        }
    };
}
