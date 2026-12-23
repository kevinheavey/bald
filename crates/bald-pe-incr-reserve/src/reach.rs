//! Whether an incremental layout could take targets out of reach.
use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_BRANCH14, IMAGE_REL_ARM64_BRANCH19, IMAGE_REL_ARM64_REL21,
};
use bald_incremental_slots::LARGE_PE_SLOT;
use rayon::iter::ParallelIterator as _;
use rustc_hash::FxHashSet;

/// Slots and reserves of small sections stay within half of the 1 MiB reach
/// while the inputs are no larger than this.
const SMALL: u64 = 8 << 10;

/// An image this large before its sections' tail reserves may pass the 2 GiB
/// a relative reference reaches with them.
const LARGE: u64 = 0x7000_0000;

/// Growth slots, and a slotted object's share of the tail reserves, take up
/// to seven times the room of all but the tiniest sections: smaller inputs
/// stay below `LARGE`.
const MEASURED: u64 = LARGE / 7;

/// Whether an incremental layout of `objects` comes near the 2 GiB reach, or
/// they hold references that growth slots and the reserves at the sections'
/// ends may take past a shorter one, which no thunk extends: an `adr` or a
/// literal load of another section, or a short branch to one from a section
/// too large for a thunk past its end. Compiled code takes such an address in
/// two instructions; only assembly has these.
pub fn short(par: &bald_par::Par, objects: &[CoffObject<'_>], slotted: &FxHashSet<String>) -> bool {
    let bytes = |object: &CoffObject<'_>| {
        object.sections.iter().map(|section| u64::from(section.contribution_size())).sum::<u64>()
    };
    match objects.iter().map(bytes).sum::<u64>() {
        ..=SMALL => return false,
        MEASURED.. if par.iter(objects).map(|object| reserved(object, slotted)).sum::<u64>() >= LARGE => return true,
        _ => {}
    }
    par.iter(objects).filter(|object| object.header.machine == IMAGE_FILE_MACHINE_ARM64).any(|object| {
        object.sections.iter().enumerate().any(|(index, header)| {
            object.relocs(index).any(|relocation| {
                let literal = || {
                    let at = relocation.virtual_address as usize;
                    let bytes = object.section_data(header).get(at..).and_then(|bytes| bytes.first_chunk::<4>());
                    bytes.is_some_and(|&bytes| u32::from_le_bytes(bytes) & 0x3b00_0000 == 0x1800_0000)
                };
                // Half the reach leaves room for the island's other thunks.
                let far_from_end =
                    |reach: u32| header.size_of_raw_data.saturating_sub(relocation.virtual_address) >= reach / 2;
                let short = match relocation.rtype {
                    IMAGE_REL_ARM64_REL21 => true,
                    IMAGE_REL_ARM64_BRANCH19 => far_from_end(1 << 20) || literal(),
                    IMAGE_REL_ARM64_BRANCH14 => far_from_end(1 << 15),
                    _ => false,
                };
                short
                    && object
                        .symbols
                        .get(relocation.symbol.index())
                        .is_none_or(|symbol| usize::try_from(symbol.section_number).ok() != Some(index + 1))
            })
        })
    })
}

/// The image an incremental layout gives `object`, with its share of the tail
/// reserves. Debug sections come last, where nothing refers to them relatively.
fn reserved(object: &CoffObject<'_>, slotted: &FxHashSet<String>) -> u64 {
    let slotted = slotted.contains(&object.name);
    let sections = object.sections.iter().enumerate();
    sections
        .filter(|(_, section)| section.characteristics & bald_coff_types::IMAGE_SCN_MEM_DISCARDABLE == 0)
        .map(|(index, section)| {
            if !slotted {
                return bald_pe_write_plan::cold_slot(object, index);
            }
            let slot = bald_pe_write_plan::incremental_slot(object, index);
            let uninitialized = section.characteristics & bald_coff_types::IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0;
            let moves = !uninitialized && u64::from(section.size_of_raw_data) < LARGE_PE_SLOT;
            if moves { 2 * slot } else { slot }
        })
        .sum()
}

#[cfg(test)]
mod tests {
    /// Sections of 64 KiB that share their bytes: an object of 700 MB of
    /// functions, of which growth slots and tail reserves make 3 GB, had
    /// relative references past the 2 GiB they reach.
    #[test]
    #[expect(clippy::disallowed_methods, reason = "test entry point for the size estimate")]
    fn slots_and_reserves_count_towards_the_reach() {
        let object = |count: u16| {
            let raw = 20 + u32::from(count) * 40;
            let mut file = [bald_coff_types::IMAGE_FILE_MACHINE_AMD64.to_le_bytes(), count.to_le_bytes()].concat();
            file.resize(20, 0);
            for _ in 0..count {
                file.extend(b".text\0\0\0");
                for field in [0u32, 0, 1 << 16, raw, 0, 0, 0, 0x6050_0020] {
                    file.extend(field.to_le_bytes());
                }
            }
            file.resize(file.len() + (1 << 16), 0x90);
            file
        };
        let short = |count, slotted: &[&str]| {
            let file = object(count);
            let object = bald_coff::CoffObject::parse("a.obj", &file).unwrap();
            let slotted = slotted.iter().map(|&name| name.to_owned()).collect();
            bald_par::Par::enter(|par| super::short(par, &[object], &slotted))
        };
        assert!(short(11200, &["a.obj"]));
        assert!(!short(11200, &[]));
        assert!(!short(1600, &["a.obj"]));
    }
}
