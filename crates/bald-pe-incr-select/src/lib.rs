pub mod discards;
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SCN_LNK_INFO, IMAGE_SCN_LNK_REMOVE};
use bald_pe_comdat::Comdat;
use bald_pe_incr_model::SectionState;
use bald_pe_incr_state::state::{State, name_key};
use rustc_hash::FxHashMap;

fn skipped(object: &CoffObject<'_>, si: usize) -> bool {
    let name = object.section_name_at(si);
    object.is_droppable_section(si)
        || bald_coff_types::section_family::is_codeview(name)
        || name == b".drectve"
        || name.starts_with(b".llvm")
        // Guard metadata becomes the image's guard tables.
        || [b".gfids$".as_slice(), b".giats$", b".gljmp$", b".gehcont$"]
            .iter()
            .any(|prefix| name.starts_with(prefix))
}

/// Whether the section at `si` goes in this link: `Some(true)` placed,
/// `Some(false)` a COMDAT another object provides, `None` not linked.
/// `born`: the object is a codegen unit a rebuilt crate gained, whose names
/// moved to it from units that changed or left (it has no previous sections).
#[expect(clippy::too_many_arguments, reason = "the parallel-work token beside the patch's facts")]
pub fn selection(
    par: &bald_par::Par,
    (object, born): (&CoffObject<'_>, bool),
    roles: &[Option<Comdat>],
    keys: &[Vec<u8>],
    old: &FxHashMap<&[u8], &SectionState>,
    own: &rustc_hash::FxHashSet<u128>,
    state: &State,
    leader_keys: Option<&[u128]>,
) -> Result<Vec<Option<bool>>, bald_relink_reason::Decline> {
    let n = object.sections.len();
    // An LLD link leaves out a section that is only a comment, with the
    // symbols in it; the parser keeps it, for GNU links.
    let comment = |c: u32| c & (IMAGE_SCN_LNK_INFO | IMAGE_SCN_LNK_REMOVE) == IMAGE_SCN_LNK_INFO;
    if (0..n).any(|si| comment(object.sections[si].characteristics) && !object.is_droppable_section(si)) {
        return Err(format!("{} has a section of comments", object.name).into());
    }
    // A leader's name key, from `leader_keys` when the caller hashed them.
    let leader_key = |si: usize, key: bald_pe_comdat::Key| {
        leader_keys.and_then(|keys| keys.get(si).copied()).unwrap_or_else(|| name_key(key.name(object)))
    };
    // Whether the full link kept the name as an ANY COMDAT (`State::any_comdats`).
    let was_any = |key: u128| {
        state
            .names
            .search(key)
            .is_ok_and(|at| state.any_comdats.get(at / 64).is_some_and(|word| word >> (at % 64) & 1 == 1))
    };
    // Moving a name out of or into an archive member can change the order a
    // full link pulls members in, and with it which COMDAT copy it keeps.
    let loose = state.in_patch.iter().all(|&index| !state.objects[index].is_member());
    let first = |si: usize| -> Result<Option<bool>, String> {
        if skipped(object, si) {
            return Ok(None);
        }
        // Becoming a unique COMDAT changes duplicate policy. Revalidate even
        // if the definition's canonical entry is now a thunk to a moved body.
        // A new rustc unit's unique function moved from another unit,
        // where it was unique too: rustc makes only unique and ANY COMDATs,
        // and the name was no ANY one. So is a name this patch moved here
        // from an object that gave it up (`State::moved`), among loose
        // objects: no ANY COMDAT, its one definition stays unique.
        if let Some(Comdat::Leader { key, selection }) = roles[si]
            && selection == bald_pe_comdat::LeaderMode::NO_DUPLICATES
            && !old.contains_key(keys[si].as_slice())
            && own.contains(&leader_key(si, key))
            && !((born || (loose && state.moved.contains_key(&leader_key(si, key)))) && !was_any(leader_key(si, key)))
        {
            return Err(format!("{} changes a shared COMDAT's selection policy", object.name));
        }
        Ok(match roles[si] {
            Some(Comdat::Discarded | Comdat::Associative { .. } | Comdat::LocalOnlyAssociative { .. }) => None,
            // A COMDAT stays its object's if it was before, under its own
            // name or as a plain definition rustc has since made one.
            Some(Comdat::Leader { key, .. }) => Some(
                old.contains_key(keys[si].as_slice()) || {
                    let k = leader_key(si, key);
                    state.resolve_key(k).is_none() || own.contains(&k)
                },
            ),
            _ => Some(true),
        })
    };
    // Each section's choice is its own; a Debug object has tens of
    // thousands of COMDATs to look up.
    let mut keep: Vec<Option<bool>> = if n < 1024 {
        (0..n).map(first).collect::<Result<_, _>>()?
    } else {
        use rayon::prelude::*;
        par.into_iter(0..n).map(first).collect::<Result<_, _>>()?
    };
    for _ in 0..n {
        let mut progress = false;
        for si in 0..n {
            if let Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent }) = roles[si]
                && keep[si].is_none()
                && !skipped(object, si)
                && let Some(parent) = keep[parent.index()]
            {
                keep[si] = Some(parent);
                progress = true;
            }
        }
        if !progress {
            break;
        }
    }
    Ok(keep)
}

/// Whether the COMDAT section `si` the object discards, relocated as if it
/// lay where the image's copy of its leader does (the leader at `rva`, and
/// `leader_value` into the section), is the bytes the image holds there:
/// the same code or data, referring to the same places. AMD64 only, and
/// only for references the image already resolves: to the section itself
/// and to names the image defines.
pub fn same_copy<'i>(
    state: &State,
    object: &CoffObject<'_>,
    si: usize,
    (rva, leader_value): (u64, u32),
    image: &dyn Fn(usize, usize) -> Option<std::borrow::Cow<'i, [u8]>>,
) -> bool {
    use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_SYM_CLASS_STATIC};
    if object.header.machine != IMAGE_FILE_MACHINE_AMD64 || state.machine != IMAGE_FILE_MACHINE_AMD64 {
        return false;
    }
    let header = &object.sections[si];
    if header.characteristics & bald_coff_types::IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0 {
        return false;
    }
    let Some(start) = rva.checked_sub(u64::from(leader_value)) else { return false };
    let mut bytes = object.section_data(header).to_vec();
    if bytes.len() != header.size_of_raw_data as usize {
        return false;
    }
    for reloc in object.relocs(si) {
        let Some(target) = object.symbols.get(reloc.symbol.index()) else { return false };
        let at = reloc.virtual_address as usize;
        let address = if target.section_number == si as i32 + 1 {
            start + u64::from(target.value)
        } else if target.storage_class == IMAGE_SYM_CLASS_STATIC {
            return false;
        } else {
            // A name the object defines elsewhere resolves where the image
            // has it: the definition stays there, or a patch leaves a jump
            // there to its new place. The image's copy refers to that address.
            match state.resolve(object.symbol_name(&target)) {
                Some(
                    bald_pe_incr_model::Resolved::Defined { rva, .. } | bald_pe_incr_model::Resolved::Address(rva),
                ) => rva,
                _ => return false,
            }
        };
        let relocated = match reloc.rtype {
            // ADDR64: the address, at the image base.
            1 => bytes.get(at..at + 8).map(|b| {
                let addend = u64::from_le_bytes(b.try_into().unwrap());
                (address + state.image_base).wrapping_add(addend).to_le_bytes().to_vec()
            }),
            // ADDR32NB: the RVA.
            3 => bytes.get(at..at + 4).map(|b| {
                let addend = u32::from_le_bytes(b.try_into().unwrap());
                (address as u32).wrapping_add(addend).to_le_bytes().to_vec()
            }),
            // REL32 to REL32_5: from the end of the field, plus that many bytes.
            kind @ 4..=9 => bytes.get(at..at + 4).map(|b| {
                let addend = u32::from_le_bytes(b.try_into().unwrap());
                let from = start + at as u64 + 4 + u64::from(kind - 4);
                (address.wrapping_sub(from) as u32).wrapping_add(addend).to_le_bytes().to_vec()
            }),
            _ => None,
        };
        let Some(relocated) = relocated else { return false };
        bytes[at..at + relocated.len()].copy_from_slice(&relocated);
    }
    // The output that holds the image's copy, and the copy's file offset.
    let end = start + bytes.len() as u64;
    let Some(output) = state.outputs.iter().find(|o| o.rva != 0 && o.rva <= start && end <= o.rva + o.raw) else {
        return false;
    };
    let Ok(at) = usize::try_from(output.file_off + (start - output.rva)) else { return false };
    image(at, bytes.len()).is_some_and(|held| *held == *bytes)
}
