use bald_coff::CoffObject;
use bald_coff_types::SymbolId;
use bald_pe_comdat::Comdat;
use bald_pe_icf_types::folds::Folds;
use bald_pe_write_types::InputSectionRef;
use bald_relink_reuse::{Key, Session};
use rustc_hash::FxHashSet;
pub fn key<const CONTENTS: bool>(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    roles: &[Vec<Option<Comdat>>],
    kept: &[Vec<bool>],
    unique: Option<&[Vec<bool>]>,
    policy: &[u8],
) -> [u8; 16] {
    let mut key = Key::default();
    key.bytes(if CONTENTS { b"pe-section-plan" } else { b"pe-gc-mask-v2" });
    key.bytes(policy);
    key.word(u64::from(CONTENTS));
    key.word(u64::from(unique.is_some()));
    key.word(objects.len() as u64);
    let mut referenced_names = FxHashSet::default();
    let mut referenced: Vec<Vec<bool>> = Vec::new();
    if CONTENTS {
        referenced = objects.iter().map(|object| vec![false; object.symbols.len()]).collect();
        for (oi, object) in objects.iter().enumerate() {
            // ICF follows weak names, through others, to a definition.
            referenced_names.extend((0..object.symbols.len()).filter_map(|index| {
                let fallback = object.weak_fallback_index(SymbolId::from_usize_unchecked(index))?;
                Some(object.symbol_name(&object.symbols.get(fallback.index())?))
            }));
            for si in 0..object.sections.len() {
                if !kept[oi][si]
                    || unique.is_some_and(|mask| mask[oi][si])
                    || !bald_pe_icf_candidates::eligible(object, si, &roles[oi][si])
                {
                    continue;
                }
                for relocation in object.relocs(si) {
                    let index = relocation.symbol.index();
                    if let Some(symbol) = object.symbols.get(index) {
                        referenced[oi][index] = true;
                        referenced_names.insert(object.symbol_name(&symbol));
                        if let Some(fallback) = object.weak_fallback_index(relocation.symbol)
                            && let Some(mark) = referenced[oi].get_mut(fallback.index())
                        {
                            *mark = true;
                        }
                    }
                }
            }
        }
    }
    // Each object's part is hashed on its own, in parallel: in one pass
    // the key took 11 ms of a 57 ms MinGW ripgrep debug link, more than
    // the collection it saves.
    let object_key = |oi: usize| {
        let object = &objects[oi];
        let mut key = Key::with_capacity(object.symbols.len() * 48 + object.sections.len() * 64);
        // Inline short GC names to avoid hashing every symbol separately.
        let name_field = |key: &mut Key, name: &[u8]| {
            if CONTENTS {
                key.bytes(name);
            } else {
                key.compact_bytes(name);
            }
        };
        let mask = |mask: &[bool]| mask.iter().map(|&bit| u8::from(bit)).collect::<Vec<u8>>();
        key.bytes(&mask(&kept[oi]));
        if let Some(unique) = unique {
            key.bytes(&mask(&unique[oi]));
        }
        key.bytes(object.name.as_bytes());
        key.word(object.header.machine as u64);
        key.word(object.header.characteristics as u64);
        key.word(object.symbols.len() as u64);
        for (index, symbol) in object.symbols.iter().enumerate() {
            name_field(&mut key, object.symbol_name(&symbol));
            key.word(symbol.section_number as u64);
            key.word(u64::from(symbol.storage_class));
            // GC resolves whole sections. ICF additionally consumes the
            // referenced symbol offsets and absolute weak fallback values.
            let reads_value =
                CONTENTS && (referenced[oi][index] || referenced_names.contains(object.symbol_name(&symbol)));
            key.word(if reads_value {
                u64::from(symbol.value)
            } else if !CONTENTS && matches!(symbol.section_number, 0 | -1) {
                u64::from(symbol.value != 0)
            } else {
                0
            });
            let id = SymbolId::from_usize_unchecked(index);
            let fallback = object.weak_fallback_index(id);
            key.optional(fallback.map(|id| id.index() as u64));
            if fallback.is_some() {
                key.word(u64::from(object.weak_search(id).unwrap_or(0)));
            }
        }
        key.word(object.sections.len() as u64);
        for (index, section) in object.sections.iter().enumerate() {
            name_field(&mut key, object.section_name(section));

            key.word(u64::from(object.is_droppable_section(index)));
            key.word(u64::from(object.is_kept_dwarf(index)));
            match &roles[oi][index] {
                None => key.word(0),
                Some(Comdat::Discarded) => key.word(1),
                Some(Comdat::Leader { key: name, selection }) => {
                    key.word(2);
                    name_field(&mut key, name.name(object));
                    key.word(u64::from(selection.wire()));
                }
                Some(role @ (Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent })) => {
                    key.word(if matches!(role, Comdat::LocalOnlyAssociative { .. }) { 6 } else { 3 });
                    key.word(parent.index() as u64);
                }
                Some(Comdat::Unique) => key.word(4),
                Some(Comdat::ThunkUnwind) => key.word(7),
                Some(Comdat::LocalOnly { key: name }) => {
                    key.word(5);
                    name_field(&mut key, name.name(object));
                }
            }
            let candidate = CONTENTS
                && kept[oi][index]
                && unique.is_none_or(|mask| !mask[oi][index])
                && bald_pe_icf_candidates::eligible(object, index, &roles[oi][index]);
            if CONTENTS {
                key.word(u64::from(candidate));
            }
            if candidate {
                key.word(u64::from(section.characteristics));
                key.word(u64::from(section.virtual_size));
                key.word(u64::from(section.size_of_raw_data));
                key.bytes(object.section_data(section));
                key.word(object.relocs(index).len() as u64);
                for relocation in object.relocs(index) {
                    key.word(u64::from(relocation.virtual_address));
                    key.word(u64::from(relocation.rtype));
                    key.word(relocation.symbol.index() as u64);
                }
            } else if !CONTENTS {
                // Reachability follows every relocation's symbol, without
                // reading field bytes, offsets or relocation encoding kinds.
                key.word(object.relocs(index).len() as u64);
                for relocation in object.relocs(index) {
                    key.word(relocation.symbol.index() as u64);
                }
            }
        }
        for (directive, argument) in object.directives() {
            key.bytes(directive);
            key.word(u64::from(argument.is_some()));
            if let Some(argument) = argument {
                key.bytes(argument);
            }
        }
        key.finish()
    };
    let parts: Vec<[u8; 16]> = {
        use rayon::prelude::*;
        par.into_iter(0..objects.len()).map(object_key).collect()
    };
    key.bytes(parts.as_flattened());
    key.finish()
}
pub fn load_masks(session: &Session, key: [u8; 16], objects: &[CoffObject<'_>]) -> Option<Vec<Vec<bool>>> {
    let bytes = session.probe_plan(bald_relink_reuse::PlanPhase::Gc, key)?;
    let masks = unpack(&bytes, objects.iter().map(|o| o.sections.len()))?;
    session.accept_plan(bald_relink_reuse::PlanPhase::Gc, key, bytes);
    Some(masks)
}
pub fn record_masks(session: &Session, key: [u8; 16], kept: &[Vec<bool>]) {
    session.record_owned(key, pack(kept));
}

// The key includes the ordered section counts. Each object starts on a
// byte boundary, low bits first, with zero padding in its final byte.
fn pack(kept: &[Vec<bool>]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(kept.iter().map(|row| row.len().div_ceil(8)).sum());
    for row in kept {
        for bits in row.chunks(8) {
            bytes.push(bits.iter().rev().fold(0, |byte, &bit| byte << 1 | u8::from(bit)));
        }
    }
    bytes
}
fn unpack(mut bytes: &[u8], lengths: impl Iterator<Item = usize>) -> Option<Vec<Vec<bool>>> {
    let mut rows = Vec::with_capacity(lengths.size_hint().0);
    for len in lengths {
        let (row, rest) = bytes.split_at_checked(len.div_ceil(8))?;
        if !len.is_multiple_of(8) && row.last()? >> (len % 8) != 0 {
            return None;
        }
        rows.push((0..len).map(|i| row[i / 8] & (1 << (i % 8)) != 0).collect());
        bytes = rest;
    }
    bytes.is_empty().then_some(rows)
}

pub fn folds(
    session: Option<&Session>,
    key: [u8; 16],
    objects: &[CoffObject<'_>],
    build: impl FnOnce() -> Folds,
) -> Folds {
    if session.is_none() {
        return build();
    }
    Folds::new(bald_icf_partition::folds::reuse(
        session,
        key,
        |object, section| objects.get(object).is_some_and(|o| section < o.sections.len()),
        InputSectionRef::from_indices_unchecked,
        |id| [id.object().index(), id.section().index()],
        || build().into_rows(),
    ))
}

#[test]
fn packed_masks_follow_current_object_boundaries() {
    let rows = vec![vec![], vec![true; 8], vec![true, false, true], vec![false; 9]];
    let lengths = || rows.iter().map(Vec::len);
    let bytes = pack(&rows);
    assert_eq!(bytes, [255, 5, 0, 0]);
    assert_eq!(unpack(&bytes, lengths()), Some(rows.clone()));
    assert!(unpack(&bytes[..3], lengths()).is_none());
    assert!(unpack(&[255, 5, 0, 0, 0], lengths()).is_none());
    assert!(unpack(&[255, 13, 0, 0], lengths()).is_none());
}
