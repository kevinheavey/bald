//! Whether a COMDAT copy a re-placing PE patch keeps for another object's
//! is that object's copy (`bald_pe_incr_pull::provide::stand_ins`).
use bald_coff::CoffObject;
use bald_coff_types::Symbol;
use bald_pe_incr_model::slots::Slots;
use bald_pe_incr_state::state::{State, name_key};
use rustc_hash::{FxHashMap, FxHashSet};

/// Whether the image's copy of `key` is `object`'s, which its `symbol`
/// defines, relocated where the image has it: the same bytes, and each relocation field
/// naming what the object's names resolve to. A relocation to anything
/// but a name or the copy itself cannot be told, and counts as different.
/// `slots` keeps those of the old owners for the next copy.
pub fn same_copy<'a>(
    (state, slots): (&'a State, &mut FxHashMap<usize, Slots<'a>>),
    output: &[u8],
    object: &CoffObject<'_>,
    symbol: &Symbol,
    key: u128,
) -> bool {
    use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL};
    use bald_pe_incr_model::Resolved;
    let Some(si) = (symbol.section_number as usize).checked_sub(1) else { return false };
    let Some(header) = object.sections.get(si) else { return false };
    let Some(Resolved::Defined { rva, .. }) = state.resolve_key(key) else { return false };
    let Some(start) = rva.checked_sub(u64::from(symbol.value)) else { return false };
    let size = u64::from(header.size_of_raw_data);
    // The image's copy: the section the old owner laid out there, as long.
    let slot = state.owner_of(start).and_then(|owner| {
        let detail = state.objects[owner].detail.as_ref()?;
        let slots = slots.entry(owner).or_insert_with(|| state.slots(detail));
        slots.at(start).filter(|s| state.outputs[s.out as usize].rva + s.off == start)
    });
    if slot.is_none_or(|slot| slot.len != size) {
        return false;
    }
    if header.characteristics & bald_coff_types::IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0 {
        return true;
    }
    let Some(at) = state.file_offset(start, size) else { return false };
    let Some(image) = output.get(at..at + size as usize) else { return false };
    let mut bytes = object.section_data(header).to_vec();
    if bytes.len() as u64 != size {
        return false;
    }
    let mut bases = Vec::new();
    for r in object.relocs(si) {
        let Some(target) = object.symbols.get(r.symbol.index()) else { return false };
        let (absolute, target_rva) = if target.section_number as usize == si + 1 {
            (false, start + u64::from(target.value))
        } else if matches!(target.storage_class, IMAGE_SYM_CLASS_EXTERNAL | IMAGE_SYM_CLASS_WEAK_EXTERNAL) {
            match state.resolve(object.symbol_name(&target)) {
                Some(Resolved::Defined { rva, .. } | Resolved::Address(rva)) => (false, rva),
                Some(Resolved::Absolute(value)) => (true, value),
                Some(Resolved::Gone) | None => return false,
            }
        } else {
            return false;
        };
        // i386's SECTION and SECREL share AMD64's numbers.
        if bald_pe_write_reloc::section_relative(state.machine, r.rtype) {
            return false;
        }
        let input = bald_pe_reloc_field::RelocInput {
            target_absolute: absolute,
            machine: state.machine,
            field: r.virtual_address as usize,
            rtype: r.rtype,
            target_rva,
            target_section_offset: None,
            target_section_number: None,
            site_rva: start + u64::from(r.virtual_address),
            image_base: state.image_base,
        };
        if bald_pe_write_reloc::apply_reloc(&mut bytes, &input, &mut bases).is_err() {
            return false;
        }
    }
    bytes == image
}

/// Whether `symbol` of `object` defines a string literal (`??_C@`, not
/// code): its name spells its contents, so every copy of it is the same.
pub fn literal(object: &CoffObject<'_>, symbol: &Symbol) -> bool {
    symbol.section_number > 0
        && symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
        && object.symbol_name(symbol).starts_with(b"??_C@")
        && object
            .sections
            .get(symbol.section_number as usize - 1)
            .is_some_and(|section| section.characteristics & bald_coff_types::IMAGE_SCN_CNT_CODE == 0)
}

/// Those of `keys` that `object` defines as COMDATs which bring no other data.
pub fn alone(object: &CoffObject<'_>, keys: &FxHashSet<u128>) -> FxHashSet<u128> {
    let Ok(roles) = bald_pe_comdat::comdat_info(object) else { return FxHashSet::default() };
    let bring = bald_pe_comdat::bring_data(object, &roles);
    let mut firsts = FxHashMap::default();
    for (role, bring) in roles.iter().zip(bring) {
        if let Some(bald_pe_comdat::Comdat::Leader { key: name, .. }) = role {
            let key = name_key(name.name(object));
            if keys.contains(&key) {
                firsts.entry(key).or_insert(!bring);
            }
        }
    }
    firsts.into_iter().filter_map(|(key, alone)| alone.then_some(key)).collect()
}
