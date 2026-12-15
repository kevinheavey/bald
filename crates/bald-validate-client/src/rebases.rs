//! The ordinary field checker proves each unbiased pointer from its
//! original input. Here require exactly one matching loader adjustment.
use bald_validate_elf::{Elf, ReadError, dynamic::Tables};
use bald_validate_pie::{Mode, Rebases};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn check(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    view: &mut Tables<'_>,
    address: impl Fn(usize, usize) -> Option<u64>,
    mode: Mode,
    client: &crate::Client<'_>,
    folded: &BTreeSet<(usize, usize)>,
) -> Result<(usize, usize, usize, bool), ReadError> {
    if image.kind != elf::ET_DYN {
        if mode == Mode::Relr || view.section(b".relr.dyn").is_some() {
            return Err("unexpected packed relocations in fixed executable".into());
        }
        return Ok((0, 0, client.indirect.dyn_tail, false));
    }
    let mut cells = BTreeMap::new();
    let mut pointers = Rebases::new(mode);
    for (file, obj) in objects.iter().enumerate() {
        for r in obj.relas.iter().filter(|r| r.kind == elf::R_X86_64_64) {
            let Some(base) = address(file, r.section) else { continue };
            let source = obj.sections.get(r.section).ok_or("missing client relocation source")?;
            // Each proved fold class has one loader write per pointer.
            // The ordinary field check still visits every member.
            let probe = source.name == b".note.stapsdt" && source.kind == elf::SHT_NOTE && source.flags == 0;
            if probe || folded.contains(&(file, r.section)) || client.indirect.relocated((file, r.symbol)) {
                continue;
            }
            let published = client.published_pointers.get(&(file, r.section, r.offset)).map(|(row, _)| row);
            if let Some(&row) = client.imported_pointers.get(&(file, r.symbol)).or(published) {
                let name = source
                    .name
                    .strip_prefix(b".data.rel.local.DW.ref.")
                    .or_else(|| source.name.strip_prefix(b".data.DW.ref."));
                if name.is_some_and(|n| n != obj.symbols[r.symbol].name || source.data != [0; 8] || r.addend != 0) {
                    return Err("invalid imported DW.ref cell".into());
                }
                let place = base.checked_add(r.offset).ok_or("imported pointer address overflow")?;
                if !place.is_multiple_of(8)
                    || r.offset.checked_add(8).is_none_or(|end| end > source.size)
                    || cells.insert(place, (row, r.addend)).is_some()
                {
                    return Err("invalid or duplicate imported pointer".into());
                }
            } else {
                pointers.insert(source, base, r, image)?;
            }
        }
    }
    bald_validate_pie::weak::local_rebases(objects, image, address, &client.local, client.lld, &mut pointers)?;
    let (relatives, packed) = pointers.check_client(view)?;
    let rows = view.section(b".rela.dyn").map_or(&[][..], |s| s.data.as_chunks::<24>().0);
    let trailing = cells.len() + client.indirect.dyn_tail;
    let mixed = bald_validate_dispatch::pointers(rows, cells, client.indirect.dyn_tail, client.lld)?;
    Ok((relatives, packed, trailing, mixed))
}
