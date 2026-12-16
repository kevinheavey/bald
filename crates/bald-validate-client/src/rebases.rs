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
        for r in obj.relas.iter().filter(|r| matches!(r.kind, 1 | 32 | 33)) {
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
                bald_validate_pie::writes::import(&mut cells, source, &obj.symbols[r.symbol], base, r, row)?;
            } else if r.kind == elf::R_X86_64_64 {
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
