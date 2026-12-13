//! The ordinary field checker proves each unbiased pointer from its
//! original input. Here require exactly one matching loader adjustment.
use bald_validate_elf::{Elf, ReadError, dynamic::Tables};
use bald_validate_pie::{Mode, Rebases};
use object::elf;
use std::collections::BTreeMap;

pub(super) fn check(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    view: &mut Tables<'_>,
    address: impl Fn(usize, usize) -> Option<u64>,
    mode: Mode,
    client: &crate::Client<'_>,
) -> Result<(usize, usize, usize), ReadError> {
    let tail = client.indirect.dyn_tail;
    if image.kind != elf::ET_DYN {
        if mode == Mode::Relr || view.section(b".relr.dyn").is_some() {
            return Err("unexpected packed relocations in fixed executable".into());
        }
        return Ok((0, 0, tail));
    }
    let mut cells = BTreeMap::new();
    let mut pointers = Rebases::new(mode);
    for (file, obj) in objects.iter().enumerate() {
        for r in obj.relas.iter().filter(|r| r.kind == elf::R_X86_64_64) {
            let Some(base) = address(file, r.section) else { continue };
            let source = obj.sections.get(r.section).ok_or("missing client relocation source")?;
            if client.indirect.relocated((file, r.symbol)) {
                continue;
            }
            if let Some(&row) = client.imported_pointers.get(&(file, r.symbol)) {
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
    for (&place, &word) in &client.local {
        pointers.insert_got(place, word)?;
    }
    let (relatives, packed) = pointers.check_client(view)?;
    // The absolute relocations follow RELATIVE, GLOB_DAT and COPY. The
    // input cell and its provider's version jointly determine each write.
    let rows = view.section(b".rela.dyn").map_or(&[][..], |s| s.data.as_chunks::<24>().0);
    let trailing = cells.len() + tail;
    let start = rows.len().checked_sub(trailing).ok_or("missing imported pointer relocations")?;
    for row in &rows[start..rows.len() - tail] {
        let place = u64::from_le_bytes(row[..8].try_into().unwrap());
        let index = u32::from_le_bytes(row[12..16].try_into().unwrap()) as usize;
        let addend = i64::from_le_bytes(row[16..].try_into().unwrap());
        if row[8..12] != elf::R_X86_64_64.to_le_bytes() || cells.remove(&place) != Some((index, addend)) {
            return Err(format!("wrong imported pointer relocation at {place:#x}").into());
        }
    }
    Ok((relatives, packed, trailing))
}
