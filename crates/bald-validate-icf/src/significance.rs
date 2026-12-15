//! Safe folding relies on the compiler's address-significance contract.
//! Follow the selected definition even for references marked in a different
//! file. Without metadata, preserve every symbol address used by the object.
use crate::{Bad, Error, Icf, Input, Locations, Unsupported, resolved};
use bald_validate_bindings::Bindings;
use bald_validate_elf::Elf;
use iced_x86::{Code, Decoder, DecoderOptions};
use std::collections::BTreeSet;

const ADDRSIG: u32 = 0x6fff_4c03;
const NAME: &[u8] = b".llvm_addrsig";

#[derive(Default)]
pub(super) struct Pins {
    required: BTreeSet<Input>,
    unproven: BTreeSet<Input>,
}

impl Pins {
    pub(super) fn check(&self, members: &[Input], objects: &[Elf<'_>], address: u64) -> Result<(), Error> {
        if let Some(id) = members.iter().find(|id| self.required.contains(id)) {
            let target = &objects[id.0];
            let section = target.sections[id.1];
            let name = target.symbols.iter().find(|s| s.section == id.1 && s.kind != 3).map_or(&b""[..], |s| s.name);
            return Err(Bad(format!(
                "folded address-significant or unique section {id:?} {:?} symbol {:?} size {} at {address:#x}",
                String::from_utf8_lossy(section.name),
                String::from_utf8_lossy(name),
                section.size
            )));
        }
        if let Some(id) = members.iter().find(|id| self.unproven.contains(id)) {
            return Err(Unsupported(format!("cannot prove address-insignificance of {id:?}")));
        }
        Ok(())
    }
}

fn index(bytes: &mut &[u8]) -> Result<usize, Error> {
    let mut value = 0u32;
    for shift in (0..32).step_by(7) {
        let Some((&b, rest)) = bytes.split_first() else { break };
        *bytes = rest;
        if shift == 28 && b > 15 || shift != 0 && b == 0 {
            break;
        }
        value |= u32::from(b & 0x7f) << shift;
        if b & 0x80 == 0 {
            return Ok(value as usize);
        }
    }
    Err(Unsupported("malformed .llvm_addrsig ULEB128 index".into()))
}

pub(super) fn significant(obj: &Elf<'_>, folding: bool) -> Result<BTreeSet<usize>, Error> {
    let mut tables = obj.sections.iter().enumerate().filter(|(_, s)| s.name == NAME || s.kind == ADDRSIG);
    let Some((idx, table)) = tables.next() else {
        return Ok(obj.symbols.iter().enumerate().skip(1).filter_map(|(i, s)| (s.kind != 4).then_some(i)).collect());
    };
    // objcopy can detach this excluded section when rebuilding the
    // symbol table. Validate the record stream but never interpret stale
    // indices as evidence for folding.
    let detached = !folding && table.link == 0;
    if tables.next().is_some()
        || obj.symbols.iter().any(|s| s.section == idx)
        || obj.relas.iter().any(|r| r.section == idx)
        || table.name != NAME
        || table.kind != ADDRSIG
        || table.flags != 0x8000_0000
        || table.info != 0
        || table.entsize != 0
        || table.addr != 0
        || table.align != 1
        || !detached && obj.sections.get(table.link).is_none_or(|s| s.kind != 2)
    {
        return Err(Unsupported("invalid .llvm_addrsig table".into()));
    }
    let mut rows = BTreeSet::new();
    let mut bytes = table.data;
    while !bytes.is_empty() {
        let row = index(&mut bytes)?;
        if row == 0 || !detached && obj.symbols.get(row).is_none_or(|s| s.kind == 4) {
            return Err(Unsupported("invalid .llvm_addrsig symbol index".into()));
        }
        if !detached {
            rows.insert(row);
        }
    }
    Ok(rows)
}

// Even with an empty significance table, allow references to a
// folded function only at direct call/jump instructions. Decode from
// the function start in both the input and relocated image. An e8 byte
// inside another instruction's immediate cannot establish a call.
pub(super) fn branches(bytes: &[u8]) -> BTreeSet<u64> {
    Decoder::new(64, bytes, DecoderOptions::NONE)
        .into_iter()
        .take_while(|i| !i.is_invalid())
        .filter(|i| matches!(i.code(), Code::Call_rel32_64 | Code::Jmp_rel32_64) && i.len() == 5)
        .map(|i| i.ip() + 1)
        .collect()
}

pub(super) fn pins(
    objects: &[Elf<'_>],
    bindings: &Bindings<'_>,
    dead: &crate::Discarded,
    mode: Icf,
    keep_unique: &[&[u8]],
    image: &Elf<'_>,
    locations: &Locations,
) -> Result<Pins, Error> {
    let mut pins = Pins::default();
    // Both personalities apply --keep-unique to resolved global names only.
    let unique: BTreeSet<_> = keep_unique.iter().copied().collect();
    for (file, obj) in objects.iter().enumerate() {
        let rows = significant(obj, true)?;
        for (row, s) in obj.symbols.iter().enumerate().skip(1) {
            // Bindings accepts this linker marker only when unreferenced.
            if s.name == b"_GLOBAL_OFFSET_TABLE_" && s.section == 0 {
                continue;
            }
            let explicit = s.bind != 0 && unique.contains(s.name);
            if !(explicit || rows.contains(&row)) {
                continue;
            }
            // An external reference has no input section to pin.
            if mode == Icf::All && !explicit && s.bind != 0 && !bindings.defines(s.name) {
                continue;
            }
            // Even --icf=all preserves address-significant read-only data.
            if let Some((id, _)) = resolved(objects, bindings, file, row)?
                && (explicit
                    || mode == Icf::Safe
                    || locations.contains_key(&id) && !crate::code(&objects[id.0].sections[id.1]))
            {
                pins.required.insert(id);
            }
        }
        if mode == Icf::Safe {
            let mut direct = BTreeSet::new();
            for (idx, s) in obj.sections.iter().enumerate() {
                if let Some(loc) = locations.get(&(file, idx)) {
                    let out = image.sections[loc.output];
                    let start = (loc.address - out.addr) as usize;
                    let actual = &out.data[start..start + s.data.len()];
                    direct.extend(branches(s.data).intersection(&branches(actual)).map(|&at| (idx, at)));
                }
            }
            for r in &obj.relas {
                // Unwind PC references describe a range, not an escaping
                // address. The frame checker accounts for every such field.
                if dead.contains(&(file, r.section)) || obj.sections[r.section].name == b".eh_frame" {
                    continue;
                }
                if let Some((id, value)) = resolved(objects, bindings, file, r.symbol)?
                    && locations.contains_key(&id)
                    && !(matches!(r.kind, 2 | 4)
                        && r.addend == -4
                        && value == 0
                        && direct.contains(&(r.section, r.offset)))
                {
                    pins.unproven.insert(id);
                }
            }
        }
    }
    Ok(pins)
}

#[cfg(test)]
mod tests {
    #[test]
    fn wire_index() {
        for (s, n) in [(&[0x01][..], 1), (&[0x80, 0x01], 128), (&[0xff, 0xff, 0xff, 0xff, 0x0f], u32::MAX as usize)] {
            let mut b = s;
            assert_eq!(super::index(&mut b).unwrap(), n);
            assert!(b.is_empty());
        }
        for s in [&[][..], &[0x80], &[0x81, 0], &[0xff, 0xff, 0xff, 0xff, 0x10], &[0xff, 0xff, 0xff, 0xff, 0x80, 0x01]]
        {
            let mut bytes = s;
            assert!(super::index(&mut bytes).is_err());
        }
    }
}
