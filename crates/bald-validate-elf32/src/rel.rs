//! REL carries the addend in the input field. Displacements and absolute
//! values are words modulo 2^32, independently of host pointer width.
use crate::{Error, Globals, Places, Report};
use bald_validate_elf::{
    Elf,
    ReadError::{Malformed, Unsupported},
};
use bald_validate_placement::ordinary;
use object::{LittleEndian as Le, elf};
use std::collections::BTreeMap;

fn i386(kind: u32, symbol: u32, addend: u32, place: u32) -> Result<u32, Error> {
    let value = symbol.wrapping_add(addend);
    match kind {
        elf::R_386_32 => Ok(value),
        elf::R_386_PC32 | elf::R_386_PLT32 => Ok(value.wrapping_sub(place)),
        _ => Err(Unsupported(format!("i386 relocation {kind}"))),
    }
}

fn unchanged(input: &[u8], output: &[u8]) -> Result<(), Error> {
    if input != output {
        return Err("wrong ordinary ELF32 bytes".into());
    }
    Ok(())
}

pub(super) fn check(
    inputs: &[Elf<'_>],
    image: &Elf<'_>,
    places: &Places,
    globals: &Globals<'_>,
    states: Option<&[bool]>,
    reserved: bool,
) -> Result<Report, Error> {
    let mut records = BTreeMap::<_, Vec<&elf::Rel32<Le>>>::new();
    for (file, obj) in inputs.iter().enumerate() {
        for s in
            obj.sections.iter().filter(|s| s.kind == elf::SHT_REL && obj.sections[s.info].kind != elf::SHT_ARM_EXIDX)
        {
            let entries =
                object::pod::slice_from_all_bytes::<elf::Rel32<Le>>(s.data).map_err(|_| "partial ELF32 REL")?;
            records.entry((file, s.info)).or_insert_with(Vec::new).extend(entries.iter());
        }
    }
    let reservation = |gap: &[u8]| gap.iter().all(|&b| b == if states.is_some() { 0xd4 } else { 0xcc });
    let mut report = Report::default();
    let mut cursors = vec![0; image.sections.len()];
    for (&id @ (file, index), loc) in places {
        let obj = &inputs[file];
        let source = obj.sections[index];
        let dest = image.sections[loc.output];
        if source.size != 0 {
            report.sections += 1;
            report.bytes += source.size;
        }
        if source.kind == elf::SHT_NOBITS {
            continue;
        }
        let start = (loc.address - dest.addr) as usize;
        let end = start + source.data.len();
        let gap = &dest.data[cursors[loc.output]..start];
        let padding = if source.flags == 6 && reserved {
            reservation(gap)
        } else if source.flags == 6 {
            if states.is_some() { gap.is_empty() } else { ordinary::code_alignment_padding(gap) }
        } else {
            gap.iter().all(|&b| b == 0)
        };
        if !padding {
            return Err("wrong ELF32 alignment padding".into());
        }
        cursors[loc.output] = end;
        let bytes = &dest.data[start..end];
        let mut rows = records.remove(&id).unwrap_or_default();
        rows.sort_unstable_by_key(|r| r.r_offset.get(Le));
        let mut cursor = 0;
        for row in rows {
            let sym =
                obj.symbols.get(row.r_sym(Le) as usize).ok_or_else(|| Unsupported("bad REL symbol index".into()))?;
            if sym.bind != 1 {
                return Err(Unsupported("expected global REL target".into()));
            }
            let &(address, symbol_kind) = globals.get(sym.name).ok_or("unresolved ELF32 REL target")?;
            let at = row.r_offset.get(Le) as usize;
            if at < cursor || source.data.len().saturating_sub(at) < 4 {
                return Err(Unsupported("overlapping or incomplete ELF32 field".into()));
            }
            unchanged(&source.data[cursor..at], &bytes[cursor..at])?;
            let addend = u32::from_le_bytes(source.data[at..at + 4].try_into().unwrap());
            let place = u32::try_from(loc.address + at as u64).map_err(|_| "ELF32 place overflow")?;
            let actual = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
            if let Some(states) = states {
                crate::arm::field(
                    row.r_type(Le),
                    (address, symbol_kind),
                    addend,
                    actual,
                    place,
                    (source.flags == 6).then_some(states[file]),
                )?;
            } else {
                let expected = i386(row.r_type(Le), address, addend, place)?;
                if actual != expected {
                    return Err(Malformed(format!(
                        "wrong REL field at {place:#x} for {:?}, addend {addend:#x}, expected {expected:#x}",
                        String::from_utf8_lossy(sym.name)
                    )));
                }
            }
            report.fields += 1;
            cursor = at + 4;
        }
        unchanged(&source.data[cursor..], &bytes[cursor..])?;
    }
    if reserved {
        let (idx, text) =
            image.sections.iter().enumerate().find(|(_, s)| s.name == b".text").ok_or("missing ELF32 text")?;
        if !reservation(&text.data[cursors[idx]..]) {
            return Err("invalid ELF32 final text reservation".into());
        }
    }
    if !records.is_empty() {
        return Err(Unsupported("unconsumed ELF32 REL table".into()));
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::{elf, i386};

    #[test]
    fn word_and_pc_relative_boundaries() {
        assert_eq!(i386(elf::R_386_32, u32::MAX, 0, 0).unwrap(), u32::MAX);
        assert_eq!(i386(elf::R_386_32, u32::MAX, 1, 0).unwrap(), 0);
        assert_eq!(i386(elf::R_386_PC32, 0xffff_ffff, 0xffff_fffc, 0x7fff_fffc).unwrap(), 0x7fff_ffff);
        assert_eq!(i386(elf::R_386_PC32, 0, 0xffff_fffc, 0x7fff_fffc).unwrap(), 0x8000_0000);
    }
}
