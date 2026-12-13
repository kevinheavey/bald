//! Consecutive C contributions, one explicit CANTUNWIND per function.
//! Earlier assembly supplies no index. The output may extend CANTUNWIND
//! over that prefix but must end exactly after the covered contribution.
use crate::{Error, Places, Unsupported};
use bald_validate_elf::{Elf, Symbol};
use object::{LittleEndian as Le, elf};

pub(super) fn section_symbol(s: &Symbol<'_>) -> bool {
    s.name.is_empty() && (s.bind, s.kind, s.value, s.size) == (0, elf::STT_SECTION, 0, 0)
}

fn only<T>(mut records: impl Iterator<Item = T>, reason: &'static str) -> Result<T, Error> {
    match (records.next(), records.next()) {
        (Some(t), None) => Ok(t),
        _ => Err(reason.into()),
    }
}

fn attributes(file: &Elf<'_>) -> Result<bool, Error> {
    let s = only(file.sections.iter().filter(|s| s.name == b".ARM.attributes"), "expected one ARM attribute section")?;
    if (s.entsize, s.info, s.link, s.align) != (0, 0, 0, 1) {
        return Err("invalid ARM attribute metadata".into());
    }
    // Supported AEABI attributes are ARMv7-A, A32 and Thumb-2, with
    // either default assembler attributes or Clang soft-float C tags.
    if s.size < 16
        || s.size > u32::MAX as u64
        || s.data[0] != b'A'
        || s.data[1..5] != (s.size as u32 - 1).to_le_bytes()
        || &s.data[5..12] != b"aeabi\0\x01"
        || s.data[12..16] != (s.size as u32 - 11).to_le_bytes()
    {
        return Err("invalid AEABI file record".into());
    }
    let payload = &s.data[16..];
    let c = payload.strip_prefix(b"C2.09\0");
    let tags = c.unwrap_or(payload).strip_prefix(&[6, 10, 7, b'A', 8, 1, 9, 2]).ok_or("unexpected ARMv7 attributes")?;
    let allowed: &[u8] = if c.is_some() {
        &[14, 0, 17, 1, 18, 4, 20, 1, 21, 0, 23, 3, 24, 1, 25, 1, 26, 2, 30, 1, 34, 1, 38, 1]
    } else {
        &[34, 1]
    };
    if tags != allowed {
        return Err("unexpected ARMv7 attributes".into());
    }
    Ok(c.is_some())
}

fn state(object: &Elf<'_>, text: usize) -> Result<(bool, Vec<u64>), Error> {
    let symbols = object.symbols.iter().filter(|s| s.section == text);
    if symbols.clone().any(|s| !matches!(s.kind, elf::STT_NOTYPE | elf::STT_FUNC | elf::STT_SECTION)) {
        return Err(Unsupported("mixed data and code in ARM text".into()));
    }
    let mark = only(symbols.clone().filter(|s| s.kind == 0), "expected one ARM mapping symbol")?;
    let mut functions: Vec<_> = symbols.filter(|s| s.kind == elf::STT_FUNC).collect();
    functions.sort_unstable_by_key(|s| s.value);
    let code = object.sections[text];
    let thumb = mark.name.starts_with(b"$t.");
    let mut end = 0;
    let mut starts = Vec::new();
    for function in functions {
        if function.value != end + u64::from(thumb) || function.size == 0 || !function.size.is_multiple_of(4) {
            return Err(Unsupported("ARM function state or extent".into()));
        }
        starts.push(end);
        end += function.size;
    }
    if (!thumb && !mark.name.starts_with(b"$a."))
        || (mark.bind, mark.value, mark.size) != (0, 0, 0)
        || end != code.size
        || code.align < 4
        || !code.size.is_multiple_of(4)
        || code.size == 0
    {
        return Err(Unsupported("ARM function state or extent".into()));
    }
    Ok((thumb, starts))
}

fn source_index(obj: &Elf<'_>, text: usize, functions: &[u64]) -> Result<(), Error> {
    let (id, section) = only(
        obj.sections.iter().enumerate().filter(|(_, s)| s.kind == elf::SHT_ARM_EXIDX),
        "expected one input ARM index",
    )?;
    let rel =
        only(obj.sections.iter().filter(|s| s.kind == elf::SHT_REL && s.info == id), "expected ARM index relocation")?;
    let rows = object::pod::slice_from_all_bytes::<elf::Rel32<Le>>(rel.data).map_err(|_| "partial index relocation")?;
    if (section.link, section.info, section.align, section.entsize) != (text, 0, 4, 0)
        || rows.len() != functions.len()
        || section.size != rows.len() as u64 * 8
    {
        return Err(Unsupported("expected one PREL31 per ARM function".into()));
    }
    for (i, (row, &start)) in rows.iter().zip(functions).enumerate() {
        let at = i * 8;
        if target(&section.data[at..at + 8], 0).ok() != Some(start)
            || row.r_type(Le) != elf::R_ARM_PREL31
            || row.r_offset.get(Le) as usize != at
            || !obj.symbols.get(row.r_sym(Le) as usize).is_some_and(|s| s.section == text && section_symbol(s))
        {
            return Err(Unsupported("expected PREL31 to the start of CANTUNWIND function".into()));
        }
    }
    Ok(())
}

fn target(bytes: &[u8], pc: u64) -> Result<u64, Error> {
    let word = u32::from_le_bytes(bytes[..4].try_into().unwrap());
    if word >> 31 != 0 || bytes[4..] != [1, 0, 0, 0] {
        return Err("invalid CANTUNWIND index entry".into());
    }
    pc.checked_add_signed(i64::from(((word << 1) as i32) >> 1)).ok_or("PREL31 overflow".into())
}

pub(super) fn check(
    inputs: &[Elf<'_>],
    image: &mut Elf<'_>,
    places: &Places,
    reserved: bool,
) -> Result<Vec<bool>, Error> {
    let mut states = Vec::new();
    let mut begin = None;
    let mut has_assembly = false;
    let mut text_end = 0;
    for (file, obj) in inputs.iter().enumerate() {
        let (text, _) =
            only(obj.sections.iter().enumerate().filter(|(_, s)| s.name == b".text"), "expected one ARM text section")?;
        let (thumb, functions) = state(obj, text)?;
        states.push(thumb);
        if attributes(obj)? {
            source_index(obj, text, &functions)?;
            let address = places.get(&(file, text)).ok_or("missing ARM placement")?.address;
            if begin.is_some() && text_end != address {
                return Err(Unsupported("padding between ARM index contributions".into()));
            }
            begin.get_or_insert(address);
            let bytes = obj.sections[text].size;
            let extent = if reserved {
                bald_validate_placement::ordinary::reserved_size(bytes).map_err(crate::placement)?
            } else {
                bytes
            };
            text_end = address + extent;
        } else if begin.is_some() || functions.len() != 1 || obj.sections.iter().any(|s| s.kind == elf::SHT_ARM_EXIDX) {
            return Err(Unsupported("expected assembly prefix without unwind tables".into()));
        } else {
            has_assembly = true;
        }
    }
    let begin = begin.ok_or_else(|| Unsupported("expected ARM C objects at end".into()))?;
    if !attributes(image)? && !has_assembly {
        return Err("missing C attributes".into());
    }
    let (text, code) = only(
        image.sections.iter().enumerate().filter(|(_, s)| s.name == b".text"),
        "expected one output ARM text section",
    )?;
    let index = only(image.sections.iter().filter(|s| s.kind == elf::SHT_ARM_EXIDX), "expected one ARM index")?;
    if (index.link, index.info, index.align, index.entsize, index.size) != (text, 0, 4, 0, 16)
        || code.addr + code.size != text_end
    {
        return Err("invalid ARM index metadata".into());
    }
    let start = target(&index.data[..8], index.addr)?;
    if (start != begin && start != code.addr) || target(&index.data[8..], index.addr + 8)? != text_end {
        return Err("wrong ARM index bounds".into());
    }
    let p = only(image.segments.iter_mut().filter(|p| p.kind == elf::PT_ARM_EXIDX), "expected one PT_ARM_EXIDX")?;
    if (p.flags, p.align, p.filesz, p.memsz, p.vaddr, p.offset) != (4, 4, 16, 16, index.addr, index.offset) {
        return Err("PT_ARM_EXIDX disagrees with section".into());
    }
    p.kind = elf::PT_NULL;
    Ok(states)
}

#[cfg(test)]
mod tests {
    #[test]
    fn signed_prel31_limits() {
        let decode = |word: u32| {
            let mut row = [0; 8];
            row[..4].copy_from_slice(&word.to_le_bytes());
            row[4] = 1;
            super::target(&row, 1 << 30)
        };
        assert_eq!(decode(0x4000_0000).unwrap(), 0);
        assert_eq!(decode(0x3fff_ffff).unwrap(), (1 << 31) - 1);
        assert!(decode(0x8000_0000).is_err());
    }
}
