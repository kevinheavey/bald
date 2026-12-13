//! psABI file attributes for RV64IM with 16-byte stack alignment.
//! M already implies Zmmul, which can be explicit in the linked image.

use bald_validate_elf::{Elf, ReadError, Section};
use object::elf;

fn attributes<'a>(file: &Elf<'a>, compressed: bool) -> Result<(Section<'a>, bool), &'static str> {
    let mut sections = file.sections.iter().filter(|s| s.name == b".riscv.attributes");
    let Some(&s) = sections.next() else { return Err("missing RISC-V attributes") };
    if sections.next().is_some()
        || (s.align, s.entsize, s.link, s.info) != (1, 0, 0, 0)
        || s.size < 17
        || s.size > u32::MAX as u64
        || s.data[0] != b'A'
        || s.data[1..5] != (s.size as u32 - 1).to_le_bytes()
        || &s.data[5..12] != b"riscv\0\x01"
        || s.data[12..16] != (s.size as u32 - 11).to_le_bytes()
    {
        return Err("invalid RISC-V file attributes");
    }
    let data = &s.data[16..];
    let stack = data.strip_prefix(&[4, 16]);
    let arch = stack.unwrap_or(data);
    if compressed {
        if !matches!(arch, b"\x05rv64i2p1_m2p0_c2p0\0" | b"\x05rv64i2p1_m2p0_c2p0_zmmul1p0_zca1p0\0") {
            return Err("expected RV64IMC with default stack boundary");
        }
    } else if !matches!(arch, b"\x05rv64i2p1_m2p0\0" | b"\x05rv64i2p1_m2p0_zmmul1p0\0") {
        return Err("expected RV64IM with default stack boundary");
    }
    Ok((s, stack.is_some()))
}

pub(super) fn check(objects: &[Elf<'_>], image: &Elf<'_>, compressed: bool) -> Result<usize, ReadError> {
    let mut aligned = false;
    for object in objects {
        aligned |= attributes(object, compressed).map_err(|s| ReadError::Unsupported(s.into()))?.1;
    }
    let (s, actual) = attributes(image, compressed)?;
    if actual != aligned {
        return Err("wrong RISC-V stack alignment declaration".into());
    }
    let mut headers = image.segments.iter().enumerate().filter(|(_, p)| p.kind == elf::PT_RISCV_ATTRIBUTES);
    let Some((index, p)) = headers.next() else { return Err("missing PT_RISCV_ATTRIBUTES".into()) };
    if headers.next().is_some()
        || (p.offset, p.vaddr, p.filesz, p.memsz, p.flags, p.align) != (s.offset, 0, s.size, s.size, 4, 1)
    {
        return Err("PT_RISCV_ATTRIBUTES disagrees with section".into());
    }
    Ok(index)
}
