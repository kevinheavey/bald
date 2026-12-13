//! One 32-bit GNU_PROPERTY_AARCH64_FEATURE_1_AND in a GNU note.
//! Check the declaration propagated from all linked objects.

use bald_validate_elf::{Elf, ReadError, Section};
use object::elf;

const FEATURES: u32 = 7; // BTI, PAC and GCS.

fn note<'a>(file: &Elf<'a>) -> Result<Option<(Section<'a>, u32)>, &'static str> {
    let mut notes = file.sections.iter().copied().filter(|s| s.name == b".note.gnu.property");
    let Some(s) = notes.next() else { return Ok(None) };
    if notes.next().is_some()
        || (s.kind, s.flags, s.align, s.entsize, s.link, s.info) != (7, 2, 8, 0, 0, 0)
        || s.size != 32
        || !s.offset.is_multiple_of(8)
        || !s.addr.is_multiple_of(8)
        || file.kind == 1 && s.addr != 0
    {
        return Err("malformed AArch64 GNU property section");
    }
    let words: [u32; 8] = std::array::from_fn(|i| u32::from_le_bytes(s.data[4 * i..4 * i + 4].try_into().unwrap()));
    let [4, 16, elf::NT_GNU_PROPERTY_TYPE_0, owner, elf::GNU_PROPERTY_AARCH64_FEATURE_1_AND, 4, bits, 0] = words else {
        return Err("expected AArch64 feature note");
    };
    if owner.to_le_bytes() != *b"GNU\0" || bits & !FEATURES != 0 || bits == 0 {
        return Err("invalid AArch64 feature note");
    }
    Ok(Some((s, bits)))
}

pub(super) fn check(objects: &[Elf<'_>], image: &Elf<'_>) -> Result<(), ReadError> {
    let mut expected = FEATURES;
    for object in objects {
        expected &= note(object).map_err(|why| ReadError::Unsupported(why.into()))?.map_or(0, |(_, bits)| bits);
    }
    let actual = note(image)?;
    if actual.map_or(0, |(_, bits)| bits) != expected {
        return Err("wrong AArch64 feature intersection".into());
    }
    for kind in [elf::PT_GNU_PROPERTY, elf::PT_NOTE] {
        let mut segments = image.segments.iter().filter(|p| p.kind == kind);
        let got = segments.next().map(|p| (p.flags, p.align, p.offset, p.vaddr, p.filesz, p.memsz));
        if got != actual.map(|(s, _)| (4, 8, s.offset, s.addr, s.size, s.size)) || segments.next().is_some() {
            return Err(format!("invalid AArch64 note segment {kind:#x}").into());
        }
    }
    Ok(())
}
