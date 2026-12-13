//! GNU x86-64 property notes from selected regular objects, before GC.
//! No linker options that force extra feature bits or suppress notes.
use crate::{Elf, ReadError, Section};
use object::elf;

const FEATURES: u32 = 0xf; // IBT, SHSTK, LAM_U48, LAM_U57.

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Properties {
    needed: u32,
    features: u32,
}

fn note<'a>(image: &Elf<'a>, output: bool) -> Result<Option<(Section<'a>, Properties)>, String> {
    let mut notes = image.sections.iter().copied().enumerate().filter(|(_, s)| s.name == b".note.gnu.property");
    let Some((index, s)) = notes.next() else { return Ok(None) };
    if notes.next().is_some()
        || s.kind != elf::SHT_NOTE
        // Rust emits a non-allocated property note in its symbol-only
        // object. It still participates in the feature intersection.
        || s.flags != u64::from(elf::SHF_ALLOC) && (output || s.flags != 0)
        || s.align != 8
        || !s.addr.is_multiple_of(8)
        || !s.offset.is_multiple_of(8)
        || s.entsize != 0
        || s.link != 0
        || s.info != 0
        || s.size != s.data.len() as u64
        || image.relas.iter().any(|r| r.section == index)
    {
        return Err("invalid or duplicate section".into());
    }
    // One NT_GNU_PROPERTY_TYPE_0 note. Each supported 32-bit property has
    // an eight-byte header and four bytes of zero padding on ELF64.
    let rows = object::pod::slice_from_all_bytes::<[[u8; 4]; 4]>(s.data).map_err(|_| "partial note record")?;
    let Some(([namesz, descsz, kind, owner], rows)) = rows.split_first() else {
        return Err("missing note header".into());
    };
    if rows.is_empty()
        || u32::from_le_bytes(*namesz) != 4
        || u32::from_le_bytes(*descsz) as usize != s.data.len() - 16
        || u32::from_le_bytes(*kind) != elf::NT_GNU_PROPERTY_TYPE_0
        || owner != b"GNU\0"
    {
        return Err("invalid note header or descriptor length".into());
    }
    let mut result = Properties::default();
    let mut prev = 0;
    for row in rows {
        let [kind, size, value, padding] = row.map(u32::from_le_bytes);
        if kind <= prev || size != 4 || padding != 0 || output && value == 0 {
            return Err(format!("invalid descriptor {kind:#x}"));
        }
        match kind {
            elf::GNU_PROPERTY_1_NEEDED if value <= 1 => result.needed = value,
            elf::GNU_PROPERTY_X86_FEATURE_1_AND if value & !FEATURES == 0 => result.features = value,
            _ => return Err(format!("unsupported property {kind:#x} with value {value:#x}")),
        }
        prev = kind;
    }
    Ok(Some((s, result)))
}

/// Check the property value, its possible omission and both ways to find
/// the note through program headers. The load mapping is checked separately.
pub fn check(objects: &[Elf<'_>], image: &Elf<'_>) -> Result<(), ReadError> {
    // Every selected input participates, even if none of its code survives.
    // A missing feature declaration contributes zero to the intersection.
    let mut expected = Properties { features: if objects.is_empty() { 0 } else { FEATURES }, needed: 0 };
    for (file, obj) in objects.iter().enumerate() {
        let props = note(obj, false)
            .map_err(|why| ReadError::Unsupported(format!("input {file} .note.gnu.property: {why}")))?
            .map(|(_, p)| p)
            .unwrap_or_default();
        expected.needed |= props.needed;
        expected.features &= props.features;
    }
    let actual = note(image, true).map_err(|why| format!("output .note.gnu.property: {why}"))?;
    if actual.map(|(_, p)| p) != (expected != Properties::default()).then_some(expected) {
        return Err(format!("wrong .note.gnu.property: expected {expected:?}").into());
    }
    // Build IDs have a dedicated four-aligned segment. Their checker
    // verifies its uniqueness, geometry and contents.
    let build_id = image.sections.iter().any(|s| s.name == b".note.gnu.build-id");
    for kind in [elf::PT_GNU_PROPERTY, elf::PT_NOTE] {
        let mut segments =
            image.segments.iter().filter(|p| p.kind == kind && !(build_id && kind == elf::PT_NOTE && p.align == 4));
        let valid = match (segments.next(), actual) {
            (None, None) => true,
            (Some(p), Some((s, _))) => {
                (p.flags, p.align, p.offset, p.vaddr, p.filesz, p.memsz) == (4, 8, s.offset, s.addr, s.size, s.size)
            }
            _ => false,
        };
        if !valid || segments.next().is_some() {
            return Err(format!("program header {kind:#x} disagrees with .note.gnu.property").into());
        }
    }
    Ok(())
}
