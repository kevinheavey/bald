//! GNU x86-64 property notes from selected regular objects, before GC.
//! No linker options that force extra feature bits or suppress notes.
use crate::{Elf, ReadError, Section};
use object::elf;

const FEATURES: u32 = 0xf; // IBT, SHSTK, LAM_U48, LAM_U57.

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Properties {
    needed: u32,
    features: u32,
    isa: u32,
}

fn note<'a>(image: &Elf<'a>, output: bool) -> Result<Option<(Section<'a>, Properties)>, String> {
    let mut notes = image.sections.iter().copied().enumerate().filter(|(_, s)| s.name == b".note.gnu.property");
    let Some((index, s)) = notes.next() else { return Ok(None) };
    if notes.next().is_some()
        // Rust emits a non-allocated property note in its symbol-only
        // object. It still participates in the feature intersection.
        || s.flags != u64::from(elf::SHF_ALLOC) && (output || s.flags != 0)
        || !s.addr.is_multiple_of(8)
        || !s.offset.is_multiple_of(8)
        || (s.kind, s.align, s.entsize, s.link, s.info) != (elf::SHT_NOTE, 8, 0, 0, 0)
        || s.data.is_empty()
        || s.size != s.data.len() as u64
        || image.relas.iter().any(|r| r.section == index)
    {
        return Err("invalid or duplicate section".into());
    }
    // glibc can concatenate several notes. Union their masks within this
    // object before intersecting features across objects. Output has one note.
    let mut rows = object::pod::slice_from_all_bytes::<[[u8; 4]; 4]>(s.data).map_err(|_| "partial note record")?;
    let mut result = Properties::default();
    while let Some(([namesz, descsz, kind, owner], rest)) = rows.split_first() {
        let len = u32::from_le_bytes(*descsz) as usize;
        if u32::from_le_bytes(*namesz) != 4
            || u32::from_le_bytes(*kind) != elf::NT_GNU_PROPERTY_TYPE_0
            || owner != b"GNU\0"
            || len == 0
            || !len.is_multiple_of(16)
            || output && len != std::mem::size_of_val(rest)
        {
            return Err("invalid note header or descriptor length".into());
        }
        let (entries, tail) = rest.split_at_checked(len / 16).ok_or("truncated note descriptor")?;
        rows = tail;
        let mut prev = 0;
        for row in entries {
            let [kind, size, value, padding] = row.map(u32::from_le_bytes);
            if kind <= prev || size != 4 || padding != 0 || output && value == 0 {
                return Err(format!("invalid descriptor {kind:#x}"));
            }
            match kind {
                elf::GNU_PROPERTY_1_NEEDED if value <= 1 => result.needed |= value,
                elf::GNU_PROPERTY_X86_FEATURE_1_AND if value & !FEATURES == 0 => result.features |= value,
                // x86-64 baseline and levels v2, v3 and v4.
                elf::GNU_PROPERTY_X86_ISA_1_NEEDED if value & !0xf == 0 => result.isa |= value,
                _ => return Err(format!("unsupported property {kind:#x} with value {value:#x}")),
            }
            prev = kind;
        }
    }
    Ok(Some((s, result)))
}

// The glibc startup object contributes one NT_GNU_ABI_TAG record.
// Layout and GC account for this allocated input section and any labels.
fn abi<'a>(image: &Elf<'a>) -> Result<Option<Section<'a>>, &'static str> {
    let mut tags = image.sections.iter().enumerate().filter(|(_, s)| s.name == b".note.ABI-tag");
    let Some((index, &s)) = tags.next() else { return Ok(None) };
    if tags.next().is_some()
        || (s.kind, s.flags, s.align, s.link, s.info, s.entsize) != (elf::SHT_NOTE, 2, 4, 0, 0, 0)
        || s.size != 32 || s.data.len() != 32
        || !s.addr.is_multiple_of(4) || !s.offset.is_multiple_of(4)
        || s.data[..4] != 4u32.to_le_bytes()
        || s.data[4..8] != 16u32.to_le_bytes()
        || s.data[8..12] != elf::NT_GNU_ABI_TAG.to_le_bytes()
        || &s.data[12..16] != b"GNU\0"
        || s.data[16..20] != [0; 4] // Linux
        || image.relas.iter().any(|r| r.section == index)
    {
        return Err("invalid or duplicate .note.ABI-tag");
    }
    Ok(Some(s))
}

pub const CRASHPAD: &[u8] = b".note.crashpad.info";
pub const TOOLKIT: &[u8] = b".note.moz.toolkit-build-id";

fn check_abi(objects: &[Elf<'_>], image: &Elf<'_>, lld: bool) -> Result<Option<u64>, ReadError> {
    let mut expected = None;
    for (file, obj) in objects.iter().enumerate() {
        if let Some(s) = abi(obj).map_err(|why| ReadError::Unsupported(format!("input {file}: {why}")))?
            && (image.kind != elf::ET_EXEC && !crate::dynamic::is_client(image) || expected.replace(s.data).is_some())
        {
            return Err(ReadError::Unsupported("expected one executable Linux ABI tag".into()));
        }
    }
    let Some(s) = abi(image)? else {
        return if expected.is_some() { Err("missing .note.ABI-tag".into()) } else { Ok(None) };
    };
    let mut size = s.size;
    if lld
        && crate::dynamic::is_client(image)
        && let Some(id) = image.sections.iter().find(|t| t.name == b".note.gnu.build-id")
    {
        size += 32 * u64::from(image.sections.iter().any(|n| n.name == CRASHPAD));
        if id.addr.checked_sub(s.addr) != Some(size) || id.offset.checked_sub(s.offset) != Some(size) {
            return Err("noncontiguous ABI and build ID notes".into());
        }
        size = size.checked_add(id.size).ok_or("note size overflow")?;
    }
    let mut notes = image.segments.iter().filter(|p| p.kind == elf::PT_NOTE && p.offset == s.offset);
    if Some(s.data) != expected
        || !notes.next().is_some_and(|p| (p.flags, p.align, p.vaddr, p.filesz, p.memsz) == (4, 4, s.addr, size, size))
        || notes.next().is_some()
    {
        return Err("incorrect Linux ABI tag or PT_NOTE".into());
    }
    Ok(Some(s.offset))
}

/// Check the property value, its possible omission and both ways to find
/// the note through program headers. The load mapping is checked separately.
pub fn check(objects: &[Elf<'_>], image: &Elf<'_>) -> Result<(), ReadError> {
    check_with_driver(objects, image, false)
}

pub fn check_with_driver(objects: &[Elf<'_>], image: &Elf<'_>, lld: bool) -> Result<(), ReadError> {
    // Every selected input participates, even if none of its code survives.
    // A missing feature declaration contributes zero to the intersection.
    let abi_offset = check_abi(objects, image, lld)?;
    let mut expected = Properties { features: if objects.is_empty() { 0 } else { FEATURES }, ..Properties::default() };
    for (file, obj) in objects.iter().enumerate() {
        let props = note(obj, false)
            .map_err(|why| ReadError::Unsupported(format!("input {file} .note.gnu.property: {why}")))?
            .map(|(_, p)| p)
            .unwrap_or_default();
        expected.needed |= props.needed;
        // LLD does not propagate GNU_PROPERTY_X86_ISA_1_NEEDED.
        if !lld {
            expected.isa |= props.isa;
        }
        expected.features &= props.features;
    }
    let actual = note(image, true).map_err(|why| format!("output .note.gnu.property: {why}"))?;
    if actual.map(|(_, p)| p) != (expected != Properties::default()).then_some(expected) {
        return Err(format!("wrong .note.gnu.property: expected {expected:?}").into());
    }
    // Build IDs have a four-aligned note segment. Their checker
    // verifies its uniqueness, geometry and contents.
    let build_id = image.sections.iter().find(|s| s.name == b".note.gnu.build-id").map(|s| s.offset);
    let toolkit = image.sections.iter().find(|s| s.name == TOOLKIT).map(|s| s.offset);
    for kind in [elf::PT_GNU_PROPERTY, elf::PT_NOTE] {
        let mut segments = image.segments.iter().filter(|p| {
            p.kind == kind
                && !(kind == elf::PT_NOTE && p.align == 4 && [build_id, abi_offset, toolkit].contains(&Some(p.offset)))
        });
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

pub fn ibt(image: &Elf<'_>) -> Result<bool, ReadError> {
    Ok(note(image, true)?.is_some_and(|(_, p)| p.features & elf::GNU_PROPERTY_X86_FEATURE_1_IBT != 0))
}
