//! Validate an untrusted placement from emitted function symbols. The input
//! live set determines the required rows. A missing symbol never erases work.
use crate::{Error, Layout, Location, Locations, family};
use bald_validate_elf::Elf;
use std::collections::BTreeMap;

pub(super) fn locate(objects: &[Elf<'_>], image: &Elf<'_>, layout: &Layout) -> Result<Locations, Error> {
    let mut locations = Locations::new();
    let mut text = BTreeMap::new();
    for (i, section) in image.sections.iter().enumerate().filter(|(_, s)| s.flags & 2 != 0) {
        match section.name {
            b".text" | b".bald.text" if section.kind == 1 && section.flags == 6 => {
                text.insert(i, Vec::new());
            }
            b".eh_frame_hdr" | b".eh_frame" => {}
            b".bald.rodata" | b".bald.data" if section.size == 0 => {}
            _ => return Err(Error::Unsupported("expected a code-only re-placement".into())),
        }
    }
    for &(file, idx) in layout.offsets.keys() {
        let s = objects[file].sections[idx];
        if s.size == 0 {
            continue;
        }
        let mut funcs = objects[file].symbols.iter().filter(|sym| sym.section == idx && sym.bind != 0 && sym.kind == 2);
        let Some(func) = funcs.next() else {
            return Err(Error::Unsupported("expected a named function per section".into()));
        };
        if family(s.name) != Some(b".text") || funcs.next().is_some() || func.value != 0 || func.size != s.size {
            return Err(Error::Unsupported("expected a single whole-section function".into()));
        }
        let hint = image.symbols.iter().find(|sym| sym.bind != 0 && sym.name == func.name).ok_or_else(|| {
            Error::Contradiction(format!("missing live function {:?}", String::from_utf8_lossy(func.name)))
        })?;
        let output = hint.section;
        let ranges = text.get_mut(&output).ok_or_else(|| Error::Contradiction("function outside code".into()))?;
        let address = hint.value;
        let dest = image.sections[output];
        let offset = address.wrapping_sub(dest.addr);
        if offset > dest.size || s.size > dest.size - offset || !address.is_multiple_of(s.align.max(1)) {
            return Err(Error::Contradiction("invalid function range".into()));
        }
        ranges.push((offset, offset + s.size));
        locations.insert((file, idx), Location { output, address });
    }
    // Retired code is filled with x86 INT3 bytes. Require the complement
    // of the live ranges to consist entirely of this padding.
    for (idx, mut ranges) in text {
        let bytes = image.sections[idx].data;
        ranges.sort_unstable();
        let mut cursor = 0;
        let end = bytes.len() as u64;
        ranges.push((end, end));
        for (start, stop) in ranges {
            if cursor > start {
                return Err(Error::Contradiction("overlapping functions".into()));
            }
            let gap = &bytes[cursor as usize..start as usize];
            // A two-byte alignment NOP can remain before a retired function.
            let gap =
                if (cursor + 2).is_multiple_of(16) { gap.strip_prefix(&[0x66, 0x90]).unwrap_or(gap) } else { gap };
            if gap.iter().any(|&b| b != 0xcc) {
                return Err(Error::Contradiction("unexplained bytes in re-placed code".into()));
            }
            cursor = stop;
        }
    }
    Ok(locations)
}
