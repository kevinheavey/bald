//! GNU static CRT markers. Empty transactional-memory tables contribute
//! no bytes, but references to both ends must resolve to the same address.
use crate::{Id, Placement};
use bald_validate_elf::{Elf, ReadError};
use bald_validate_invocation::Driver;
use object::elf;
use std::collections::BTreeSet;

fn table(image: &Elf<'_>, driver: Option<Driver>) -> Result<(usize, u64), ReadError> {
    if image.sections.iter().any(|s| s.name == b".tm_clone_table")
        || image.symbols.iter().any(|s| s.name == b"__TMC_LIST__")
    {
        return Err("unexpected retained clone table".into());
    }
    let sections = || image.sections.iter().enumerate().filter(|(_, s)| s.flags & 2 != 0 && s.size != 0);
    let next = sections().find(|(_, s)| matches!(s.name, b".igot" | b".bss"));
    let (previous, data) = sections()
        .find(|(_, s)| s.name == b".data")
        .ok_or_else(|| ReadError::Unsupported("expected .data before clone table".into()))?;
    let value = data
        .addr
        .checked_add(data.size)
        .and_then(|v| v.checked_next_multiple_of(8))
        .ok_or("clone table alignment overflow")?;
    // Bald attaches the end label to .igot or .bss when it begins at exactly
    // this address. Also accept GNU ld's preceding owner in direct mode.
    let mut owner = previous;
    if let Some((index, s)) = next
        && s.addr == value
        && (driver.is_some() || !image.symbols.iter().any(|sym| sym.name == b"__TMC_END__" && sym.section == previous))
    {
        owner = index;
    }
    Ok((owner, value))
}

/// Derive the marker placements used by the ordinary relocation and
/// symbol checks. Only the matching empty crtbegin / crtend pair may
/// disappear. Never recover the target address from output symbols.
pub fn locate(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    driver: Option<Driver>,
    dead: &BTreeSet<Id>,
) -> Result<Vec<Placement>, ReadError> {
    let mut tables = Vec::new();
    let mut frame = None;
    for (file, obj) in objects.iter().enumerate() {
        if frame.is_some() && obj.sections.iter().any(|s| s.name == b".eh_frame" && s.size != 0) {
            return Err(ReadError::Unsupported("input after CRT frame terminator".into()));
        }
        for (index, s) in obj.sections.iter().enumerate().filter(|(_, s)| s.name == b".tm_clone_table") {
            if (s.kind, s.flags, s.size, s.align, s.link, s.info, s.entsize) != (elf::SHT_PROGBITS, 3, 0, 8, 0, 0, 0)
                || obj.relas.iter().any(|r| r.section == index)
            {
                return Err(ReadError::Unsupported("expected empty .tm_clone_table".into()));
            }
            let mut labels = obj.symbols.iter().filter(|sym| sym.section == index && sym.kind != elf::STT_SECTION);
            let expected: (&[u8], _, _) = if tables.is_empty() {
                (b"__TMC_LIST__", elf::STB_LOCAL, elf::STV_DEFAULT)
            } else {
                (b"__TMC_END__", elf::STB_GLOBAL, elf::STV_HIDDEN)
            };
            if !labels.next().is_some_and(|sym| {
                (sym.name, sym.bind, sym.vis) == expected && (sym.kind, sym.value, sym.size) == (elf::STT_OBJECT, 0, 0)
            }) || labels.next().is_some()
            {
                return Err(ReadError::Unsupported("unexpected clone table label".into()));
            }
            tables.push((file, index));
        }
        for sym in obj.symbols.iter().filter(|sym| sym.name == b"__FRAME_END__") {
            if (sym.bind, sym.kind, sym.vis, sym.value, sym.size) != (0, elf::STT_OBJECT, 0, 0, 0)
                || !obj.sections.get(sym.section).is_some_and(|s| s.name == b".eh_frame" && s.data == [0; 4])
                || frame.replace((file, sym.section)).is_some()
            {
                return Err(ReadError::Unsupported("expected one isolated CRT frame terminator".into()));
            }
        }
    }
    if (!tables.is_empty() || frame.is_some()) && (image.kind != elf::ET_EXEC || driver == Some(Driver::Lld)) {
        return Err(ReadError::Unsupported("expected GNU static CRT".into()));
    }
    let mut result = Vec::new();
    if !tables.is_empty() {
        if tables.len() != 2 || tables.iter().any(|id| dead.contains(id)) {
            return Err(ReadError::Unsupported("expected live clone table pair".into()));
        }
        let (owner, addr) = table(image, driver)?;
        result.extend(tables.into_iter().map(|id| (id, owner, addr)));
    }
    if let Some(id) = frame {
        let (index, s) = image
            .sections
            .iter()
            .enumerate()
            .find(|(_, s)| s.name == b".eh_frame")
            .ok_or("missing CRT frame terminator")?;
        // The unwind parser also requires a zero-length record here.
        let addr = s.size.checked_sub(4).and_then(|v| s.addr.checked_add(v)).ok_or("invalid CRT frame extent")?;
        result.push((id, index, addr));
    }
    Ok(result)
}
