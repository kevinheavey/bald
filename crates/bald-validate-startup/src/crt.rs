//! GNU and LLD CRT markers. Empty transactional-memory tables contribute
//! no bytes, but references to both ends must resolve to the same address.
use crate::{Id, Placement};
use bald_validate_elf::{Elf, ReadError};
use bald_validate_invocation::Driver;
use object::elf;
use std::collections::BTreeSet;

fn table(image: &Elf<'_>, driver: Option<Driver>) -> Result<(usize, u64), ReadError> {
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
    if driver == Some(Driver::Lld) {
        let mut tables = image.sections.iter().enumerate().filter(|(_, s)| s.name == b".tm_clone_table");
        let (index, s) = tables.next().ok_or("missing empty clone table")?;
        if tables.next().is_some()
            || (s.kind, s.flags, s.size, s.align, s.link, s.info, s.entsize) != (elf::SHT_PROGBITS, 3, 0, 8, 0, 0, 0)
            || s.addr != value
            || s.offset.checked_sub(data.offset) != Some(value - data.addr)
        {
            return Err("wrong empty clone table placement".into());
        }
        return Ok((index, value));
    }
    if image.sections.iter().any(|s| s.name == b".tm_clone_table")
        || image.symbols.iter().any(|s| s.name == b"__TMC_LIST__")
    {
        return Err("unexpected retained clone table".into());
    }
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

// The hosted CRT uses local linker-generated labels. Verify the complete
// label, including its section owner. These values never drive placement.
fn anchors(image: &Elf<'_>, lld: bool) -> Result<(), ReadError> {
    let section = |name| image.sections.iter().enumerate().find(|(_, s)| s.name == name);
    for (name, owner) in [
        (b"_DYNAMIC".as_slice(), section(b".dynamic".as_slice())),
        (b"_GLOBAL_OFFSET_TABLE_", section(b".got.plt").or_else(|| section(b".got"))),
        (b"__GNU_EH_FRAME_HDR", if lld { None } else { section(b".eh_frame_hdr") }),
    ] {
        let mut labels = image.symbols.iter().filter(|s| s.name == name);
        let kind = if lld || name == b"__GNU_EH_FRAME_HDR" { elf::STT_NOTYPE } else { elf::STT_OBJECT };
        let vis = if lld { elf::STV_HIDDEN } else { elf::STV_DEFAULT };
        let actual = labels.next().map(|s| (s.bind, s.kind, s.vis, s.size, s.section, s.value));
        if actual != owner.map(|(i, s)| (elf::STB_LOCAL, kind, vis, 0, i, s.addr)) || labels.next().is_some() {
            return Err(format!("wrong hosted CRT anchor {}", String::from_utf8_lossy(name)).into());
        }
    }
    Ok(())
}

/// Derive the marker placements used by the ordinary relocation and
/// symbol checks. Only the matching empty crtbegin / crtend pair may
/// disappear. Never recover the target address from output symbols.
pub fn locate(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    driver: Option<Driver>,
    dead: &BTreeSet<Id>,
    hosted_replacement: bool,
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
    if (!tables.is_empty() || frame.is_some())
        && !crate::hosted(image)
        && (image.kind != elf::ET_EXEC || driver == Some(Driver::Lld))
    {
        return Err(ReadError::Unsupported("expected static GNU or hosted CRT".into()));
    }
    if tables.is_empty() && image.sections.iter().any(|s| s.name == b".tm_clone_table") {
        return Err("unexpected clone table".into());
    }
    let mut result = Vec::new();
    if !tables.is_empty() {
        if tables.len() != 2 || tables.iter().any(|id| dead.contains(id)) {
            return Err(ReadError::Unsupported("expected live clone table pair".into()));
        }
        let (owner, addr) = table(image, driver)?;
        if crate::hosted(image) && !image.symbols.is_empty() {
            anchors(image, driver == Some(Driver::Lld))?;
        }
        result.extend(tables.into_iter().map(|id| (id, owner, addr)));
    }
    if let Some(id) = frame {
        let (index, s) = image
            .sections
            .iter()
            .enumerate()
            .find(|(_, s)| s.name == b".eh_frame")
            .ok_or("missing CRT frame terminator")?;
        let lld = driver == Some(Driver::Lld);
        if hosted_replacement || lld {
            // A discarded terminator marker cannot remain a relocation target.
            let obj = &objects[id.0];
            if obj.relas.iter().any(|r| obj.symbols.get(r.symbol).is_some_and(|t| t.section == id.1)) {
                return Err(ReadError::Unsupported("referenced discarded CRT frame terminator".into()));
            }
        }
        let frame_size = if hosted_replacement {
            if driver != Some(Driver::Gnu) || !crate::hosted(image) {
                return Err(ReadError::Unsupported("expected a hosted GNU replacement".into()));
            }
            // Appended records overwrite the original terminator, but
            // __FRAME_END__ stays at its old address. The checked gap up
            // to the exception table is twice the cold size plus 256 KiB.
            let table =
                image.sections.iter().find(|t| t.name == b".gcc_except_table").ok_or("missing exception table")?;
            let doubled = table
                .addr
                .checked_sub(s.addr)
                .and_then(|n| n.checked_sub(0x4_0000))
                .ok_or("invalid hosted frame reserve")?;
            if !doubled.is_multiple_of(8) || doubled / 2 > s.size {
                return Err("invalid initial frame extent".into());
            }
            doubled / 2
        } else {
            s.size
        };
        let addr = frame_size.checked_sub(4).and_then(|v| s.addr.checked_add(v)).ok_or("invalid CRT frame extent")?;
        // LLD associates the discarded label with the surviving frame start.
        let addr = if lld { s.addr } else { addr };
        result.push((id, index, addr));
    }
    Ok(result)
}
