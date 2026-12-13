//! Evidence for retired ranges in re-placed images.
//! Active TLS bytes and relocation targets are checked separately.
use crate::{Elf, Error, GNU_RELRO, LOAD, Section, Segment, Unsupported, end};

fn find<'a>(elf: &Elf<'a>, name: &[u8]) -> Result<Section<'a>, Error> {
    elf.sections.iter().copied().find(|s| s.name == name).ok_or("missing TLS placement evidence".into())
}

/// Return the (load VA, retired prefix size) preceding .dynamic. Only
/// the new template may change any bytes in this writable load.
pub(super) fn prefix(
    elf: &Elf<'_>,
    image: &[u8],
    previous: Option<(&Elf<'_>, &[u8])>,
) -> Result<Option<(u64, u64)>, Error> {
    let Some(tls) = elf.sections.iter().find(|s| s.name == b".tdata" && s.size != 0) else {
        return Ok(None);
    };
    let limit = end(tls.addr, tls.size)?;
    if !elf.segments.iter().any(|p| {
        p.kind == GNU_RELRO && p.vaddr <= tls.addr && p.vaddr.checked_add(p.memsz).is_some_and(|end| limit <= end)
    }) {
        return Err("unprotected incremental TLS template".into());
    }
    let dynamic = find(elf, b".dynamic")?;
    if tls.addr < dynamic.addr {
        return Ok(None);
    }
    let Some((old, raw)) = previous else {
        return Err(Unsupported("moved TLS template requires prior image".into()));
    };
    let load = elf
        .segments
        .iter()
        .find(|p| {
            p.kind == LOAD && p.vaddr <= dynamic.addr && p.vaddr.checked_add(p.filesz).is_some_and(|end| limit <= end)
        })
        .ok_or("unmapped TLS template")?;
    let at = |s: Section<'_>| (s.addr, s.offset);
    let got = find(elf, b".got")?;
    let before = find(old, b".got")?;
    let prior = find(old, b".tdata")?;
    if !old.segments.iter().any(|p| geometry(p) == geometry(load))
        || at(dynamic) != at(find(old, b".dynamic")?)
        || at(got) != at(before)
        || end(got.addr, got.size)? != tls.addr
        || !got.size.is_multiple_of(8)
        || got.data.iter().any(|&v| v != 0)
        || before.size > 16384
        || prior.addr == load.vaddr && before.size != 16384
        || prior.addr != load.vaddr && prior.addr != end(before.addr, before.size)?
        || !(limit <= end(before.addr, before.size)? || (tls.addr, tls.size) == (prior.addr, prior.size))
    {
        return Err("invalid transfer of GOT reserve to TLS".into());
    }
    for gap in [load.offset..tls.offset, end(tls.offset, tls.size)?..end(load.offset, load.filesz)?] {
        let span = gap.start as usize..gap.end as usize;
        let bytes = image.get(span.clone()).ok_or("TLS range outside writable load")?;
        if raw.get(span) != Some(bytes) {
            return Err("unexplained bytes outside moved TLS template".into());
        }
    }
    Ok(Some((load.vaddr, dynamic.addr - load.vaddr)))
}

/// The last RELR table in a read-only load can change length without
/// resizing the load. Reuse its end only after establishing that this
/// was also the final table in the previous verified image. Even when
/// the table becomes empty its slot stays mapped.
pub(super) fn relr(
    elf: &Elf<'_>,
    image: &[u8],
    previous: Option<(&Elf<'_>, &[u8])>,
) -> Result<Option<(u64, u64)>, Error> {
    let Some((old, raw)) = previous else { return Ok(None) };
    let table = |s: &&Section<'_>| s.name == b".relr.dyn" && s.flags & 2 != 0;
    let (Some(s), Some(before)) = (elf.sections.iter().find(table), old.sections.iter().find(table)) else {
        return Ok(None);
    };
    let location = |s: &Section<'_>| (s.addr, s.offset, s.kind, s.flags, s.align, s.entsize);
    if location(s) != location(before) {
        return Ok(None);
    }
    let Some(p) = elf
        .segments
        .iter()
        .find(|p| p.kind == LOAD && p.flags == 4 && p.vaddr <= s.addr && s.addr - p.vaddr < p.filesz)
    else {
        return Ok(None);
    };
    let limit = end(p.offset, p.filesz)?;
    let follows = |t: &Section<'_>| t.flags & 2 != 0 && t.size != 0 && t.addr > s.addr && t.addr - p.vaddr < p.memsz;
    if !old.segments.iter().any(|q| geometry(q) == geometry(p))
        || old.sections.iter().any(follows)
        || elf.sections.iter().any(follows)
    {
        return Ok(None);
    }
    let start = end(s.offset, s.size)?;
    let remaining = limit.checked_sub(start).ok_or("RELR exceeds verified slot")?;
    let gap = start as usize..limit as usize;
    let spare = image.get(gap.clone()).ok_or("RELR exceeds verified slot")?;
    if raw.get(gap) != Some(spare) {
        // A new full link can reset all spare bytes. In that case the
        // ordinary fresh capacity and zero-fill checks must still pass.
        if s.size != 0 && spare.iter().all(|&b| b == 0) {
            return Ok(None);
        }
        return Err("unexplained retired RELR bytes".into());
    }
    Ok(Some((s.addr, remaining)))
}

fn geometry(p: &Segment) -> (u32, u32, u64, u64, u64, u64, u64) {
    (p.kind, p.flags, p.vaddr, p.offset, p.filesz, p.memsz, p.align)
}
