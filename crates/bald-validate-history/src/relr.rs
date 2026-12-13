//! A terminal RELR table can change length without resizing the load.
//! The caller validates the active records separately against this link's
//! inputs, and supplies only predecessors verified with the same profile.
use crate::{Elf, Error, LOAD, Section, Segment, geometry};

#[cfg(any(test, kani))]
mod proofs;

fn terminal<'a>(elf: &'a Elf<'_>, s: &Section<'_>) -> Option<&'a Segment> {
    let p = elf
        .segments
        .iter()
        .find(|p| p.kind == LOAD && p.flags == 4 && p.vaddr <= s.addr && s.addr - p.vaddr < p.filesz)?;
    let follows = |t: &Section<'_>| t.flags & 2 != 0 && t.size != 0 && t.addr > s.addr && t.addr - p.vaddr < p.memsz;
    (!elf.sections.iter().any(follows)).then_some(p)
}

fn table<'e, 'a>(elf: &'e Elf<'a>) -> Option<&'e Section<'a>> {
    elf.sections.iter().find(|s| s.name == b".relr.dyn" && s.flags & 2 != 0)
}

fn same_slot(old: &Elf<'_>, s: &Section<'_>, load: &Segment) -> bool {
    let Some(before) = table(old) else { return false };
    let location = |s: &Section<'_>| (s.addr, s.offset, s.kind, s.flags, s.align, s.entsize);
    location(s) == location(before) && terminal(old, before).is_some_and(|p| geometry(p) == geometry(load))
}

// The exact half-open suffix of this load, with file and virtual
// coordinates checked before either image is sliced.
fn tail(p: &Segment, addr: u64, offset: u64, size: u64) -> Option<std::ops::Range<usize>> {
    let displacement = addr.checked_sub(p.vaddr)?;
    if displacement >= p.filesz || p.offset.checked_add(displacement)? != offset {
        return None;
    }
    let start = usize::try_from(offset.checked_add(size)?).ok()?;
    let limit = usize::try_from(p.offset.checked_add(p.filesz)?).ok()?;
    (start <= limit).then_some(start..limit)
}

// A fresh full link also resets the capacity. Never accept a partially
// cleared tail, or infer a new slot from an empty header.
fn admit(active: u64, remaining: u64, inherited: bool, cleared: bool) -> bool {
    inherited || (active != 0 && active.checked_add(0x10000) == Some(remaining) && cleared)
}

fn checked_tail(active: u64, spare: &[u8], previous: Option<&[u8]>) -> bool {
    let inherited = previous == Some(spare);
    admit(active, spare.len() as u64, inherited, !inherited && spare.iter().all(|&b| b == 0))
}

/// Return the verified table address and trailing capacity. A nonterminal
/// table must pass the caller's ordinary fresh placement and zero-fill checks.
pub fn slot(elf: &Elf<'_>, image: &[u8], previous: Option<(&Elf<'_>, &[u8])>) -> Result<Option<(u64, u64)>, Error> {
    let Some(s) = table(elf) else { return Ok(None) };
    let load = terminal(elf, s);
    let prior = previous.filter(|(old, _)| load.is_some_and(|p| same_slot(old, s, p)));
    if s.size == 0 && prior.is_none() {
        return Err("empty RELR table requires prior slot".into());
    }
    let Some(p) = load else { return Ok(None) };
    let gap = tail(p, s.addr, s.offset, s.size).ok_or("invalid RELR slot mapping")?;
    let spare = image.get(gap.clone()).ok_or("RELR exceeds verified slot")?;
    let old = prior.and_then(|(_, raw)| raw.get(gap));
    if !checked_tail(s.size, spare, old) {
        return Err(if old.is_some() {
            "unexplained retired RELR bytes"
        } else {
            "invalid incremental spare after .relr.dyn"
        }
        .into());
    }
    Ok(Some((s.addr, spare.len() as u64)))
}
