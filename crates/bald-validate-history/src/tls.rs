use super::geometry;
use crate::{Elf, Error, GNU_RELRO, LOAD, Section, Segment, Unsupported, end};
use std::ops::Range;

fn find<'a>(elf: &Elf<'a>, name: &[u8]) -> Result<Section<'a>, Error> {
    elf.sections.iter().copied().find(|s| s.name == name).ok_or("missing TLS placement evidence".into())
}

/// Return the (load VA, retired prefix size) preceding .dynamic. Only
/// the new template may change any bytes in this writable load.
pub fn prefix(elf: &Elf<'_>, image: &[u8], previous: Option<(&Elf<'_>, &[u8])>) -> Result<Option<(u64, u64)>, Error> {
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
    preserved(image, raw, load, tls)?;
    Ok(Some((load.vaddr, dynamic.addr - load.vaddr)))
}

// Check the physical exception against the virtual template before
// exempting bytes. Reject wrapping and host-index truncation.
fn outside(load: &Segment, tls: &Section<'_>) -> Option<[Range<usize>; 2]> {
    let at = tls.addr.checked_sub(load.vaddr)?;
    if load.offset.checked_add(at)? != tls.offset || tls.size == 0 || at.checked_add(tls.size)? > load.filesz {
        return None;
    }
    let start = usize::try_from(load.offset).ok()?;
    let limit = usize::try_from(load.offset.checked_add(load.filesz)?).ok()?;
    let left = usize::try_from(tls.offset).ok()?;
    let right = usize::try_from(tls.offset.checked_add(tls.size)?).ok()?;
    Some([start..left, right..limit])
}

fn preserved(image: &[u8], raw: &[u8], load: &Segment, tls: &Section<'_>) -> Result<(), &'static str> {
    for span in outside(load, tls).ok_or("invalid moved TLS mapping")? {
        let bytes = image.get(span.clone()).ok_or("TLS range outside writable load")?;
        if raw.get(span) != Some(bytes) {
            return Err("unexplained bytes outside moved TLS template");
        }
    }
    Ok(())
}

#[cfg(kani)]
mod proofs {
    use super::{LOAD, Section, Segment, outside, preserved};

    fn load(vaddr: u64, offset: u64, filesz: u64) -> Segment {
        Segment { kind: LOAD, flags: 6, vaddr, offset, filesz, memsz: filesz, align: 4096 }
    }

    fn template(addr: u64, offset: u64, size: u64) -> Section<'static> {
        Section {
            name: b".tdata",
            kind: 1,
            flags: 0x403,
            addr,
            offset,
            size,
            align: 1,
            entsize: 0,
            link: 0,
            info: 0,
            data: &[],
        }
    }

    #[kani::proof]
    fn tls_exception_matches_only_the_mapped_template() {
        let p = load(kani::any(), kani::any(), kani::any());
        let t = template(kani::any(), kani::any(), kani::any());
        // The load selector already required a representable VA limit.
        kani::assume(p.vaddr.checked_add(p.filesz).is_some());
        let byte: usize = kani::any();
        let start = u128::from(p.offset);
        let limit = start + u128::from(p.filesz);
        let first = u128::from(t.offset);
        let stop = first + u128::from(t.size);
        let valid = limit <= usize::MAX as u128
            && start <= first
            && first < stop
            && stop <= limit
            && start + u128::from(t.addr) == first + u128::from(p.vaddr);
        let ranges = outside(&p, &t);
        assert!(ranges.is_some() == valid);
        if let Some([left, right]) = ranges {
            let at = byte as u128;
            assert!(left.contains(&byte) == (start <= at && at < first));
            assert!(right.contains(&byte) == (stop <= at && at < limit));
            kani::cover!(start > u32::MAX as u128 && right.contains(&byte), "wide suffix");
            kani::cover!(first == start && stop == limit, "no inactive bytes");
        }
        kani::cover!(limit > u128::from(u64::MAX), "overflow");
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn tls_move_retains_last_verified_value() {
        let p = load(0x1001, 1, 6);
        let (first, last, probe): (usize, usize, usize) = kani::any();
        kani::assume(1 <= first && first < last && last <= 7 && (1..7).contains(&probe));
        let t = template(0x1000 + first as u64, first as u64, (last - first) as u64);
        // At the probe, the predecessor holds either the checked original
        // byte or the last independently checked active initializer.
        let prior: [u8; 8] = kani::any();
        let next: [u8; 8] = kani::any();
        let verified: u8 = kani::any();
        kani::assume(prior[probe] == verified);
        let accepted = preserved(&next, &prior, &p, &t).is_ok();
        let mut allowed = true;
        for i in 1..7 {
            allowed &= (first <= i && i < last) || next[i] == prior[i];
        }
        assert!(accepted == allowed);
        if accepted && (probe < first || probe >= last) {
            assert!(next[probe] == verified);
        }
        kani::cover!(accepted && probe < first && verified != 0 && next[first] != prior[first], "retired prefix");
        kani::cover!(accepted && probe == last && verified != 0 && next[first] != prior[first], "retired suffix");
        kani::cover!(!accepted && probe == last && next[probe] != verified, "changed adjacent byte");
    }
}
