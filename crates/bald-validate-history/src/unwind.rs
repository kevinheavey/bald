use crate::{Elf, Error, LOAD, Section, Unsupported, end};
use std::ops::Range;

fn gap(offset: u64, size: u64, limit: u64, len: usize) -> Option<Range<usize>> {
    let start = offset.checked_add(size)?;
    (start <= limit && limit <= len as u64).then_some(start as usize..limit as usize)
}

// A clear gap starts a new history. Otherwise every byte, including
// zeros, must agree with the predecessor at the same file offset.
fn explained(
    header: &Section<'_>,
    frame: &Section<'_>,
    image: &[u8],
    range: Range<usize>,
    previous: Option<(&[Section<'_>], &[u8])>,
) -> bool {
    let bytes = &image[range.clone()];
    if bytes.iter().all(|&b| b == 0) {
        return true;
    }
    let Some((sections, raw)) = previous else { return false };
    raw.get(range) == Some(bytes)
        && [header, frame].iter().all(|s| {
            sections
                .iter()
                .any(|t| (t.name, t.addr, t.offset, t.kind, t.flags) == (s.name, s.addr, s.offset, s.kind, s.flags))
        })
}

/// The active table and FDEs are checked separately. Shrinking a search
/// table can leave its final rows in place beyond the advertised length.
/// Require exact identity with the prior verified range in that case.
pub fn frame_spare(elf: &Elf<'_>, image: &[u8], previous: Option<(&Elf<'_>, &[u8])>) -> Result<(), Error> {
    let section = |name: &[u8]| elf.sections.iter().find(|s| s.name == name).ok_or("missing incremental frame section");
    let h = section(b".eh_frame_hdr")?;
    let f = section(b".eh_frame")?;
    let rows = gap(h.offset, h.size, f.offset, image.len()).ok_or("invalid incremental frame gap")?;
    let evidence = previous.map(|(old, raw)| (old.sections.as_slice(), raw));
    if !explained(h, f, image, rows, evidence) {
        if previous.is_none() {
            return Err(Unsupported("inactive unwind rows require prior image".into()));
        }
        return Err("unexplained retired unwind rows".into());
    }
    let stop = end(f.offset, f.size)?;
    let load = elf
        .segments
        .iter()
        .find(|p| p.kind == LOAD && p.offset <= h.offset && p.offset.checked_add(p.filesz).is_some_and(|e| e >= stop))
        .ok_or("missing unwind load")?;
    let limit = end(load.offset, load.filesz)?;
    let tail = gap(f.offset, f.size, limit, image.len()).ok_or("invalid incremental frame spare")?;
    if f.offset < end(h.offset, 0x10000 + 24)? || limit < end(f.offset, 0x40000)? || image[tail].iter().any(|&v| v != 0)
    {
        return Err("invalid incremental frame spare".into());
    }
    Ok(())
}

#[cfg(kani)]
#[kani::proof]
fn unwind_gap_covers_exactly_the_inactive_interval() {
    let (base, size, limit, len, at): (u64, u64, u64, usize, usize) = kani::any();
    let expected = u128::from(base) + u128::from(size);
    let valid = expected <= u128::from(limit) && u128::from(limit) <= len as u128;
    let range = gap(base, size, limit, len);
    assert_eq!(range.is_some(), valid);
    if let Some(r) = range {
        assert!(r.start <= r.end && r.end <= len);
        assert_eq!(r.contains(&at), (at as u128) >= expected && (at as u128) < u128::from(limit));
        kani::cover!(r.start == at && r.len() == 1, "single inactive byte");
    }
    kani::cover!(expected > u128::from(u64::MAX), "overflow refused");
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(10)]
fn retired_unwind_rows_preserve_the_last_checked_byte() {
    // At an arbitrary point in a verified history, a byte was either
    // last supplied by a checked active row or has since been cleared.
    let origin: u8 = kani::any();
    let (lo, at, hi, old_end, len): (usize, usize, usize, usize, usize) = kani::any();
    kani::assume(lo <= at && at < hi && hi <= 8 && old_end <= hi && len <= 8);
    let cleared = old_end <= at && kani::any();
    let mut before: [u8; 8] = kani::any();
    before[at] = if cleared { 0 } else { origin };
    let after: [u8; 8] = kani::any();
    // Use distinct one-byte section names here. The native test and
    // frame_spare select the actual ELF names before checking this predicate.
    let header = Section {
        name: b"h",
        kind: 1,
        flags: 2,
        addr: kani::any(),
        offset: 0,
        size: lo as u64,
        align: 4,
        entsize: 0,
        info: 0,
        link: 0,
        data: &[],
    };
    let frame = Section { name: b"f", addr: kani::any(), offset: hi as u64, ..header };
    let old_header = Section {
        name: if kani::any() { header.name } else { b"x" },
        addr: kani::any(),
        offset: kani::any(),
        size: old_end as u64,
        kind: kani::any(),
        flags: kani::any(),
        ..header
    };
    let old_frame = Section { addr: kani::any(), offset: kani::any(), ..frame };
    let sections = [old_header, old_frame];
    let prior: bool = kani::any();
    let evidence = prior.then_some((sections.as_slice(), &before[..len]));
    let range = gap(header.offset, header.size, frame.offset, after.len()).unwrap();
    let ok = explained(&header, &frame, &after, range, evidence);

    let same = old_header.name == header.name
        && old_header.kind == 1
        && old_header.flags == 2
        && old_header.addr == header.addr
        && old_header.offset == 0
        && old_frame.addr == frame.addr
        && old_frame.offset == hi as u64;
    let mut zero = true;
    let mut copied = prior && same && len >= hi;
    for i in lo..hi {
        zero &= after[i] == 0;
        copied &= before[i] == after[i];
    }
    assert_eq!(ok, zero || copied);
    if ok && after[at] != 0 {
        assert!(prior && same && !cleared && after[at] == origin);
    }
    kani::cover!(ok && !prior, "clean base");
    kani::cover!(ok && after[at] != 0 && at < old_end, "newly retired");
    kani::cover!(ok && after[at] != 0 && old_end <= at, "already inactive");
    kani::cover!(ok && zero && prior && before[at] != 0, "clear old rows");
    kani::cover!(
        !ok && cleared && after[at] == origin && origin != 0 && prior && same && len == 8,
        "reject resurrection after a clear"
    );
}
