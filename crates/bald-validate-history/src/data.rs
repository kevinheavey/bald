//! Evidence for a gap between placed contributions. An earlier image
//! can explain bytes only at the identical file and virtual position.
use bald_validate_elf::Section;
use std::ops::Range;

pub enum Slot<'a> {
    NoHistory,
    Moved,
    Same(&'a [u8]),
}

impl<'a> Slot<'a> {
    pub fn find(current: &Section<'_>, previous: Option<&[Section<'a>]>) -> Self {
        let Some(sections) = previous else { return Self::NoHistory };
        for s in sections {
            if (s.name, s.addr, s.offset, s.flags, s.kind)
                == (current.name, current.addr, current.offset, current.flags, current.kind)
            {
                return Self::Same(s.data);
            }
        }
        Self::Moved
    }

    pub fn check(&self, family: &[u8], data: &[u8], range: Range<usize>) -> Result<(), GapError> {
        let gap = data.get(range.clone()).ok_or(GapError::Unexplained)?;
        if gap.iter().all(|&b| b == 0) {
            return Ok(());
        }
        if !matches!(family, b".rodata" | b".data") {
            return Err(GapError::Unexplained);
        }
        match self {
            Self::NoHistory => Err(GapError::MissingHistory),
            Self::Same(old) if old.get(range) == Some(gap) => Ok(()),
            Self::Moved | Self::Same(_) => Err(GapError::Unexplained),
        }
    }
}

pub enum GapError {
    MissingHistory,
    Unexplained,
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(13)]
fn an_inactive_byte_cannot_acquire_a_new_value() {
    // At any verified predecessor the probe contains the last live
    // value, or zero after a reset. Vary all other bytes independently.
    let origin: u8 = kani::any();
    let reset: bool = kani::any();
    let (lo, probe, hi, len): (usize, usize, usize, usize) = kani::any();
    kani::assume(lo <= probe && probe < hi && hi <= 4 && len <= 4);
    let mut before: [u8; 4] = kani::any();
    before[probe] = if reset { 0 } else { origin };
    let after: [u8; 4] = kani::any();
    let present: bool = kani::any();
    let family: &[u8] = if kani::any() {
        b".data"
    } else if kani::any() {
        b".rodata"
    } else {
        b".data.rel.ro"
    };
    let current = Section {
        name: family,
        kind: 1,
        flags: if family == b".rodata" { 2 } else { 3 },
        addr: kani::any(),
        offset: kani::any(),
        data: &after,
        size: 4,
        align: 1,
        entsize: 0,
        info: 0,
        link: 0,
    };
    let old = Section {
        name: if kani::any() { family } else { b".bald.data" },
        addr: kani::any(),
        offset: kani::any(),
        kind: kani::any(),
        flags: kani::any(),
        size: len as u64,
        data: &before[..len],
        ..current
    };
    let prior = [old];
    let slot = Slot::find(&current, present.then_some(&prior));
    let accepted = slot.check(family, &after, lo..hi).is_ok();

    let mut all_zero = true;
    let mut same = true;
    for i in lo..hi {
        all_zero &= after[i] == 0;
        same &= after[i] == before[i];
    }
    let retained = present
        && family != b".data.rel.ro"
        && len >= hi
        && old.name == family
        && old.addr == current.addr
        && old.offset == current.offset
        && old.kind == current.kind
        && old.flags == current.flags
        && same;
    assert!(accepted == (all_zero || retained));
    if accepted && after[probe] != 0 {
        assert!(present && !reset && after[probe] == origin);
    }
    kani::cover!(!present && accepted, "clean base");
    kani::cover!(accepted && lo != 0 && after[probe] != 0, "retained interior byte");
    kani::cover!(retained && reset && !all_zero, "zero preserved beside retained data");
    kani::cover!(accepted && !reset && before[probe] != 0 && all_zero && present, "whole gap cleared");
}

#[test]
fn ranges_must_fit_the_current_section_too() {
    let previous = Slot::Same(b"abcd");
    assert!(previous.check(b".data", b"ab", 0..2).is_ok());
    assert!(matches!(previous.check(b".data", b"ab", 0..3), Err(GapError::Unexplained)));
    assert!(matches!(previous.check(b".data", b"ab", 3..3), Err(GapError::Unexplained)));
}
