//! Evidence for a gap between placed contributions. An earlier image
//! can explain bytes only at the identical file and virtual position.
use bald_validate_elf::Section;
use std::ops::Range;

#[derive(Clone, Copy)]
pub enum Slot<'a> {
    NoHistory,
    Moved,
    Same(&'a [u8]),
}

impl<'a> Slot<'a> {
    pub fn find(current: &Section<'_>, previous: Option<&[Section<'a>]>) -> Self {
        let Some(sections) = previous else { return Self::NoHistory };
        let same = |s: &Section<'_>| {
            (s.name, s.addr, s.offset, s.flags, s.kind)
                == (current.name, current.addr, current.offset, current.flags, current.kind)
        };
        match sections.iter().position(same) {
            Some(i) => Self::Same(sections[i].data),
            None => Self::Moved,
        }
    }

    pub fn check(&self, family: &[u8], data: &[u8], range: Range<usize>) -> Result<(), GapError> {
        self.check_range(family, data, range)
    }

    // Match on a copy of the slot. The only payload is a shared slice.
    fn check_range(self, family: &[u8], data: &[u8], range: Range<usize>) -> Result<(), GapError> {
        let gap = data.get(range.clone()).ok_or(GapError::Unexplained)?;
        if gap.iter().all(|&b| b == 0) {
            return Ok(());
        }
        if family != b".rodata" && family != b".data" {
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

#[test]
fn ranges_must_fit_the_current_section_too() {
    let previous = Slot::Same(b"abcd");
    assert!(previous.check(b".data", b"ab", 0..2).is_ok());
    assert!(matches!(previous.check(b".data", b"ab", 0..3), Err(GapError::Unexplained)));
    assert!(matches!(previous.check(b".data", b"ab", 3..3), Err(GapError::Unexplained)));
}
