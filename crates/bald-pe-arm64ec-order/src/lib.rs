//! How an ARM64EC image orders its contributions, as lld-link's
//! `sortECChunks` and `mergeSections` do: in each code section, data first,
//! then ARM64, ARM64EC and x64 code, each machine's range starting a page;
//! in `.pdata`, the ARM64 records ahead of the x64 ones.
use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64EC, IMAGE_SCN_CNT_CODE, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_READ,
};
use bald_pe_write_plan::OutSec;
use bald_pe_write_types::{InputSectionRef, OutputSectionId};

/// A code-map range starts on a page of its own.
pub const RANGE_ALIGNMENT: u64 = 4096;

/// The code a contribution holds, in the order an ARM64EC code section lays
/// them out: lld-link's `chpe_range_type` order, after data.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Range {
    Data = 0,
    Arm64 = 1,
    Arm64Ec = 2,
    Amd64 = 3,
}

impl Range {
    /// What an input section of an object of `machine` with these
    /// characteristics holds (lld-link's `getArm64ECRangeType`).
    #[inline]
    pub const fn of(machine: u16, characteristics: u32) -> Self {
        if characteristics & IMAGE_SCN_MEM_EXECUTE == 0 {
            return Self::Data;
        }
        match chunk_machine(machine, characteristics) {
            IMAGE_FILE_MACHINE_AMD64 => Self::Amd64,
            IMAGE_FILE_MACHINE_ARM64EC => Self::Arm64Ec,
            _ => Self::Arm64,
        }
    }

    pub fn of_section(object: &CoffObject<'_>, section: usize) -> Self {
        Self::of(object.header.machine, object.sections[section].characteristics)
    }

    /// The code map's type bits, `None` for data, which no entry covers.
    #[inline]
    pub const fn code_map_type(self) -> Option<u32> {
        match self {
            Self::Data => None,
            Self::Arm64 => Some(0),
            Self::Arm64Ec => Some(1),
            Self::Amd64 => Some(2),
        }
    }
}

/// An input section's machine as lld-link's `SectionChunk::getMachine`
/// gives it: an ARM64EC object's `IMAGE_SCN_GPREL` section holds x64 code.
#[inline]
pub const fn chunk_machine(machine: u16, characteristics: u32) -> u16 {
    if bald_coff_types::is_arm64ec(machine) && characteristics & bald_coff_types::IMAGE_SCN_GPREL != 0 {
        IMAGE_FILE_MACHINE_AMD64
    } else {
        machine
    }
}

/// lld-link's `isCodeSection`: the output sections whose code is ordered.
#[inline]
pub const fn is_code_section(characteristics: u32) -> bool {
    let code = IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_EXECUTE;
    characteristics & code == code
}

/// Each contribution's range, for the offsets placement assigns next.
pub struct CodeRanges {
    ranges: Vec<Range>,
    /// Per output section: the range of its previous contribution, or `None`
    /// for an output section that is not code.
    previous: Vec<Option<Range>>,
}

impl CodeRanges {
    /// Sort `contributions` (input, output, key), stably, as lld-link sorts
    /// an ARM64EC image's chunks once sections are merged.
    pub fn order(
        objects: &[CoffObject<'_>],
        outsecs: &[OutSec],
        contributions: &mut [(InputSectionRef, OutputSectionId, u64)],
    ) -> Self {
        let previous: Vec<Option<Range>> =
            outsecs.iter().map(|out| is_code_section(out.chars).then_some(Range::Data)).collect();
        let pdata: Vec<bool> = outsecs.iter().map(|out| out.name == b".pdata").collect();
        let key = |&(input, out, _): &(InputSectionRef, OutputSectionId, u64)| {
            let object = &objects[input.object().index()];
            let section = &object.sections[input.section().index()];
            let rank = if previous[out.index()].is_some() {
                Range::of(object.header.machine, section.characteristics) as u8
            } else if pdata[out.index()] {
                u8::from(chunk_machine(object.header.machine, section.characteristics) == IMAGE_FILE_MACHINE_AMD64)
            } else {
                0
            };
            (out, rank)
        };
        contributions.sort_by_key(key);
        let ranges = contributions
            .iter()
            .map(|&(input, out, _)| {
                if previous[out.index()].is_some() {
                    Range::of_section(&objects[input.object().index()], input.section().index())
                } else {
                    Range::Data
                }
            })
            .collect();
        Self { ranges, previous }
    }

    /// Where contribution `index` of output `out` may start, after `size`
    /// bytes: a page boundary when its range differs from the previous one.
    #[inline]
    pub fn start(&mut self, index: usize, out: OutputSectionId, size: u64) -> u64 {
        let Some(previous) = &mut self.previous[out.index()] else {
            return size;
        };
        let range = self.ranges[index];
        if *previous == range {
            return size;
        }
        *previous = range;
        size.next_multiple_of(RANGE_ALIGNMENT)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ranges_follow_lld_link() {
        const X: u32 = IMAGE_SCN_MEM_EXECUTE;
        const GPREL: u32 = bald_coff_types::IMAGE_SCN_GPREL;
        assert_eq!(Range::of(IMAGE_FILE_MACHINE_ARM64EC, X), Range::Arm64Ec);
        assert_eq!(Range::of(IMAGE_FILE_MACHINE_ARM64EC, X | GPREL), Range::Amd64);
        assert_eq!(Range::of(IMAGE_FILE_MACHINE_AMD64, X), Range::Amd64);
        assert_eq!(Range::of(bald_coff_types::IMAGE_FILE_MACHINE_ARM64, X), Range::Arm64);
        assert_eq!(Range::of(IMAGE_FILE_MACHINE_ARM64EC, 0x40), Range::Data);
        assert!(Range::Data < Range::Arm64 && Range::Arm64 < Range::Arm64Ec && Range::Arm64Ec < Range::Amd64);
    }
}
