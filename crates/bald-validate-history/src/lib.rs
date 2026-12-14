//! Evidence for inactive ranges in re-placed ELF images.
#![forbid(unsafe_code)]

use bald_validate_elf::ReadError::{Malformed as Contradiction, Unsupported};
use bald_validate_elf::{Elf, ReadError as Error, Section, Segment};

pub mod anchors;
pub mod data;
pub mod forward;
pub mod relr;
pub mod tls;
pub mod unwind;

const LOAD: u32 = 1;
const GNU_RELRO: u32 = 0x6474_e552;

fn end(start: u64, len: u64) -> Result<u64, Error> {
    start.checked_add(len).ok_or_else(|| Contradiction(format!("address overflow at {start:#x} + {len:#x}")))
}

fn geometry(p: &Segment) -> (u32, u32, u64, u64, u64, u64, u64) {
    (p.kind, p.flags, p.vaddr, p.offset, p.filesz, p.memsz, p.align)
}
