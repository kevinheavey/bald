//! wasm-ld reads the last joined operand of each numeric option after tokenization.
use super::{Maximum, MemoryConfig, PageSize};
use std::{fmt, num::NonZeroU64};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operand {
    InitialHeap,
    InitialMemory,
    MaxMemory,
    PageSize,
}

impl Operand {
    fn flag(self) -> &'static str {
        match self {
            Self::InitialHeap => "--initial-heap",
            Self::InitialMemory => "--initial-memory",
            Self::MaxMemory => "--max-memory",
            Self::PageSize => "--page-size",
        }
    }
}

#[derive(Default)]
pub struct Requests<'a> {
    operands: [Option<&'a str>; 4],
    fixed: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error<'a> {
    Number(Operand, &'a str),
    PageSize,
    ConflictingMaximum,
}
impl fmt::Display for Error<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Number(kind, text) => write!(f, "{}={text}: number expected, but got '{text}'", kind.flag()),
            Self::PageSize => f.write_str("memory page size must be 1 or 65536"),
            Self::ConflictingMaximum => f.write_str("--max-memory is incompatible with --no-growable-memory"),
        }
    }
}

impl<'a> Requests<'a> {
    pub fn set(&mut self, operand: Operand, value: &'a str) {
        self.operands[operand as usize] = Some(value);
    }

    pub fn fix_maximum(&mut self) {
        self.fixed = true;
    }

    fn number(&self, operand: Operand, default: u64) -> Result<u64, Error<'a>> {
        let Some(text) = self.operands[operand as usize] else { return Ok(default) };
        // lld/Common/Args.cpp parses a signed int64; the Wasm fields then
        // receive its unsigned representation. LLVM rejects a leading plus.
        if !text.starts_with('+')
            && let Ok(n) = text.parse::<i64>()
        {
            return Ok(n as u64);
        }
        Err(Error::Number(operand, text))
    }

    pub fn resolve(&self) -> Result<MemoryConfig, Error<'a>> {
        let heap = self.number(Operand::InitialHeap, 0)?;
        let initial = NonZeroU64::new(self.number(Operand::InitialMemory, 0)?);
        let max = NonZeroU64::new(self.number(Operand::MaxMemory, 0)?);
        let page = match self.number(Operand::PageSize, 65536)? {
            1 => PageSize::Byte,
            65536 => PageSize::Standard,
            _ => return Err(Error::PageSize),
        };
        let maximum = match (self.fixed, max) {
            (true, Some(_)) => return Err(Error::ConflictingMaximum),
            (_, Some(n)) => Maximum::Bytes(n),
            (true, None) => Maximum::Fixed,
            (false, None) => Maximum::Automatic,
        };
        Ok(MemoryConfig { page, heap, initial, maximum })
    }
}

#[cfg(kani)]
mod proofs;
