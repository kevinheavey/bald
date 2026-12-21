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

#[derive(Debug, Default)]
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
            Self::PageSize => f.write_str("--page_size=N must be either 1 or 65536"),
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

    fn get(&self, kind: Operand) -> Option<&'a str> {
        self.operands[kind as usize]
    }

    fn number(&self, operand: Operand, default: u64, invalid_numbers: &mut [bool; 4]) -> u64 {
        let i = operand as usize;
        let Some(text) = self.get(operand) else {
            return default;
        };
        // LLVM parses signed decimal without a leading plus, then converts to u64.
        if !text.starts_with('+')
            && let Ok(n) = text.parse::<i64>()
        {
            return n as u64;
        }
        // getInteger reports the error and returns zero. A malformed page
        // size therefore also fails the subsequent range check.
        invalid_numbers[i] = true;
        0
    }

    pub fn resolve(&self) -> Result<MemoryConfig, Errors<'_, 'a>> {
        let mut invalid_numbers = [false; 4];
        let heap = self.number(Operand::InitialHeap, 0, &mut invalid_numbers);
        let initial = NonZeroU64::new(self.number(Operand::InitialMemory, 0, &mut invalid_numbers));
        let max = NonZeroU64::new(self.number(Operand::MaxMemory, 0, &mut invalid_numbers));
        let page = match self.number(Operand::PageSize, 65536, &mut invalid_numbers) {
            1 => Some(PageSize::Byte),
            65536 => Some(PageSize::Standard),
            _ => None,
        };
        let maximum = match (self.fixed, max) {
            (true, Some(_)) => None,
            (_, Some(n)) => Some(Maximum::Bytes(n)),
            (true, None) => Some(Maximum::Fixed),
            (false, None) => Some(Maximum::Automatic),
        };
        match (page, maximum) {
            (Some(page), Some(maximum)) if !invalid_numbers.contains(&true) => {
                Ok(MemoryConfig { page, heap, initial, maximum })
            }
            _ => Err(Errors {
                requests: self,
                invalid_numbers,
                invalid_page: page.is_none(),
                conflicting_maximum: maximum.is_none(),
            }),
        }
    }
}

/// Only the rejected operands need formatting. Borrow their original spellings.
#[derive(Debug)]
pub struct Errors<'r, 'a> {
    requests: &'r Requests<'a>,
    invalid_numbers: [bool; 4],
    invalid_page: bool,
    conflicting_maximum: bool,
}

impl<'a> Errors<'_, 'a> {
    fn error(&self, kind: Operand) -> Option<Error<'a>> {
        if self.invalid_numbers[kind as usize]
            && let Some(text) = self.requests.get(kind)
        {
            return Some(Error::Number(kind, text));
        }
        None
    }

    pub fn diagnostics(self) -> impl Iterator<Item = Error<'a>> {
        [
            self.error(Operand::InitialHeap),
            self.error(Operand::InitialMemory),
            self.error(Operand::MaxMemory),
            self.error(Operand::PageSize),
            self.invalid_page.then_some(Error::PageSize),
            self.conflicting_maximum.then_some(Error::ConflictingMaximum),
        ]
        .into_iter()
        .flatten()
    }
}

#[cfg(test)]
mod tests;
