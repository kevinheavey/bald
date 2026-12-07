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

    pub fn resolve(&self) -> Result<MemoryConfig, Errors<'_, 'a>> {
        let mut invalid_numbers = [false; 4];
        let mut number = |operand: Operand, default| {
            let i = operand as usize;
            let Some(text) = self.operands[i] else { return default };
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
        };
        let heap = number(Operand::InitialHeap, 0);
        let initial = NonZeroU64::new(number(Operand::InitialMemory, 0));
        let max = NonZeroU64::new(number(Operand::MaxMemory, 0));
        let page = match number(Operand::PageSize, 65536) {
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
    pub fn diagnostics(self) -> impl Iterator<Item = Error<'a>> {
        [Operand::InitialHeap, Operand::InitialMemory, Operand::MaxMemory, Operand::PageSize]
            .into_iter()
            .filter_map(move |kind| {
                let i = kind as usize;
                self.requests.operands[i].filter(|_| self.invalid_numbers[i]).map(|text| Error::Number(kind, text))
            })
            .chain(self.invalid_page.then_some(Error::PageSize))
            .chain(self.conflicting_maximum.then_some(Error::ConflictingMaximum))
    }
}

#[cfg(kani)]
mod proofs;
