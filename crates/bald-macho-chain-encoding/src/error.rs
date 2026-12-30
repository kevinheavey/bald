//! Why the pointers of an image cannot be chained.

use crate::{IMPORT_LIMIT, Unfit};
use std::fmt;

/// Why a segment's fixups cannot be chained.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChainError {
    Pages(u64),
    Start(u64),
    Stride { at: u64, following: u64, stride: u64 },
    Straddles(u64),
    Far { next: u64, limit: u64 },
    Record,
    Outside(u64),
    Target(Unfit),
}

impl ChainError {
    /// Whether the input is at fault rather than the layout.
    pub fn unsupported(self) -> bool {
        matches!(self, Self::Pages(_) | Self::Start(_) | Self::Straddles(_) | Self::Far { .. } | Self::Target(_))
    }
}

impl fmt::Display for ChainError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Pages(pages) => write!(f, "segment fixups span {pages} chained-fixup pages, exceeding u16"),
            Self::Start(first) => {
                write!(f, "chained-fixup page start {first:#x} collides with dyld's reserved values")
            }
            Self::Stride { at, following, stride } => write!(
                f,
                "chained fixups at {at:#x} and {following:#x} overlap or are not a multiple of {stride} bytes apart"
            ),
            Self::Straddles(offset) => write!(
                f,
                "chained fixup at {offset:#x} straddles a page boundary; \
                 stop packing structs containing pointers or link with -no_fixup_chains"
            ),
            Self::Far { next, limit } => {
                write!(f, "chained-fixup stride {next} exceeds the `next` field (limit {limit:#x})")
            }
            Self::Record => f.write_str("missing prepared chained-import record"),
            Self::Outside(offset) => write!(f, "fixup at {offset:#x} lies outside the image"),
            Self::Target(unfit) => unfit.fmt(f),
        }
    }
}

/// Why the fixups cannot be described.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlanError {
    End { offset: u64, size: u64 },
    Owners(u64),
    Import { import: usize, count: usize },
    Records,
    Before(u64),
    Left { left: usize, count: usize },
    Names,
    Ordinal(i64),
    Chain(ChainError),
}

impl PlanError {
    /// Whether the input is at fault rather than the layout.
    pub fn unsupported(self) -> bool {
        match self {
            Self::Records | Self::Names | Self::Ordinal(_) => true,
            Self::Chain(error) => error.unsupported(),
            Self::End { .. } | Self::Owners(_) | Self::Import { .. } | Self::Before(_) | Self::Left { .. } => false,
        }
    }
}

impl fmt::Display for PlanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::End { offset, size } => {
                write!(f, "chained-fixup segment {offset:#x}+{size:#x} overflows its address range")
            }
            Self::Owners(offset) => write!(f, "fixup at {offset:#x} belongs to overlapping segment spans"),
            Self::Import { import, count } => {
                write!(f, "chained bind names import {import}, but only {count} imports exist")
            }
            Self::Records => {
                write!(f, "more than {IMPORT_LIMIT} chained imports exceed the pointer format's limit")
            }
            Self::Before(offset) => write!(f, "chained fixup at {offset:#x} lies outside every segment span"),
            Self::Left { left, count } => {
                write!(f, "{left} of {count} chained fixups lie outside every segment span and would never be applied")
            }
            Self::Names => f.write_str("chained-import symbol strings exceed 4 GiB"),
            Self::Ordinal(ordinal) => write!(f, "dylib ordinal {ordinal} does not fit a chained import"),
            Self::Chain(error) => error.fmt(f),
        }
    }
}
