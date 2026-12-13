//! Static x86-64 GOT references. Prove the observed instruction uses the
//! resolved input target, directly or through an accounted-for GOT entry.
#![forbid(unsafe_code)]

pub mod fields;
mod instruction;
pub mod tls;

use bald_validate_elf::{Elf, Rela, Section};
use std::collections::BTreeSet;
use std::ops::Range;

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Unsupported(String),
    Contradiction(String),
}

pub const GOTTPOFF: u32 = 22;

pub fn is_got(kind: u32) -> bool {
    matches!(kind, 9 | GOTTPOFF | 41 | 42) // GOTPCREL, GOTPCRELX, REX_GOTPCRELX
}

pub fn generated(name: &[u8]) -> bool {
    matches!(name, b".got" | b".got.plt")
}

/// A static image has no resolver. Its GOT PLT header is three zero words.
#[derive(Debug, Default)]
pub struct Table<'a> {
    got: Option<Section<'a>>,
    plt: bool,
    incremental: bool,
    referenced: bool,
    dynamic_tls: bool,
    helper_reservation: bool,
    helper_removed: bool,
    slots: BTreeSet<usize>,
}

impl<'a> Table<'a> {
    /// Paired GD and TLSDESC inputs must use a verified dynamic TLS
    /// slot rather than a fixed displacement.
    pub fn client() -> Self {
        Self { dynamic_tls: true, ..Self::default() }
    }

    /// Check the generated metadata. Load permissions and RELRO are checked
    /// independently by the ELF mapping validator.
    pub fn new(out: &Elf<'a>, incremental: bool) -> Result<Self, Error> {
        Self::with_driver(out, incremental, false)
    }

    pub fn with_driver(out: &Elf<'a>, incremental: bool, gnu: bool) -> Result<Self, Error> {
        let mut got = None;
        let mut plt = None;
        let mut helper_reservation = false;
        for (index, &s) in out.sections.iter().enumerate().filter(|(_, s)| generated(s.name)) {
            if out.kind != 2 {
                return Err(Error::Unsupported("dynamic GOT".into()));
            }
            // GNU ld can reserve just one unused word for a GD
            // -fno-plt helper. No actual slot may use this reservation.
            let reserved = gnu && !incremental && s.name == b".got" && s.data == [0; 8] && s.entsize == 0;
            helper_reservation |= reserved;
            if s.kind != 1
                || s.flags != 3
                || s.align != 8
                || !s.addr.is_multiple_of(8)
                || s.size == 0
                || s.size != s.data.len() as u64
                || !s.size.is_multiple_of(8)
                || s.addr.checked_add(s.size).is_none()
                || s.entsize != if gnu && !reserved { 8 } else { 0 }
                || s.link != 0
                || s.info != 0
            {
                return Err(Error::Contradiction("invalid static GOT section".into()));
            }
            if s.name == b".got" {
                if got.replace(s).is_some() {
                    return Err(Error::Contradiction("duplicate .got".into()));
                }
            } else if s.data != [0; 24] || plt.replace((index, s.addr)).is_some() {
                return Err(Error::Contradiction("invalid or duplicate static .got.plt".into()));
            }
        }
        let mut names = out.symbols.iter().filter(|s| s.name == b"_GLOBAL_OFFSET_TABLE_");
        if let Some(s) = names.next() {
            let expected = if gnu { (0, 1, 0, 0) } else { (0, 0, 2, 0) };
            if (s.bind, s.kind, s.vis, s.size) != expected
                || Some((s.section, s.value)) != plt
                || names.next().is_some()
            {
                return Err(Error::Contradiction("wrong _GLOBAL_OFFSET_TABLE_ anchor".into()));
            }
        } else if plt.is_some() && !out.symbols.is_empty() {
            return Err(Error::Contradiction("missing _GLOBAL_OFFSET_TABLE_ anchor".into()));
        }
        if got.is_some() && plt.is_none() {
            return Err(Error::Contradiction("missing static .got.plt".into()));
        }
        Ok(Self { got, plt: plt.is_some(), incremental, helper_reservation, ..Self::default() })
    }

    /// A live local-exec TLS relocation can request the static GOT PLT
    /// anchor even though the instruction consumes no ordinary GOT slot.
    pub fn local_exec(&mut self) {
        self.referenced = true;
    }

    /// Check a live code relocation using the address of the *input* winner.
    /// The caller checks all bytes outside the returned instruction range and
    /// rejects overlap with any other field or rewrite.
    pub fn check(
        &mut self,
        original: &[u8],
        actual: &[u8],
        base: u64,
        r: &Rela,
        target: u64,
    ) -> Result<Range<usize>, Error> {
        let (range, reference) = instruction::check(original, actual, base, r)?;
        let observed = match reference {
            instruction::Reference::Direct(value) => value,
            instruction::Reference::Slot(address) => {
                let Some(got) = self.got else {
                    return Err(Error::Contradiction("missing .got for indirect reference".into()));
                };
                if !address.is_multiple_of(8) || !(got.addr..got.addr + got.size).contains(&address) {
                    return Err(Error::Contradiction(format!("invalid GOT slot at {address:#x}")));
                }
                let index = (address - got.addr) as usize;
                self.slots.insert(index / 8);
                u64::from_le_bytes(got.data[index..index + 8].try_into().unwrap())
            }
        };
        if observed != target {
            return Err(Error::Contradiction(format!(
                "GOT relocation type {} at {:#x}, symbol {}, expected target {target:#x}, found {observed:#x}",
                r.kind, r.offset, r.symbol
            )));
        }
        self.referenced = true;
        Ok(range)
    }

    /// The incremental linker reserves 16 KiB after rounding the used prefix
    /// up to 16 bytes. No nonzero spare entry is allowed.
    pub fn finish(self) -> Result<(), Error> {
        if self.plt && !self.referenced {
            return Err(Error::Contradiction("unrequested static GOT".into()));
        }
        if self.helper_reservation {
            if !self.helper_removed || !self.slots.is_empty() {
                return Err(Error::Contradiction("unexpected static TLS resolver word".into()));
            }
        } else if let Some(got) = self.got {
            let used = self.slots.len();
            let capacity = if self.incremental { used.next_multiple_of(2) + 2048 } else { used };
            if got.data.len() / 8 != capacity
                || self.slots.into_iter().ne(0..used)
                || got.data[used * 8..].iter().any(|&b| b != 0)
            {
                return Err(Error::Contradiction("unexplained GOT entries".into()));
            }
        }
        Ok(())
    }
}
