//! Check local GOT references against the resolved input target and any intervening GOT entry.
#![forbid(unsafe_code)]

pub mod fields;
use bald_validate_x86 as instruction;
pub mod tls;

use bald_validate_elf::{Elf, Rela, Section};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

pub type Error = instruction::Error;
pub const GOTTPOFF: u32 = instruction::GOTTPOFF;
pub fn is_gottpoff(kind: u32) -> bool {
    instruction::is_gottpoff(kind)
}
pub fn is_got(kind: u32) -> bool {
    instruction::is_got(kind)
}

pub fn generated(name: &[u8]) -> bool {
    matches!(name, b".got" | b".got.plt")
}

/// Original ELF type, then how the checked output consumes this field.
pub type Inventory = BTreeMap<u32, BTreeMap<&'static str, usize>>;

/// A static image has no resolver. Its GOT PLT header is three zero words.
#[derive(Debug, Default)]
pub struct Table<'a> {
    checked: Inventory,
    normalized: BTreeMap<u32, usize>,
    got: Option<Section<'a>>,
    anchor: Option<u64>,
    incremental: bool,
    extra_words: usize,
    referenced: bool,
    dynamic: bool,
    gnu: bool,
    pie: bool,
    local: BTreeMap<u64, (u64, bool)>,
    helper_reservation: bool,
    helper_removed: bool,
    slots: BTreeSet<usize>,
}

impl<'a> Table<'a> {
    fn record(&mut self, kind: u32, disposition: &'static str) {
        *self.checked.entry(kind).or_default().entry(disposition).or_default() += 1;
    }

    pub fn gc_edge(&mut self) {
        self.record(0, "gc_edge");
    }

    // Transfer normalized GOT and TLS counts back to the original ELF type.
    pub fn normalized(&mut self, source: u32, kind: u32, disposition: &'static str) {
        self.record(source, disposition);
        if kind != tls::TLSDESC_CALL {
            *self.normalized.entry(kind).or_default() += 1;
        }
    }

    pub fn inventory(&mut self, fields: usize) -> Result<Inventory, Error> {
        for (kind, n) in &self.normalized {
            let counts = self.checked.entry(*kind).or_default();
            let raw = counts.entry("field").or_default();
            *raw = raw.checked_sub(*n).ok_or_else(|| Error::Contradiction("missing normalized field".into()))?;
            counts.retain(|_, n| *n != 0);
        }
        self.checked.retain(|_, counts| !counts.is_empty());
        if self.checked.values().flat_map(|counts| counts.values()).sum::<usize>() != fields {
            return Err(Error::Contradiction("incomplete relocation inventory".into()));
        }
        Ok(std::mem::take(&mut self.checked))
    }

    /// The dispatch validator has checked the loader header and every
    /// imported slot. Retain the actual GOT base for large-model offsets.
    pub fn dispatch(mut self, image: &Elf<'_>, gnu: bool) -> Self {
        self.anchor = image.sections.iter().find(|s| s.name == b".got.plt").map(|s| s.addr);
        self.gnu = gnu;
        self
    }

    /// Require verified dynamic TLS slots for paired GD and TLSDESC inputs.
    pub fn client() -> Self {
        Self { dynamic: true, ..Self::default() }
    }

    /// Local GOT candidates. Client checks each PIE word's loader adjustment.
    pub fn client_with_locals(pie: bool, words: &BTreeMap<u64, u64>) -> Self {
        let local = words.iter().map(|(&site, &word)| (site, (word, false))).collect();
        Self { pie, local, ..Self::client() }
    }

    /// Check the generated metadata. Load permissions and RELRO are checked
    /// independently by the ELF mapping validator.
    pub fn new(out: &Elf<'a>, incremental: bool) -> Result<Self, Error> {
        Self::with_driver(out, incremental, false)
    }

    pub fn with_driver(out: &Elf<'a>, incremental: bool, gnu: bool) -> Result<Self, Error> {
        Self::executable(out, incremental, gnu, false)
    }

    pub fn executable(out: &Elf<'a>, incremental: bool, gnu: bool, pie: bool) -> Result<Self, Error> {
        let mut header = [0; 24];
        if pie {
            let dynamic = out
                .sections
                .iter()
                .find(|s| s.name == b".dynamic")
                .ok_or_else(|| Error::Contradiction("missing PIE dynamic table".into()))?;
            header[..8].copy_from_slice(&dynamic.addr.to_le_bytes());
        }
        let mut got = None;
        let mut plt = None;
        let mut helper_reservation = false;
        for (index, &s) in out.sections.iter().enumerate().filter(|(_, s)| generated(s.name)) {
            if out.kind != if pie { 3 } else { 2 } {
                return Err(Error::Unsupported("dynamic GOT".into()));
            }
            // GNU ld can reserve just one unused word for a GD
            // -fno-plt helper. No actual slot may use this reservation.
            let reserved = !pie && gnu && !incremental && s.name == b".got" && s.data == [0; 8] && s.entsize == 0;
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
                return Err(Error::Contradiction("invalid GOT section".into()));
            }
            if s.name == b".got" {
                if got.replace(s).is_some() {
                    return Err(Error::Contradiction("duplicate .got".into()));
                }
            } else if s.data != header || plt.replace((index, s.addr)).is_some() {
                return Err(Error::Contradiction("invalid or duplicate .got.plt".into()));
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
            return Err(Error::Contradiction("missing .got.plt".into()));
        }
        // The layout independently accounts for the complete .data.rel.ro.
        // Its incremental spare is included in .got. Truncate to a quarter
        // of the section, then round up separately to a pair of words.
        let extra_words = out
            .sections
            .iter()
            .find(|s| s.name == b".data.rel.ro" && s.flags & 2 != 0)
            .map_or(0, |s| (s.data.len() / 4).div_ceil(16) * 2);
        Ok(Self {
            gnu,
            pie,
            got,
            anchor: plt.map(|(_, address)| address),
            incremental,
            extra_words,
            helper_reservation,
            ..Self::default()
        })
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
        self.check_next(&mut instruction::Code::new(original), actual, base, r, target)
    }

    fn check_next(
        &mut self,
        code: &mut instruction::Code<'_>,
        actual: &[u8],
        base: u64,
        r: &Rela,
        target: u64,
    ) -> Result<Range<usize>, Error> {
        let (range, reference) = instruction::check(code, actual, base, r)?;
        self.record(
            r.kind,
            match reference {
                instruction::Reference::Slot(_) => "got_slot",
                instruction::Reference::Immediate(_) => "immediate",
                instruction::Reference::Direct(_) => "direct",
            },
        );
        let observed = match reference {
            // The thread displacement is invariant under load bias. A
            // PIE-local slot, on the other hand, has a RELATIVE write.
            instruction::Reference::Slot(_) if self.pie && is_gottpoff(r.kind) => {
                return Err(Error::Contradiction("rebased GOT slot for a TLS displacement".into()));
            }
            // Equal unbiased bits do not make a register immediate
            // equivalent to a pointer adjusted by the PIE's load bias.
            instruction::Reference::Immediate(_) if self.pie && !is_gottpoff(r.kind) => {
                return Err(Error::Contradiction("absolute GOT relaxation in PIE".into()));
            }
            instruction::Reference::Direct(value) | instruction::Reference::Immediate(value) => value,
            instruction::Reference::Slot(address) => self.slot(address)?,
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

    pub fn anchor(&self) -> Option<u64> {
        self.anchor
    }

    fn slot(&mut self, address: u64) -> Result<u64, Error> {
        if self.dynamic {
            let (word, used) = self
                .local
                .get_mut(&address)
                .ok_or_else(|| Error::Contradiction(format!("not a local GOT slot at {address:#x}")))?;
            *used = true;
            return Ok(*word);
        }
        let Some(got) = self.got else {
            return Err(Error::Contradiction("missing .got for indirect reference".into()));
        };
        if !address.is_multiple_of(8) || !(got.addr..got.addr + got.size).contains(&address) {
            return Err(Error::Contradiction(format!("invalid GOT slot at {address:#x}")));
        }
        let index = (address - got.addr) as usize;
        self.slots.insert(index / 8);
        Ok(u64::from_le_bytes(got.data[index..index + 8].try_into().unwrap()))
    }

    /// Only consumed slots are loader sites. Spare capacity is checked separately.
    pub fn rebases(&self) -> Vec<(u64, u64)> {
        let Some(got) = self.got.filter(|_| self.pie) else { return Vec::new() };
        self.slots
            .iter()
            .map(|i| {
                let offset = i * 8;
                (got.addr + offset as u64, u64::from_le_bytes(got.data[offset..offset + 8].try_into().unwrap()))
            })
            .collect()
    }

    /// The incremental linker reserves 16 KiB after rounding the used prefix
    /// up to 16 bytes, plus any .data.rel.ro spare. All spare entries must be zero.
    pub fn finish(self) -> Result<(), Error> {
        if self.local.values().any(|&(_, used)| !used) {
            return Err(Error::Contradiction("unreferenced local client GOT slot".into()));
        }
        if !self.dynamic && self.anchor.is_some() && !self.referenced {
            return Err(Error::Contradiction("unrequested static GOT".into()));
        }
        if self.helper_reservation {
            if !self.helper_removed || !self.slots.is_empty() {
                return Err(Error::Contradiction("unexpected static TLS resolver word".into()));
            }
        } else if let Some(got) = self.got {
            let used = self.slots.len();
            let capacity = if self.incremental { used.next_multiple_of(2) + 2048 + self.extra_words } else { used };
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
