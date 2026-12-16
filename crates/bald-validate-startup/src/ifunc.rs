//! IFUNC symbols name resolver code. Check that references reach a distinct
//! IPLT entry and its relocated IGOT word, independent of the resolver's result.
use crate::{Bound, Id};
use bald_validate_elf::{Elf, ReadError, Rela, Section};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn boundary(name: &[u8]) -> bool {
    matches!(name, b"__rela_iplt_start" | b"__rela_iplt_end")
}

pub(crate) fn bound(image: &Elf<'_>, name: &[u8]) -> Result<Bound, ReadError> {
    let (section, s) = image
        .sections
        .iter()
        .enumerate()
        .find(|(_, s)| s.name == b".rela.iplt")
        .ok_or_else(|| ReadError::Unsupported("empty IPLT bounds".into()))?;
    if name == b"__rela_iplt_start" {
        return Ok(Bound { section, value: s.addr, alternate: None });
    }
    let value = s.addr.checked_add(s.size).ok_or("IPLT end overflow")?;
    // The GNU script may attach the end to the next section if adjacent.
    let alternate = image.sections.iter().position(|s| s.flags & 2 != 0 && s.size != 0 && s.addr == value);
    Ok(Bound { section, value, alternate })
}

pub fn generated(name: &[u8]) -> bool {
    matches!(name, b".iplt" | b".igot" | b".rela.iplt")
}

enum IpltSection {
    Plt,
    Got,
    Relocations,
}

fn section<'a>(image: &Elf<'a>, section: IpltSection) -> Result<Section<'a>, ReadError> {
    let (name, kind, flags, align, width) = match section {
        IpltSection::Plt => (b".iplt".as_slice(), elf::SHT_PROGBITS, 6, 16, 0),
        IpltSection::Got => (b".igot".as_slice(), elf::SHT_PROGBITS, 3, 8, 0),
        IpltSection::Relocations => (b".rela.iplt".as_slice(), elf::SHT_RELA, 2, 8, 24),
    };
    let mut found = image.sections.iter().filter(|s| s.name == name);
    let s = found.next().ok_or("incomplete static IPLT")?;
    if found.next().is_some()
        || (s.kind, s.flags, s.align, s.link, s.info, s.entsize) != (kind, flags, align, 0, 0, width)
        || s.size == 0
        || s.size != s.data.len() as u64
        || !s.addr.is_multiple_of(align)
        || s.addr.checked_add(s.size).is_none()
    {
        return Err(format!("invalid static {}", String::from_utf8_lossy(name)).into());
    }
    Ok(*s)
}

#[derive(Default)]
pub struct Table {
    // Separate aliases can have the same resolver. Consume one stub per
    // referenced winner, in order of first use for identical resolvers.
    unclaimed: BTreeMap<u64, Vec<u64>>,
    claimed: BTreeMap<Id, u64>,
    canonical: BTreeSet<Id>,
    pointers: BTreeMap<u64, (Id, u64)>,
    writes: BTreeMap<u64, u64>,
}

pub mod hosted;

const ENDBR64: [u8; 4] = [0xf3, 0x0f, 0x1e, 0xfa];

fn stub_targets(stub: &[u8; 16], address: u64, slot: u64, ibt: bool) -> bool {
    let start = match ibt {
        true if stub[..4] == ENDBR64 && stub[10..] == [0x90; 6] => 4,
        false if stub[6..] == [0x90; 10] => 0,
        _ => return false,
    };
    let jump = &stub[start..start + 6];
    let displacement = i32::from_le_bytes(jump[2..].try_into().unwrap());
    let next = address.checked_add(start as u64 + 6);
    jump[..2] == [0xff, 0x25] && next.and_then(|pc| pc.checked_add_signed(i64::from(displacement))) == Some(slot)
}

#[cfg(kani)]
#[kani::proof]
fn iplt_displacement_reaches_exactly_one_word_without_wraparound() {
    let (address, slot, delta): (u64, u64, i32) = kani::any();
    let ibt: bool = kani::any();
    let mut stub = [0x90; 16];
    let start = if ibt { 4 } else { 0 };
    if ibt {
        stub[..4].copy_from_slice(&ENDBR64);
    }
    stub[start..start + 2].copy_from_slice(&[0xff, 0x25]);
    stub[start + 2..start + 6].copy_from_slice(&delta.to_le_bytes());
    let next = i128::from(address) + if ibt { 10 } else { 6 };
    let target = next + i128::from(delta);
    let valid = stub_targets(&stub, address, slot, ibt);
    assert_eq!(valid, next <= i128::from(u64::MAX) && target == i128::from(slot));
    kani::cover!(valid && delta < 0, "negative displacement reaches its word");
    kani::cover!(valid && delta > 0, "positive displacement reaches its word");
}

impl Table {
    fn slots(
        &mut self,
        image: &Elf<'_>,
        plt: Section<'_>,
        got: Section<'_>,
        initializers: &[u8],
    ) -> Result<(), ReadError> {
        let ibt = bald_validate_elf::properties::ibt(image)?;
        let slots =
            plt.data.as_chunks::<16>().0.iter().zip(got.data.as_chunks::<8>().0).zip(initializers.as_chunks::<24>().0);
        for (index, ((stub, word), row)) in slots.enumerate().rev() {
            let slot = got.addr + index as u64 * 8;
            let address = plt.addr + index as u64 * 16;
            if !stub_targets(stub, address, slot, ibt) {
                return Err(format!("invalid IPLT instruction at {address:#x}").into());
            }
            // Every runtime write has symbol index zero, a unique destination,
            // and the same resolver as the initial value of that word.
            if row[..8] != slot.to_le_bytes()
                || row[8..16] != u64::from(elf::R_X86_64_IRELATIVE).to_le_bytes()
                || &row[16..] != word
            {
                return Err(format!("invalid IRELATIVE record for {slot:#x}").into());
            }
            let resolver = u64::from_le_bytes(*word);
            self.unclaimed.entry(resolver).or_default().push(address);
        }
        Ok(())
    }

    pub fn new(image: &Elf<'_>) -> Result<Self, ReadError> {
        let mut table = Self::default();
        if !image.sections.iter().any(|s| generated(s.name)) {
            return Ok(table);
        }
        if image.kind != elf::ET_EXEC {
            return Err(ReadError::Unsupported("dynamic IPLT".into()));
        }
        let plt = section(image, IpltSection::Plt)?;
        let got = section(image, IpltSection::Got)?;
        let rela = section(image, IpltSection::Relocations)?;
        let prefix = got.data.len().checked_mul(3).ok_or("IPLT extent overflow")?;
        if !plt.size.is_multiple_of(16)
            || plt.size / 16 * 8 != got.size
            || prefix > rela.data.len()
            || !rela.size.is_multiple_of(24)
        {
            return Err("wrong IPLT slot count".into());
        }
        let (initializers, pointers) = rela.data.split_at(prefix);
        table.slots(image, plt, got, initializers)?;
        for row in pointers.as_chunks::<24>().0 {
            let at = u64::from_le_bytes(row[..8].try_into().unwrap());
            let resolver = u64::from_le_bytes(row[16..].try_into().unwrap());
            if row[8..16] != u64::from(elf::R_X86_64_IRELATIVE).to_le_bytes()
                || table.writes.insert(at, resolver).is_some()
            {
                return Err("invalid or duplicate IRELATIVE pointer".into());
            }
        }
        Ok(table)
    }

    /// The caller obtains both the winner identity and the resolver address
    /// from the input symbol graph and independently established placements.
    pub fn resolve(
        &mut self,
        winner: Id,
        resolver: u64,
        base: u64,
        writable: bool,
        r: &Rela,
    ) -> Result<u64, ReadError> {
        // A direct use outside writable storage needs a stable address.
        // Otherwise startup also rewrites every writable function pointer.
        if writable && r.kind == elf::R_X86_64_64 && r.addend == 0 {
            let at = base.checked_add(r.offset).ok_or("IFUNC pointer overflow")?;
            if self.pointers.insert(at, (winner, resolver)).is_some() {
                return Err("duplicate IFUNC pointer".into());
            }
        } else if !writable && matches!(r.kind, elf::R_X86_64_64 | elf::R_X86_64_PC32 | elf::R_X86_64_PLT32) {
            self.canonical.insert(winner);
        } else {
            return Err(ReadError::Unsupported("unexpected IFUNC reference".into()));
        }
        self.claim(winner, resolver)
    }

    /// A SIZE-only use can reserve an entry without consuming its address.
    pub fn claim(&mut self, winner: Id, resolver: u64) -> Result<u64, ReadError> {
        if let Some(&address) = self.claimed.get(&winner) {
            return Ok(address);
        }
        let entry = self
            .unclaimed
            .get_mut(&resolver)
            .and_then(Vec::pop)
            .ok_or_else(|| format!("missing IPLT entry for resolver {resolver:#x}"))?;
        self.claimed.insert(winner, entry);
        Ok(entry)
    }

    pub fn finish(self) -> Result<usize, ReadError> {
        if self.unclaimed.values().any(|slots| !slots.is_empty()) {
            return Err("unexplained IPLT entries".into());
        }
        let mut writes = self.writes;
        let count = writes.len();
        for (at, (winner, resolver)) in self.pointers {
            if !self.canonical.contains(&winner) && writes.remove(&at) != Some(resolver) {
                return Err(format!("missing or incorrect IRELATIVE pointer at {at:#x}").into());
            }
        }
        if !writes.is_empty() {
            return Err("unexplained IRELATIVE pointer".into());
        }
        Ok(self.claimed.len() + count)
    }
}
