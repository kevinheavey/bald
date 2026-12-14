//! x86-64 PIE contract for a loader that applies RELA and RELR before
//! entering the program, without imports, interposition or an interpreter.
//! This checks the artifact, not whether a kernel invokes such a loader.
#![forbid(unsafe_code)]

mod dynamic;
pub mod writes;

use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError, Rela, Section};
use object::elf;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mode {
    Rela,
    Relr,
}

/// Output sections whose contents are checked here instead of by the
/// ordinary contribution checker.
pub fn generated(name: &[u8]) -> bool {
    matches!(name, b".dynstr" | b".dynsym" | b".dynamic" | b".hash" | b".gnu.hash" | b".rela.dyn" | b".relr.dyn")
}

fn word(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().unwrap())
}

/// Check every loader write against one retained input relocation, and
/// conversely require every retained absolute pointer to be rebased once.
///
/// Call after mapping::check_pie and the ordinary field checker. `address`
/// maps a retained (file, section) to its unbiased base. `target` maps
/// (file, relocation) to the unbiased address of its chosen *image-relative*
/// definition, never an absolute value or an undefined weak zero.
pub fn check(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    address: impl Fn(usize, usize) -> Option<u64>,
    target: impl Fn(usize, &Rela) -> Option<u64>,
    mode: Mode,
) -> Result<usize, ReadError> {
    let tables = dynamic::check(image)?;
    let mut sites = Rebases::new(mode);
    for (file, object) in objects.iter().enumerate() {
        for r in &object.relas {
            let Some(base) = address(file, r.section) else { continue };
            let symbol = target(file, r).ok_or_else(|| {
                Unsupported(format!("PIE target outside load image in input {file}, symbol {}", r.symbol))
            })?;
            match r.kind {
                // Both S and P move by the same bias. The static check
                // of S + A - P therefore holds at every legal load base.
                elf::R_X86_64_PC32 | elf::R_X86_64_PLT32 | elf::R_X86_64_PC64 => continue,
                elf::R_X86_64_64 => {}
                _ => return Err(Unsupported(format!("PIE relocation type {}", r.kind))),
            }
            let source = object.sections.get(r.section).ok_or("missing relocation source")?;
            let word = sites.insert(source, base, r, image)?;
            let expected = relative(symbol, r.addend);
            if word != expected {
                let place = base + r.offset;
                return Err(format!("PIE pointer at {place:#x} expected {expected:#x} before rebasing").into());
            }
        }
    }
    let bytes = |name: &[u8]| tables.section(name).map_or(&[][..], |s| s.data);
    let count = sites.check(bytes(b".rela.dyn"), bytes(b".relr.dyn"))?;
    writes::check(image, &tables, false)?;
    tables.tags.finish()?;
    Ok(count)
}

/// Absolute pointers in live, writable PIE inputs. Shared by import-free
/// PIEs and clients whose remaining loader writes are handled separately.
pub struct Rebases {
    mode: Mode,
    sites: BTreeMap<u64, (u64, bool)>,
}

impl Rebases {
    pub fn new(mode: Mode) -> Self {
        Self { mode, sites: BTreeMap::new() }
    }

    /// The caller must independently verify the unbiased word against
    /// the static binding and input addend.
    pub fn insert(&mut self, source: &Section<'_>, base: u64, r: &Rela, image: &Elf<'_>) -> Result<u64, ReadError> {
        // Include the three pointer arrays whose ordering is checked by
        // startup validation. Require the same output section type.
        if !matches!(
            source.kind,
            elf::SHT_PROGBITS | elf::SHT_PREINIT_ARRAY | elf::SHT_INIT_ARRAY | elf::SHT_FINI_ARRAY
        ) || source.flags & 3 != 3
            || r.kind != elf::R_X86_64_64
        {
            return Err(Unsupported("PIE absolute pointer outside writable data".into()));
        }
        let place = base.checked_add(r.offset).ok_or("PIE pointer address overflow")?;
        if r.offset.checked_add(8).is_none_or(|end| end > source.size) {
            return Err("PIE pointer outside input section".into());
        }
        let word = data_word(image, place, source.kind).ok_or("PIE pointer outside writable sections")?;
        // RELR direct entries reserve the low bit. Require packing
        // where the input alignment guarantees that bit is available.
        let packed = self.mode == Mode::Relr && source.align >= 2 && r.offset.is_multiple_of(2);
        if self.sites.insert(place, (word, packed)).is_some() {
            return Err("duplicate PIE input pointer".into());
        }
        Ok(word)
    }

    /// A client may also have an aligned GOT word used by a local,
    /// unrelaxed code reference. Its target and use are checked by the
    /// ordinary instruction validator, never inferred from this addend.
    pub fn insert_got(&mut self, place: u64, word: u64) -> Result<(), ReadError> {
        if !place.is_multiple_of(8) || self.sites.insert(place, (word, self.mode == Mode::Relr)).is_some() {
            return Err("duplicate or misaligned local GOT pointer".into());
        }
        Ok(())
    }

    /// Consume the RELATIVE prefix of .rela.dyn and all RELR entries.
    /// Return the prefix length and the number of expanded packed sites.
    /// The caller checks all remaining .rela.dyn records and table tags.
    pub fn check_client(self, view: &mut bald_validate_elf::dynamic::Tables<'_>) -> Result<(usize, usize), ReadError> {
        let n = self.sites.values().filter(|(_, packed)| !packed).count();
        let rela = if n == 0 {
            &[][..]
        } else {
            view.tags.require(elf::DT_RELACOUNT, n as u64)?;
            let data = view.section(b".rela.dyn").ok_or("missing client relative records")?.data;
            data.get(..n.checked_mul(24).ok_or("client relative table size overflow")?)
                .ok_or("truncated client relative records")?
        };
        let relr = dynamic::relr(view)?;
        let count = self.check(rela, relr)?;
        Ok((n, count - n))
    }

    fn check(self, rela: &[u8], relr: &[u8]) -> Result<usize, ReadError> {
        let mut sites = self.sites;
        let count = sites.len();
        for row in rela.as_chunks::<24>().0 {
            let place = word(row);
            // Full r_info comparison includes the required zero symbol index.
            if word(&row[8..]) != u64::from(elf::R_X86_64_RELATIVE) {
                return Err(format!("non-RELATIVE dynamic relocation at {place:#x}").into());
            }
            let addend = word(&row[16..]);
            if sites.remove(&place) != Some((addend, false)) {
                return Err(format!("unexpected RELA site or addend at {place:#x}").into());
            }
        }
        expand(relr, |place| {
            if !matches!(sites.remove(&place), Some((_, true))) {
                return Err(format!("unexpected RELR site at {place:#x}").into());
            }
            Ok(())
        })?;
        if let Some((place, _)) = sites.first_key_value() {
            return Err(format!("missing dynamic relocation at {place:#x}").into());
        }
        Ok(count)
    }
}

// B + D is correct at arbitrary load bias B precisely when the
// dynamic addend D equals S + A, all arithmetic modulo 2^64.
fn relative(symbol: u64, addend: i64) -> u64 {
    symbol.wrapping_add_signed(addend)
}

fn data_word(image: &Elf<'_>, place: u64, kind: u32) -> Option<u64> {
    image.sections.iter().find_map(|s| {
        if s.kind != kind || s.flags & 3 != 3 {
            return None;
        }
        let start = usize::try_from(place.checked_sub(s.addr)?).ok()?;
        s.data.get(start..start.checked_add(8)?).map(word)
    })
}

/// Consume sites as they are decoded. Only the input-derived set is kept
/// in memory, even for long sequences of densely populated bitmaps.
fn expand(data: &[u8], mut emit: impl FnMut(u64) -> Result<(), ReadError>) -> Result<(), ReadError> {
    let mut cursor = None;
    for row in data.as_chunks::<8>().0 {
        let entry = word(row);
        if entry & 1 == 0 {
            cursor = Some(entry.checked_add(8).ok_or("RELR address overflow")?);
            emit(entry)?;
        } else {
            let base = cursor.ok_or("RELR bitmap before base")?;
            cursor = Some(base.checked_add(63 * 8).ok_or("RELR bitmap overflow")?);
            for bit in 1..64 {
                if entry & (1 << bit) != 0 {
                    emit(base + (bit - 1) * 8)?;
                }
            }
        }
    }
    Ok(())
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(65)]
fn relr_bitmap_emits_exactly_the_advertised_slots() {
    // One explicit (even but unaligned) address and one arbitrary bitmap.
    let base = 0x1002u64;
    let bitmap: u64 = kani::any();
    kani::assume(bitmap & 1 == 1);
    let mut bytes = [0; 16];
    bytes[..8].copy_from_slice(&base.to_le_bytes());
    bytes[8..].copy_from_slice(&bitmap.to_le_bytes());
    let mut seen = 0u64;
    let result = expand(&bytes, |address| {
        assert!((base..=base + 504).contains(&address) && (address - base).is_multiple_of(8));
        let slot = 1u64 << ((address - base) / 8);
        assert!(seen & slot == 0);
        seen |= slot;
        Ok(())
    });
    assert!(result.is_ok());
    // Bit 0 is the bitmap tag, so it accounts for the explicit base.
    assert!(seen == bitmap);
    kani::cover!(seen == u64::MAX, "all slots set");
    kani::cover!(seen == 1, "empty bitmap");
}

#[cfg(kani)]
#[kani::proof]
fn unbiased_addend_iff_loaded_address_is_correct() {
    let (symbol, addend, wire, bias): (u64, i64, u64, u64) = kani::any();
    let expected = i128::from(bias) + i128::from(symbol) + i128::from(addend);
    assert!((wire == relative(symbol, addend)) == (bias.wrapping_add(wire) == expected as u64));
    kani::cover!(addend < 0 && wire == relative(symbol, addend) && expected < 0, "wrapped subtraction");
}
