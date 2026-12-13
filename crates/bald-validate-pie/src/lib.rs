//! x86-64 PIE contract for a loader that applies RELA and RELR before
//! entering the program, without imports, interposition or an interpreter.
//! This checks the artifact, not whether a kernel invokes such a loader.
#![forbid(unsafe_code)]

mod dynamic;

use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError, Rela};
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
    let mut sites = BTreeMap::new();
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
            if source.kind != elf::SHT_PROGBITS || source.flags & 3 != 3 {
                return Err(Unsupported("PIE absolute pointer outside writable data".into()));
            }
            let place = base.checked_add(r.offset).ok_or("PIE pointer address overflow")?;
            if r.offset.checked_add(8).is_none_or(|end| end > source.size) {
                return Err("PIE pointer outside input section".into());
            }
            // RELR takes its addend from this word. For RELA we also
            // require the prefilled word that the static checker expects.
            let expected = relative(symbol, r.addend);
            if data_word(image, place) != Some(expected) {
                return Err(format!("PIE pointer at {place:#x} expected {expected:#x} before rebasing").into());
            }
            // RELR direct entries reserve the low bit. Require packing
            // where the input alignment guarantees that bit is available.
            let packed = mode == Mode::Relr && source.align >= 2 && r.offset.is_multiple_of(2);
            if sites.insert(place, (expected, packed)).is_some() {
                return Err("duplicate PIE input pointer".into());
            }
        }
    }

    let count = sites.len();
    for row in tables.rela.as_chunks::<24>().0 {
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
    expand(tables.relr, |place| {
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

// B + D is correct at arbitrary load bias B precisely when the
// dynamic addend D equals S + A, all arithmetic modulo 2^64.
fn relative(symbol: u64, addend: i64) -> u64 {
    symbol.wrapping_add_signed(addend)
}

fn data_word(image: &Elf<'_>, place: u64) -> Option<u64> {
    image.sections.iter().find_map(|s| {
        if s.kind != elf::SHT_PROGBITS || s.flags & 3 != 3 {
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
