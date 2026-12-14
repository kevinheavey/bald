//! A preemptible call or data load must still reach a loader-bound
//! slot when the shared object also defines the symbol. Check the
//! exact set of uses and leave the final provider to the load scope.
use crate::Slots;
use bald_validate_elf::{Elf, ReadError};
use object::elf;
use std::collections::BTreeMap;

pub fn check(
    objects: &[Elf<'_>],
    live: impl Fn(usize, usize) -> bool,
    shared: bool,
    symbols: &[u8],
    published: &[(&[u8], bool)],
    slots: &[Slots],
    tls: &bald_validate_tls::shared::Plan,
) -> Result<BTreeMap<(usize, usize), Slots>, ReadError> {
    let first = slots.len().checked_sub(published.len()).ok_or("missing published rows")?;
    let slots = &slots[first..];
    let mut references = BTreeMap::new();
    if !shared {
        if slots.iter().any(|s| s.plt.is_some() || s.got.is_some()) {
            return Err("unexpected loader write to executable export".into());
        }
        return Ok(references);
    }
    let rows = symbols.as_chunks::<24>().0;
    // A bare name binds to the sole non-hidden version, even when
    // compatibility rows follow the default in the hash bucket.
    let names: BTreeMap<_, _> =
        published.iter().enumerate().filter_map(|(i, &(name, default))| default.then_some((name, i))).collect();
    let mut uses = vec![(false, false); slots.len()];
    for (file, object) in objects.iter().enumerate() {
        for r in &object.relas {
            if !live(file, r.section) || tls.target(file, r).is_some() {
                continue;
            }
            let symbol = object.symbols.get(r.symbol).ok_or("missing shared relocation symbol")?;
            if symbol.bind == elf::STB_LOCAL {
                continue;
            }
            let Some(&i) = names.get(symbol.name) else {
                continue;
            };
            let kind = rows.get(first + 1 + i).ok_or("missing published symbol")?[4] & 15;
            if symbol.vis != elf::STV_DEFAULT
                || symbol.kind != elf::STT_NOTYPE && symbol.kind != kind
                || (r.kind != elf::R_X86_64_64 && r.addend != -4)
            {
                return Err(ReadError::Unsupported("incompatible reference to shared export".into()));
            }
            match r.kind {
                // rebases checks the loader write against this exact row.
                elf::R_X86_64_64 if matches!(kind, elf::STT_FUNC | elf::STT_OBJECT) => continue,
                elf::R_X86_64_PLT32 if matches!(kind, elf::STT_FUNC | elf::STT_GNU_IFUNC) => uses[i].0 = true,
                elf::R_X86_64_GOTPCREL | elf::R_X86_64_GOTPCRELX | elf::R_X86_64_REX_GOTPCRELX => uses[i].1 = true,
                _ => return Err(ReadError::Unsupported("non-PLT/GOT reference to shared export".into())),
            }
            references.insert((file, r.symbol), slots[i]);
        }
    }
    for (slot, expected) in slots.iter().zip(uses) {
        if (slot.plt.is_some(), slot.got.is_some()) != expected {
            return Err("wrong PLT or GOT use for shared export".into());
        }
    }
    Ok(references)
}

/// A named pointer associates an input site with the export's verified row
/// and the seed for its initial word, before the loader applies S + A.
pub type Pointers = BTreeMap<(usize, usize, u64), (usize, u64)>;

pub fn pointers(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    address: impl Fn(usize, usize) -> Option<u64>,
    symbols: &[u8],
    published: &[(&[u8], bool)],
) -> Result<Pointers, ReadError> {
    let rows = symbols.as_chunks::<24>().0;
    let first = rows.len().checked_sub(published.len()).ok_or("short export table")?;
    let mut exports = BTreeMap::new();
    for (i, &(name, default)) in published.iter().enumerate() {
        if default {
            exports.entry(name).and_modify(|row| *row = None).or_insert(Some(first + i));
        }
    }
    let moved = image.sections.iter().any(|s| s.name == b".bald.text");
    let mut pointers = Pointers::default();
    for (file, object) in objects.iter().enumerate() {
        for r in object.relas.iter().filter(|r| r.kind == elf::R_X86_64_64) {
            let Some(base) = address(file, r.section) else { continue };
            let symbol = object.symbols.get(r.symbol).ok_or("missing shared pointer symbol")?;
            if symbol.bind == elf::STB_LOCAL {
                continue;
            }
            let Some(&row) = exports.get(symbol.name) else { continue };
            let row = row.ok_or_else(|| ReadError::Unsupported("pointer to competing symbol versions".into()))?;
            let source = object.sections.get(r.section).ok_or("missing shared pointer input")?;
            if source.flags & 3 != 3 || source.kind != elf::SHT_PROGBITS {
                return Err(ReadError::Unsupported("named pointer outside writable data".into()));
            }
            // The dynamic definition has already been verified, including
            // any jump from a stable entry to the latest moved body.
            let entry = u64::from_le_bytes(rows[row][8..16].try_into().unwrap());
            let place = base.checked_add(r.offset).ok_or("shared pointer overflow")?;
            let initial = image
                .sections
                .iter()
                .find_map(|s| {
                    if s.kind != source.kind || s.flags & 3 != 3 {
                        return None;
                    }
                    let start = usize::try_from(place.checked_sub(s.addr)?).ok()?;
                    s.data.get(start..start.checked_add(8)?)
                })
                .ok_or("shared pointer outside writable data")?;
            // During replacement, changed data can carry just the
            // addend. The exact named loader write is mandatory either way.
            let seed = if moved && initial == r.addend.to_le_bytes() { 0 } else { entry };
            if pointers.insert((file, r.section, r.offset), (row, seed)).is_some() {
                return Err("duplicate shared pointer".into());
            }
        }
    }
    Ok(pointers)
}
