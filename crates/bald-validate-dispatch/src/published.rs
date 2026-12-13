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
    let names: BTreeMap<_, _> = published.iter().enumerate().map(|(i, &(name, _))| (name, i)).collect();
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
            if symbol.vis != elf::STV_DEFAULT || symbol.kind != elf::STT_NOTYPE && symbol.kind != kind || r.addend != -4
            {
                return Err(ReadError::Unsupported("incompatible reference to shared export".into()));
            }
            match r.kind {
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
