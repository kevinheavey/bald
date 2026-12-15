//! A hidden undefined weak hook cannot bind to an external provider.
//! LLD binds its guarded PLT32 references to zero and leaves the GOT
//! probe word zero even at runtime.
use bald_validate_elf::{Elf, ReadError, Symbol};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

pub fn hook(s: &Symbol<'_>) -> bool {
    (s.bind, s.vis, s.kind, s.section, s.value, s.size) == (elf::STB_WEAK, elf::STV_HIDDEN, elf::STT_NOTYPE, 0, 0, 0)
        && !s.name.is_empty()
        && !s.name.contains(&b'@')
}

/// Ordinary definitions still win, and all unresolved declarations
/// of a candidate hook must agree on its binding and visibility.
pub fn unresolved<'a>(objects: &[Elf<'a>]) -> BTreeSet<&'a [u8]> {
    let mut names: BTreeSet<_> = objects.iter().flat_map(|o| &o.symbols).filter(|s| hook(s)).map(|s| s.name).collect();
    if !names.is_empty() {
        for s in objects.iter().flat_map(|o| &o.symbols) {
            if s.bind != 0 && !hook(s) {
                names.remove(s.name);
            }
        }
    }
    names
}

/// A RIP-relative CMP includes its trailing immediate in the bias.
/// An unrelaxed MOV to a register has no trailing bytes.
fn probe_bias(r: &bald_validate_elf::Rela) -> Option<u64> {
    match (r.kind, r.addend) {
        (elf::R_X86_64_GOTPCREL, -5) => Some(5),
        (elf::R_X86_64_REX_GOTPCRELX, -4) => Some(4),
        _ => None,
    }
}

pub fn reference(s: &Symbol<'_>, r: &bald_validate_elf::Rela) -> bool {
    hook(s) && (probe_bias(r).is_some() || (r.kind, r.addend) == (elf::R_X86_64_PLT32, -4))
}

/// Recover the candidate slot from the displacement. The instruction
/// checker also verifies its boundary, immediate and target. Every other
/// local word must have a loader adjustment.
pub fn local_rebases(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    address: impl Fn(usize, usize) -> Option<u64>,
    local: &BTreeMap<u64, u64>,
    lld: bool,
    pointers: &mut crate::Rebases,
) -> Result<(), ReadError> {
    let mut hooks = BTreeMap::new();
    let mut slots = BTreeSet::new();
    if lld {
        let names = unresolved(objects);
        for (file, obj) in objects.iter().enumerate().filter(|(_, o)| o.symbols.iter().any(|s| hook(s))) {
            for r in &obj.relas {
                let symbol = *obj.symbols.get(r.symbol).ok_or("missing weak probe symbol")?;
                let Some(bias) = probe_bias(r) else { continue };
                if !hook(&symbol) || !names.contains(symbol.name) {
                    continue;
                }
                let Some(base) = address(file, r.section) else { continue };
                let place = base.checked_add(r.offset).ok_or("weak probe overflow")?;
                let text = image.sections.iter().find(|s| s.name == b".text").ok_or("missing probe code")?;
                // Relaxing a MOV to a direct LEA would produce a biased
                // address at runtime, even if the static target were zero.
                let instruction = place
                    .checked_sub(text.addr)
                    .and_then(|d| d.checked_sub(3))
                    .and_then(|d| usize::try_from(d).ok())
                    .and_then(|at| text.data.get(at..))
                    .and_then(|d| d.first_chunk::<7>())
                    .ok_or("weak probe outside text")?;
                let (prefix, disp) = instruction.split_first_chunk::<3>().unwrap();
                if !matches!((bias, prefix), (5, [0x48, 0x83, 0x3d]))
                    && !matches!((bias, prefix), (4, [0x48 | 0x4c, 0x8b, m]) if m & 0xc7 == 5)
                {
                    return Err("invalid hidden weak GOT instruction".into());
                }
                let slot = place
                    .checked_add(bias)
                    .and_then(|ip| ip.checked_add_signed(i64::from(i32::from_le_bytes(disp.try_into().unwrap()))))
                    .ok_or("weak probe displacement overflow")?;
                if local.get(&slot) != Some(&0) || hooks.insert(symbol.name, slot).is_some_and(|old| old != slot) {
                    return Err("invalid hidden weak GOT slot".into());
                }
                slots.insert(slot);
            }
        }
    }
    if hooks.len() != slots.len() {
        return Err("shared hidden weak GOT slot".into());
    }
    for (&place, &word) in local {
        if !slots.contains(&place) {
            pointers.insert_got(place, word)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Elf, Symbol, local_rebases, unresolved};
    use crate::{Mode, Rebases};
    use bald_validate_elf::{Rela, Section};

    fn probe() -> Elf<'static> {
        let symbol = Symbol { name: b"hook", bind: 2, vis: 2, kind: 0, section: 0, value: 0, size: 0 };
        let data = b"\x48\x83\x3d\xf8\x0f\0\0\0";
        let text = Section {
            name: b".text",
            kind: 1,
            flags: 6,
            addr: 0x1000,
            offset: 0,
            size: 8,
            align: 1,
            entsize: 0,
            link: 0,
            info: 0,
            data,
        };
        Elf {
            kind: 1,
            entry: 0,
            phoff: 0,
            sections: vec![text],
            segments: vec![],
            symbols: vec![symbol],
            relas: vec![Rela { section: 0, offset: 3, kind: 9, symbol: 0, addend: -5 }],
        }
    }

    #[test]
    fn only_an_unresolved_hidden_reference_can_exclude_a_zero_word_from_rebasing() {
        let mut obj = probe();
        let run = |obj: &Elf<'_>, word: u64, live: bool| {
            let mut ptrs = Rebases::new(Mode::Relr);
            local_rebases(
                std::slice::from_ref(obj),
                obj,
                |_, _| live.then_some(0x1000),
                &[(0x2000, word), (0x2008, 0)].into(),
                true,
                &mut ptrs,
            )?;
            Ok::<_, bald_validate_elf::ReadError>(ptrs.sites)
        };
        assert_eq!(run(&obj, 0, true).unwrap(), [(0x2008, (0, true))].into());
        assert_eq!(run(&obj, 0, false).unwrap().len(), 2);
        assert!(run(&obj, 4, true).is_err());
        let weak = obj.symbols[0];
        for other in [Symbol { section: 1, ..weak }, Symbol { vis: 0, ..weak }, Symbol { bind: 1, ..weak }] {
            obj.symbols.push(other);
            assert!(unresolved(std::slice::from_ref(&obj)).is_empty());
            assert_eq!(run(&obj, 0, true).unwrap().len(), 2);
            obj.symbols.pop();
        }
    }
}
