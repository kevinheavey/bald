//! ELF section shapes accepted by the static reachability proof.
use crate::archive::ordered::{Binding, Member};
use bald_elf_replace_elf::Unreadable;
use bald_elf_replace_object::Object;
use bald_elf_types::{
    EM_X86_64, R_X86_64_PC32, SHF_ALLOC, SHF_EXECINSTR, SHF_GNU_RETAIN, SHF_WRITE, SHT_NOBITS, SHT_NOTE, SHT_PROGBITS,
    STB_GLOBAL, STB_LOCAL, STB_WEAK, STT_FUNC, STT_NOTYPE, STT_OBJECT,
};
use bald_failure::Failure;

/// The supported sections have ordinary script placement, and each nonempty
/// one is checked separately for a name witnessing its previous presence.
/// Unwind records may refer back to code only through FDE initial locations.
pub fn ordinary<const PROPERTIES: bool>(par: &bald_par::Par, object: &Object<'_>) -> bool {
    if object.elf.header.machine != EM_X86_64 || !object.groups.is_empty() {
        return false;
    }
    if PROPERTIES
        && !object.elf.find(b".note.GNU-stack").is_some_and(|i| object.elf.sections[i].flags & SHF_EXECINSTR == 0)
    {
        return false;
    }
    let mut seen_property = false;
    for (index, section) in object.elf.sections.iter().enumerate().filter(|(i, _)| object.allocated(*i)) {
        let name = object.section_name(index);
        if PROPERTIES
            && name == b".note.gnu.property"
            && section.kind == SHT_NOTE
            && section.flags == SHF_ALLOC
            && object.relocations_of(par, index).is_empty()
        {
            if std::mem::replace(&mut seen_property, true) {
                return false;
            }
            continue;
        }
        if name == b".eh_frame" {
            if section.flags != SHF_ALLOC || section.kind != SHT_PROGBITS {
                return false;
            }
            let frames = object.elf.bytes(index).and_then(|bytes| bald_elf_replace_eh::parse(bytes).ok());
            let Some(frames) = frames else { return false };
            let relocs = object.relocations_of(par, index);
            if relocs.len() != frames.fdes().len()
                || !frames.fdes().iter().zip(relocs).all(|(fde, rela)| {
                    fde.lsda.is_none()
                        && rela.offset == fde.begin as u64
                        && rela.kind == R_X86_64_PC32
                        && object.symbols.get(rela.sym as usize).is_some_and(|s| {
                            s.binding() == STB_LOCAL && s.in_section() && object.allocated(s.shndx as usize)
                        })
                })
            {
                return false;
            }
            continue;
        }
        let ordinary_name = [b".text".as_slice(), b".rodata", b".data", b".bss"].iter().any(|prefix| {
            name.strip_prefix(*prefix).is_some_and(|suffix| suffix.is_empty() || suffix.starts_with(b"."))
        });
        if !ordinary_name
            || !matches!(section.kind, SHT_NOBITS | SHT_PROGBITS)
            || section.flags & !(SHF_ALLOC | SHF_EXECINSTR | SHF_WRITE | SHF_GNU_RETAIN) != 0
        {
            return false;
        }
    }
    true
}

/// Visit the target contribution of one ordinary static relocation. A
/// weak undefined name without a selected provider creates no GC edge.
#[inline]
pub fn edge<N: Copy>(
    row: bald_elf_replace_elf::Rela,
    symbols: &[bald_elf_replace_elf::Symbol],
    local: impl FnOnce(usize) -> Option<N>,
    global: impl FnOnce(usize) -> Option<N>,
    ask: &mut (impl FnMut(N) + ?Sized),
) -> Result<(), Failure> {
    use bald_elf_types::{R_X86_64_64, R_X86_64_PLT32};
    if !matches!(row.kind, R_X86_64_PC32 | R_X86_64_PLT32 | R_X86_64_64) {
        return Err(Failure::Unproven);
    }
    let index = row.sym as usize;
    let symbol = symbols.get(index).ok_or(Failure::Unproven)?;
    if symbol.binding() == STB_LOCAL {
        if !symbol.in_section() {
            return Err(Failure::Unproven);
        }
        ask(local(symbol.shndx as usize).ok_or(Failure::Unproven)?);
    } else if let Some(target) = global(index) {
        ask(target);
    } else if symbol.binding() != STB_WEAK || symbol.shndx != 0 {
        return Err(Failure::Unproven);
    }
    Ok(())
}

/// The strong alias and the independent section witness name the same live
/// byte in both the untouched input object and the published image.
pub fn fixed_alias(
    object: &Object<'_>,
    section: usize,
    alias: &[u8],
    witness: &[u8],
    published: &rustc_hash::FxHashMap<Vec<u8>, Option<bald_elf_replace_elf::Symbol>>,
) -> bool {
    let location = |name: &[u8]| {
        let old = published.get(name).copied().flatten()?;
        if !old.in_section() || old.binding() != STB_GLOBAL {
            return None;
        }
        let size = object.elf.sections[section].size;
        let mut named = object.symbols.iter().enumerate().filter(|(i, s)| {
            s.shndx as usize == section && s.binding() == STB_GLOBAL && s.value < size && object.symbol_name(*i) == name
        });
        let (_, symbol) = named.next()?;
        named.next().is_none().then_some((old.shndx, old.value, symbol.value))
    };
    location(alias).is_some_and(|at| location(witness) == Some(at))
}

pub struct Symbols<'a> {
    pub member: Member<&'a [u8]>,
    pub weak_references: Vec<&'a [u8]>,
    pub ordinary: bool,
}
/// How an externally visible input symbol contributes to archive extraction.
#[derive(Clone, Copy)]
pub enum External {
    Definition(Binding),
    Demand,
    WeakReference,
}

pub fn external(symbol: bald_elf_replace_elf::Symbol, name: &[u8]) -> Option<External> {
    if name.is_empty() || name.contains(&b'@') || name.starts_with(b"__start_") || name.starts_with(b"__stop_") {
        return None;
    }
    let binding = match symbol.binding() {
        STB_GLOBAL => Binding::Strong,
        STB_WEAK => Binding::Weak,
        _ => return None,
    };
    Some(match (symbol.shndx, binding) {
        (0, Binding::Strong) => External::Demand,
        (0, Binding::Weak) => External::WeakReference,
        (_, binding) => External::Definition(binding),
    })
}

pub fn symbols<'a>(object: &Object<'a>) -> Option<Symbols<'a>> {
    let mut defined = Vec::new();
    let mut requested = Vec::new();
    let mut weak_references = Vec::new();
    let mut plain = true;
    if object.elf.header.machine != EM_X86_64 {
        return None;
    }
    for (i, s) in object.symbols.iter().enumerate().filter(|(_, s)| s.binding() != STB_LOCAL) {
        let name = object.symbol_name(i);
        plain &= s.visibility() == 0 && matches!(s.kind(), STT_NOTYPE | STT_FUNC | STT_OBJECT);
        match external(*s, name)? {
            External::WeakReference => {
                plain &= s.kind() == STT_NOTYPE && s.size == 0;
                weak_references.push(name);
            }
            External::Demand => requested.push(name),
            External::Definition(binding) => {
                plain &= s.in_section()
                    && object.elf.sections.get(s.shndx as usize).is_some()
                    && !object.ignored_by_patch(s.shndx as usize);
                defined.push((name, binding));
            }
        }
    }
    Some(Symbols { member: Member { definitions: defined, demands: requested }, weak_references, ordinary: plain })
}

/// An unadopted section's relocation fields stay in the image. Prove no
/// newly published global would change such a field in this object.
pub fn check_new_definitions(
    par: &bald_par::Par,
    object: &Object<'_>,
    live: &[bool],
    names: &rustc_hash::FxHashSet<Vec<u8>>,
) -> Result<(), String> {
    let mentioned = |i: usize, symbol: &bald_elf_replace_elf::Symbol| {
        symbol.binding() != STB_LOCAL && names.contains(object.symbol_name(i))
    };
    if !object.symbols.iter().enumerate().any(|(i, s)| mentioned(i, s)) {
        return Ok(());
    }
    // Debug data can carry relocations outside the allocated section graph.
    // Conservatively inspect those as well as every live contribution.
    for (section, _) in live.iter().enumerate().filter(|(i, reached)| **reached || !object.allocated(*i)) {
        object.visit_relocations(par, section, |row| {
            let index = row.sym as usize;
            if mentioned(index, object.symbols.get(index).ok_or(Unreadable)?) {
                return Err("a new definition may rebind an unchanged live relocation".to_owned());
            }
            Ok(())
        })?;
    }
    Ok(())
}
