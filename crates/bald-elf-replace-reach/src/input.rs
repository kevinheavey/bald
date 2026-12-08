//! ELF section shapes accepted by the static reachability proof.
use bald_elf_replace_object::Object;
use bald_elf_types::{
    EM_X86_64, R_X86_64_PC32, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_NOBITS, SHT_NOTE, SHT_PROGBITS, STB_LOCAL,
};
const SHF_GNU_RETAIN: u64 = 0x20_0000;

/// The supported sections have ordinary script placement, and each nonempty
/// one is checked separately for a name witnessing its previous presence.
/// Unwind records may refer back to code only through FDE initial locations.
pub fn ordinary(object: &Object<'_>, properties: bool) -> bool {
    if object.elf.header.machine != EM_X86_64 || !object.groups.is_empty() {
        return false;
    }
    if properties
        && !object.elf.find(b".note.GNU-stack").is_some_and(|i| object.elf.sections[i].flags & SHF_EXECINSTR == 0)
    {
        return false;
    }
    let mut seen_property = false;
    for (index, section) in object.elf.sections.iter().enumerate().filter(|(i, _)| object.allocated(*i)) {
        let name = object.section_name(index);
        if properties
            && name == b".note.gnu.property"
            && section.kind == SHT_NOTE
            && section.flags == SHF_ALLOC
            && object.relocations_of(index).is_empty()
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
            let relocs = object.relocations_of(index);
            if relocs.len() != frames.fdes.len()
                || !frames.fdes.iter().zip(relocs).all(|(fde, rela)| {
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
    ask: &mut dyn FnMut(N),
) -> Option<()> {
    use bald_elf_types::{R_X86_64_64, R_X86_64_PLT32, STB_WEAK};
    if !matches!(row.kind, R_X86_64_PC32 | R_X86_64_PLT32 | R_X86_64_64) {
        return None;
    }
    let index = row.sym as usize;
    let symbol = symbols.get(index)?;
    if symbol.binding() == STB_LOCAL {
        if !symbol.in_section() {
            return None;
        }
        ask(local(symbol.shndx as usize)?);
    } else if let Some(target) = global(index) {
        ask(target);
    } else if symbol.binding() != STB_WEAK || symbol.shndx != 0 {
        return None;
    }
    Some(())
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
    use bald_elf_types::STB_GLOBAL;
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
