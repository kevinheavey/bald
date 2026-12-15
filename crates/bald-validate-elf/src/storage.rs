//! Storage constraints on executable copies of a DSO's data.
use crate::{Elf, Symbol};
use object::elf;

#[derive(Clone, Copy, Debug)]
pub struct Object {
    pub bind: u8,
    pub size: u64,
    pub align: u64,
    pub relro: bool,
}

pub fn mapped(image: &Elf<'_>, s: Symbol<'_>) -> Option<Object> {
    if !matches!(s.bind, elf::STB_GLOBAL | elf::STB_WEAK) {
        return None;
    }
    mapped_export(image, s)
}

/// An executable's own GNU unique data can be exported even though it
/// is outside the profile for COPY relocations from a shared object.
pub fn mapped_export(image: &Elf<'_>, s: Symbol<'_>) -> Option<Object> {
    let section = image.sections.get(s.section)?;
    let delta = s.value.checked_sub(section.addr)?;
    let end = s.value.checked_add(s.size)?;
    let align = section.align.max(1);
    if s.kind != elf::STT_OBJECT
        || s.size == 0
        || !matches!(s.bind, elf::STB_GLOBAL | elf::STB_WEAK | elf::STB_GNU_UNIQUE)
        || s.vis != elf::STV_DEFAULT
        || !matches!(section.flags, 2 | 3)
        || !matches!(section.kind, elf::SHT_PROGBITS | elf::SHT_NOBITS)
        || !align.is_power_of_two()
        || !section.addr.is_multiple_of(align)
        || delta.checked_add(s.size)? > section.size
    {
        return None;
    }
    let mut relro = section.flags == 2;
    let mut mapped = false;
    for p in &image.segments {
        if !matches!(p.kind, elf::PT_GNU_RELRO | elf::PT_LOAD)
            || end <= p.vaddr
            || s.value >= p.vaddr.checked_add(p.memsz)?
        {
            continue;
        }
        let start = s.value.checked_sub(p.vaddr)?;
        if end - p.vaddr > p.memsz {
            return None;
        }
        if p.kind == elf::PT_GNU_RELRO {
            relro = true;
        } else {
            let backed = if section.kind == elf::SHT_NOBITS {
                start >= p.filesz
            } else {
                end - p.vaddr <= p.filesz && p.offset.checked_add(start)? == section.offset.checked_add(delta)?
            };
            if mapped || !backed || p.flags & elf::PF_R == 0 || (section.flags == 3) != (p.flags & elf::PF_W != 0) {
                return None;
            }
            mapped = true;
        }
    }
    let align = align.min(1 << s.value.trailing_zeros().min(63));
    mapped.then_some(Object { size: s.size, bind: s.bind, align, relro })
}
