//! Whether two objects' copies of a COMDAT group are the same.
use bald_elf_replace_elf::Rela;
use bald_elf_replace_object::{Group, Object};
use bald_elf_types::{
    EM_AARCH64, EM_X86_64, R_AARCH64_ABS64, R_AARCH64_ADD_ABS_LO12_NC, R_AARCH64_ADR_PREL_PG_HI21, R_X86_64_32,
    R_X86_64_32S, R_X86_64_64, R_X86_64_PC32, SHF_ALLOC, SHF_EXECINSTR, SHF_MERGE, SHF_STRINGS, SHF_WRITE, SHT_NOBITS,
    SHT_PROGBITS, STB_LOCAL,
};
use rustc_hash::FxHashMap;
use std::cell::OnceCell;

/// What a relocation of a copy refers to.
#[derive(PartialEq)]
enum Target<'a> {
    Global(&'a [u8], i64),
    /// A place in a section of the group, by its position among them.
    Member(usize, u64, u8, i64),
    /// A constant of the object, which is in no group. It has to be a text.
    Constant(usize, usize),
}

/// An object, and its first COMDAT group of each signature.
pub struct Copies<'o, 'a> {
    object: &'o Object<'a>,
    groups: FxHashMap<&'a [u8], &'o Group<'a>>,
    /// Where each constant that the object refers to starts, and whether that is exact.
    starts: OnceCell<Vec<(usize, usize, bool)>>,
}

/// Whether the copies `a` and `b` have of the group `signature` are the same
/// to a link: loaded sections of the same names, bytes and relocations, each
/// against the same global name, place in the group, or text.
pub fn copy(par: &bald_par::Par, mine: &Copies<'_, '_>, theirs: &Copies<'_, '_>, signature: &[u8]) -> bool {
    let (Some(here), Some(there)) = (mine.groups.get(signature), theirs.groups.get(signature)) else { return false };
    let (a, b) = (mine.object, theirs.object);
    let (here, there) = (loaded(a, here), loaded(b, there));
    here.len() == there.len()
        && here.iter().zip(&there).all(|(&i, &j)| {
            let (x, y) = (a.elf.sections[i], b.elf.sections[j]);
            let shape = |s: &bald_elf_replace_elf::Section| (s.kind, s.flags, s.size, s.align, s.entsize);
            if shape(&x) != shape(&y) || a.section_name(i) != b.section_name(j) {
                return false;
            }
            if x.kind != SHT_NOBITS && a.elf.bytes(i) != b.elf.bytes(j) {
                return false;
            }
            let (p, q) = (a.relocations_of(par, i), b.relocations_of(par, j));
            p.len() == q.len()
                && p.iter().zip(&q).all(|(p, q)| {
                    let to = (target(a, &here, i, p), target(b, &there, j, q));
                    (p.offset, p.kind) == (q.offset, q.kind)
                        && match to {
                            (Some(Target::Constant(x, at)), Some(Target::Constant(y, there))) => {
                                mine.text(par, (x, at)).is_some_and(|text| Some(text) == theirs.text(par, (y, there)))
                            }
                            (Some(p), Some(q)) => p == q,
                            _ => false,
                        }
                })
        })
}

fn target<'a>(object: &Object<'a>, sections: &[usize], section: usize, rela: &Rela) -> Option<Target<'a>> {
    let symbol = object.symbols.get(rela.sym as usize)?;
    let member = sections.iter().position(|&section| symbol.in_section() && section == symbol.shndx as usize);
    Some(match member {
        _ if symbol.binding() != STB_LOCAL => Target::Global(object.symbol_name(rela.sym as usize), rela.addend),
        Some(member) => Target::Member(member, symbol.value, symbol.kind(), rela.addend),
        None => match constant(object, section, rela)? {
            (of, at, true) => Target::Constant(of, at),
            (.., false) => return None,
        },
    })
}

/// The section outside of all groups and the offset in it that a relocation of `section` refers to by a local symbol, if
/// that is in constant data, and whether the offset is exact. An x86-64 instruction with an operand after the address
/// refers to some bytes further on, which its relocation does not tell from others. `lea` has no such operand.
fn constant(object: &Object<'_>, section: usize, rela: &Rela) -> Option<(usize, usize, bool)> {
    let symbol = object.symbols.get(rela.sym as usize)?;
    let of = symbol.shndx as usize;
    let to = object.elf.sections.get(of).filter(|_| symbol.in_section() && symbol.binding() == STB_LOCAL)?;
    let flags = to.flags & (SHF_ALLOC | SHF_WRITE | SHF_EXECINSTR);
    if to.kind != SHT_PROGBITS || flags != SHF_ALLOC || object.group_of.get(of).copied().flatten().is_some() {
        return None;
    }
    let (more, exact) = match (object.elf.header.machine, rela.kind) {
        (EM_X86_64, R_X86_64_64 | R_X86_64_32 | R_X86_64_32S)
        | (EM_AARCH64, R_AARCH64_ABS64 | R_AARCH64_ADR_PREL_PG_HI21 | R_AARCH64_ADD_ABS_LO12_NC) => (0, true),
        (EM_X86_64, R_X86_64_PC32) => {
            let opcode = usize::try_from(rela.offset).ok().and_then(|at| at.checked_sub(2));
            (4, opcode.and_then(|at| object.elf.bytes(section)?.get(at)) == Some(&0x8d))
        }
        _ => (0, false),
    };
    let at = symbol.value.checked_add_signed(rela.addend.checked_add(more)?)?;
    Some((of, usize::try_from(at).ok()?, exact))
}

impl<'o, 'a> Copies<'o, 'a> {
    pub fn of(object: &'o Object<'a>) -> Self {
        let mut groups = FxHashMap::default();
        for group in object.groups.iter().filter(|group| group.comdat) {
            groups.entry(group.signature).or_insert(group);
        }
        Self { object, groups, starts: OnceCell::new() }
    }

    /// The text at a place, with the zero byte that ends it. `None` if it is not surely one: another constant would have to
    /// be compared up to an end that the object does not tell.
    fn text(&self, par: &bald_par::Par, (of, at): (usize, usize)) -> Option<&[u8]> {
        let bytes = self.object.elf.bytes(of)?;
        let section = self.object.elf.sections[of];
        if section.flags & (SHF_MERGE | SHF_STRINGS) == SHF_MERGE | SHF_STRINGS && section.entsize == 1 {
            let rest = bytes.get(at..)?;
            return rest.get(..=rest.iter().position(|&byte| byte == 0)?);
        }
        let starts = self.starts.get_or_init(|| {
            let sections = 0..self.object.elf.sections.len();
            let mut starts: Vec<(usize, usize, bool)> = sections
                .filter(|&section| self.object.allocated(section))
                .flat_map(|section| {
                    let relocations = self.object.relocations_of(par, section);
                    relocations.into_iter().filter_map(move |rela| constant(self.object, section, &rela))
                })
                .collect();
            starts.sort_unstable();
            starts
        });
        let next = starts.partition_point(|&(section, start, _)| (section, start) <= (of, at));
        let (end, exact) = match starts.get(next) {
            Some(&(section, end, exact)) if section == of => (end, exact),
            _ => (bytes.len(), true),
        };
        // Code can refer to a place ahead of a named array, but not to a text there.
        let named = self.object.symbols.iter().filter(|symbol| symbol.shndx as usize == of && symbol.size != 0);
        let named = named.map(|symbol| symbol.value as usize).filter(|&start| start > at && start <= end).min();
        let constant = bytes.get(at..named.unwrap_or(end))?;
        let length = constant.iter().position(|&byte| byte == 0)?;
        let (text, rest) = constant.split_at(length);
        // The next constant can start some bytes further on, and these bytes be part of this one, if it is no text.
        let readable = !text.is_empty() && text.iter().all(|&byte| byte >= b' ' || matches!(byte, b'\t' | b'\n'));
        if rest.iter().any(|&byte| byte != 0) || !exact && !readable {
            return None;
        }
        let end = at + length + 1;
        let relocated = |rela: &Rela| rela.offset < end as u64 && rela.offset.saturating_add(8) > at as u64;
        let plain = !self.object.relocations_of(par, of).iter().any(relocated);
        constant.get(..=length).filter(|_| plain)
    }
}

/// Whether the definitions that `a` and `b` have of the global `name` are in copies of one group that are the same.
pub fn definition(par: &bald_par::Par, a: &Object<'_>, b: &Object<'_>, name: &[u8]) -> bool {
    signature(a, name)
        .is_some_and(|here| Some(here) == signature(b, name) && copy(par, &Copies::of(a), &Copies::of(b), here))
}

/// Whether the definitions that `a` and `b` have of the global `name` are in copies of one group.
pub fn grouped(a: &Object<'_>, b: &Object<'_>, name: &[u8]) -> bool {
    signature(a, name).is_some_and(|here| Some(here) == signature(b, name))
}

/// The signature of the group in which the object defines the global `name`.
fn signature<'a>(object: &Object<'a>, name: &[u8]) -> Option<&'a [u8]> {
    let defines = |&(i, symbol): &(usize, &bald_elf_replace_elf::Symbol)| {
        symbol.binding() != STB_LOCAL && symbol.in_section() && object.symbol_name(i) == name
    };
    let (_, symbol) = object.symbols.iter().enumerate().find(defines)?;
    let group = object.group_of.get(symbol.shndx as usize).copied().flatten()?;
    object.groups.get(group).map(|group| group.signature)
}

/// The members of `group` that a link places in memory.
fn loaded(object: &Object<'_>, group: &Group<'_>) -> Vec<usize> {
    let loaded = |&i: &usize| object.elf.sections.get(i).is_some_and(|section| section.flags & SHF_ALLOC != 0);
    group.members.iter().copied().filter(loaded).collect()
}
