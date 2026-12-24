//! Whether two objects' copies of a COMDAT group are the same.
use bald_elf_replace_elf::Rela;
use bald_elf_replace_object::{Group, Object};
use bald_elf_types::{SHF_ALLOC, SHT_NOBITS, STB_LOCAL};
use rustc_hash::FxHashMap;

/// An object, and its first COMDAT group of each signature.
pub struct Copies<'o, 'a> {
    object: &'o Object<'a>,
    groups: FxHashMap<&'a [u8], &'o Group<'a>>,
}
impl<'o, 'a> Copies<'o, 'a> {
    pub fn of(object: &'o Object<'a>) -> Self {
        let mut groups = FxHashMap::default();
        for group in object.groups.iter().filter(|group| group.comdat) {
            groups.entry(group.signature).or_insert(group);
        }
        Self { object, groups }
    }
}

/// Whether the copies `a` and `b` have of the group `signature` are the same
/// to a link: loaded sections of the same names, bytes and relocations, each
/// against the same global name or place in the group.
pub fn copy(par: &bald_par::Par, a: &Copies<'_, '_>, b: &Copies<'_, '_>, signature: &[u8]) -> bool {
    let (Some(here), Some(there)) = (a.groups.get(signature), b.groups.get(signature)) else { return false };
    let (a, b) = (a.object, b.object);
    let (here, there) = (loaded(a, here), loaded(b, there));
    let target = |object: &Object<'_>, sections: &[usize], rela: &Rela| {
        let symbol = object.symbols.get(rela.sym as usize)?;
        let member = sections.iter().position(|&section| symbol.in_section() && section == symbol.shndx as usize);
        Some(match member {
            _ if symbol.binding() != STB_LOCAL => (object.symbol_name(rela.sym as usize).to_vec(), None),
            Some(member) => (Vec::new(), Some((member, symbol.value, symbol.kind()))),
            None => return None,
        })
    };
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
                    let to = target(a, &here, p);
                    (p.offset, p.kind, p.addend) == (q.offset, q.kind, q.addend)
                        && to.is_some()
                        && to == target(b, &there, q)
                })
        })
}

/// The members of `group` that a link places in memory.
fn loaded(object: &Object<'_>, group: &Group<'_>) -> Vec<usize> {
    let loaded = |&i: &usize| object.elf.sections.get(i).is_some_and(|section| section.flags & SHF_ALLOC != 0);
    group.members.iter().copied().filter(loaded).collect()
}
