//! What a section of an unchanged object keeps: what it refers to, and the others of its group.
use bald_elf_replace_elf::{Rela, Symbol};
use bald_elf_types::STB_LOCAL;
use bald_failure::Failure;

pub enum Target {
    /// Another section of the object.
    Section(usize),
    /// A symbol that is not local, by its index.
    Name(usize),
}

/// Tell what the relocations `rows` of section `from` refer to. A name that the object defines is told as well as its
/// section, also in section `from`: another object's copy may have won. Stops if `tell` has no answer.
pub fn of(
    from: usize,
    rows: &[Rela],
    symbols: &[Symbol],
    tell: &mut impl FnMut(Target) -> Result<(), Failure>,
) -> Result<(), Failure> {
    let mut at = 0;
    while at < rows.len() {
        let index = rows[at].sym as usize;
        if let Some(symbol) = symbols.get(index) {
            let to = symbol.shndx as usize;
            if symbol.in_section() && to != from {
                tell(Target::Section(to))?;
            }
            if symbol.binding() != STB_LOCAL {
                tell(Target::Name(index))?;
            }
        }
        at += 1;
    }
    Ok(())
}

/// Tell each member of a section group and the one that it keeps: the next one, or the first for the last.
pub fn group(members: &[usize], tell: &mut impl FnMut(usize, usize)) {
    let mut at = 0;
    while at < members.len() {
        let next = if at + 1 == members.len() { 0 } else { at + 1 };
        tell(members[at], members[next]);
        at += 1;
    }
}
