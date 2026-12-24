//! What a replaced object's own uses of what it defines keep.
use crate::Shelf;
use bald_elf_replace_elf::{Elf, Symbol};
use bald_elf_replace_state::Object;
use bald_elf_types::{SHF_ALLOC, SHT_CREL, SHT_RELA, SHT_SYMTAB, STB_LOCAL};
use rustc_hash::FxHashSet;

impl<'link> Shelf<'_, '_, 'link> {
    /// The bytes of the object the cache records as `key`.
    pub fn object(&self, key: &str) -> Option<&'link [u8]> {
        let member = key.strip_suffix(')').and_then(|key| key.rsplit_once('('));
        let path = self.others.now(member.map_or(key, |(archive, _)| archive));
        let (_, file) = bald_elf_replace_others::mapped(self.others.context, path);
        match member {
            Some((_, name)) => {
                let members = bald_elf_archive_patch::regular_members(file?)?;
                member_data(&members, name)
            }
            None => file,
        }
    }

    /// Of `names`, which the record of the replaced `object` says it uses,
    /// those its uses keep: not one defined by a section of its own that no
    /// other loaded section of it refers to, as nothing keeps itself.
    pub fn kept_by<'n>(
        &self,
        par: &bald_par::Par,
        object: &Object,
        mut names: FxHashSet<&'n [u8]>,
    ) -> FxHashSet<&'n [u8]> {
        // (The names of a record are those whose definition the image has from it.)
        let own: FxHashSet<&[u8]> =
            object.names.iter().map(|name| name.name.as_slice()).filter(|name| names.contains(name)).collect();
        if !own.is_empty()
            && let Some(within) = self.object(&object.key).and_then(|data| used_within(par, data, &own))
        {
            names.retain(|&name| !within.contains(name));
        }
        names
    }
}

// Even an unchanged member can have a different rustc session suffix.
// A recorded or stable key must identify exactly one current unit.
fn member_data<'link>(members: &[(&str, &'link [u8])], name: &str) -> Option<&'link [u8]> {
    let mut matched = members.iter().filter(|(member, _)| bald_rustc_unit_name::same_unit(member, name));
    let &(_, data) = matched.next()?;
    matched.next().is_none().then_some(data)
}

/// Those of `names` that the object `data` defines in a section none of its
/// other loaded sections refers to (unwind records go with their code).
fn used_within<'data>(
    par: &bald_par::Par,
    data: &'data [u8],
    names: &FxHashSet<&[u8]>,
) -> Option<FxHashSet<&'data [u8]>> {
    let elf = Elf::parse(data)?;
    let table = elf.sections.iter().position(|section| section.kind == SHT_SYMTAB)?;
    let symbols = elf.symbols(par, table)?;
    let mut referred: FxHashSet<usize> = FxHashSet::default();
    for i in (0..elf.sections.len()).filter(|&i| matches!(elf.sections[i].kind, SHT_RELA | SHT_CREL)) {
        let from = elf.sections[i].info as usize;
        let loaded = elf.sections.get(from).is_some_and(|section| section.flags & SHF_ALLOC != 0);
        if loaded && elf.section_name(from) != Some(&b".eh_frame"[..]) {
            let targets = elf.relas(par, i)?;
            let targets = targets.iter().filter_map(|rela| symbols.get(rela.sym as usize)).filter(|s| s.in_section());
            referred.extend(targets.map(|symbol| symbol.shndx as usize).filter(|&to| to != from));
        }
    }
    let within = |s: &&Symbol| s.binding() != STB_LOCAL && s.in_section() && !referred.contains(&(s.shndx as usize));
    let defined = symbols.iter().filter(within).filter_map(|symbol| elf.symbol_name(table, *symbol));
    Some(defined.filter(|name| names.contains(name)).collect())
}

#[cfg(test)]
mod tests {
    use super::member_data;

    #[test]
    fn only_a_unique_archive_member_supplies_the_section_facts() {
        let data = b"current".as_slice();
        let old = "lib.unit.1234567.rcgu.o";
        let current = "lib.unit.89abcde.rcgu.o";
        let members = [("other.o", &[][..]), (current, data)];
        for name in [old, current, "lib.unit.rcgu.o"] {
            assert_eq!(member_data(&members, name), Some(data));
        }
        assert_eq!(member_data(&members, "other.o"), Some(&[][..]));
        assert_eq!(member_data(&members, "other.1234567.o"), None);
        assert_eq!(member_data(&[(old, &[]), (current, data)], old), None);
        assert_eq!(member_data(&[("a.o", &[]), ("a.o", data)], "a.o"), None);
    }
}
