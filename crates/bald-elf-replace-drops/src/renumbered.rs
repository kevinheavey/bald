//! Whether the full link's record of an object's sections still tells of the object as it is now.
use bald_elf_replace_elf::Elf;
use bald_elf_types::SHT_SYMTAB;
use bald_input_cache_format::Loaded;
use bald_input_fingerprint::probe_hash;

/// Whether `data`, the object that the cache has under `key`, has the sections that it had in the full link, by the same
/// indices: its symbols and the names of its sections are the same. An edit in between can have renumbered them.
pub fn same_sections(par: &bald_par::Par, loaded: &Loaded<'_>, key: &str, data: &[u8]) -> bool {
    let same = || {
        let entry = bald_elf_replace_old::recorded(par, loaded, key)?;
        let elf = Elf::parse(data)?;
        let table = elf.sections.iter().position(|section| section.kind == SHT_SYMTAB)?;
        let names = elf.bytes(elf.header.shstrndx)?;
        // As the full link hashes them (`bald_input_parse`).
        Some(probe_hash(elf.bytes(table)?) ^ probe_hash(names).rotate_left(1) == entry.symtab_hash)
    };
    same() == Some(true)
}
