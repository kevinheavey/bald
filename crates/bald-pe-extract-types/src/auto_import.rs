use bald_pe_archive_names::ArchiveNames;

/// Each `__imp_` name's bare spelling and slot, as `(public, slot)` pairs.
pub fn aliases(par: &bald_par::Par, names: &mut ArchiveNames<'_>) -> Vec<(usize, usize)> {
    aliases_paired(par, names, &[])
}

/// [`aliases`], given some `__imp_` IDs' bare IDs (`usize::MAX`: unknown).
pub fn aliases_paired(par: &bald_par::Par, names: &mut ArchiveNames<'_>, bare_of: &[usize]) -> Vec<(usize, usize)> {
    names.import_aliases(par, bare_of)
}
