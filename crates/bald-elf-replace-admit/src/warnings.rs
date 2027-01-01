//! What a structural edit must preserve to repeat the cached diagnostics.
use bald_args_diagnostics::WarningDependency;
use bald_args_elf::ElfArgs;
use bald_failure::Failure;
use bald_fast_relink_plan::ForeignChanges;
use bald_input_cache_format::Loaded;
use bald_input_fingerprint::SectionCheck;
use bald_input_types::SectionId;

pub enum Replay {
    AnyEdit,
    UnchangedInputs,
}

impl Replay {
    pub fn for_edit(loaded: &Loaded<'_>, changes: &ForeignChanges, elf: &ElfArgs) -> Self {
        if !elf.linking.ld_lld && !unwarned(loaded, || changes.files.iter().map(|input| input.data)) {
            Self::UnchangedInputs
        } else if changes.cache.warnings.is_empty() || proved(loaded, changes, elf).is_ok() {
            Self::AnyEdit
        } else {
            Self::UnchangedInputs
        }
    }
}

/// Whether none of `objects`, files the edit changes or adds, names a symbol
/// whose use an input of the last full link warns of.
pub fn unwarned<'o, I: Iterator<Item = &'o [u8]>>(loaded: &Loaded<'_>, objects: impl Fn() -> I) -> bool {
    names_warned(loaded, objects) == Some(false)
}

fn names_warned<'o, I: Iterator<Item = &'o [u8]>>(loaded: &Loaded<'_>, objects: impl Fn() -> I) -> Option<bool> {
    let mut notes = loaded.decode_notes()?;
    for _ in 0..notes.counts.notes {
        notes.cursor.next_note()?;
    }
    for _ in 0..notes.counts.misses {
        let path = notes.cursor.next_path()?.path;
        let Some(name) = bald_input_cache_notes::null_only::warned(path) else { continue };
        let name = [&name[..], &[0]].concat();
        if objects().any(|data| memchr::memmem::find(data, &name).is_some()) {
            return Some(true);
        }
    }
    Some(false)
}

/// Compare every retained record in order, including identical messages.
/// A missing, older or unrecognised dependency cannot justify a changed input.
fn proved(loaded: &Loaded<'_>, changes: &ForeignChanges, elf: &ElfArgs) -> Result<(), Failure> {
    let mut notes = loaded.decode_notes().ok_or(Failure::Unproven)?;
    for _ in 0..notes.counts.notes {
        notes.cursor.next_note().ok_or(Failure::Unproven)?;
    }
    let mut expected = changes.cache.warnings.iter();
    let mut check_inputs = false;
    for _ in 0..notes.counts.misses {
        let path = notes.cursor.next_path().ok_or(Failure::Unproven)?.path;
        let Some((text, dependency)) = bald_input_cache_notes::diagnostic(path) else { continue };
        if expected.next().ok_or(Failure::Unproven)? != text {
            return Err(Failure::Unproven);
        }
        match dependency {
            WarningDependency::Command => {}
            WarningDependency::CommonResolution if elf.diagnostics.warn_common => check_inputs = true,
            WarningDependency::StackContributors if elf.layout.execstack.is_none() => check_inputs = true,
            WarningDependency::Unknown | WarningDependency::CommonResolution | WarningDependency::StackContributors => {
                return Err(Failure::Unproven);
            }
        }
    }
    if expected.next().is_some() {
        return Err(Failure::Unproven);
    }
    if check_inputs {
        if changes.cache.rename.is_some() || changes.churn.is_some() {
            return Err(Failure::Unproven);
        }
        for input in &changes.files {
            let entry = loaded.index.get(input.cache_path.as_bytes()).ok_or(Failure::Unproven)?;
            same_interface(entry.patch(), input.data)?;
        }
    }
    Ok(())
}

/// A loose object can grow without changing its stack marker, its definitions
/// or the symbols it references. Check the same masked headers and symbol
/// tables as an in-place patch. Aggregated sections include the section name
/// table, groups and relocation tables. A changed archive has no such
/// single-object proof. Its unchanged-member proof remains available.
fn same_interface(patch: &[u8], data: &[u8]) -> Result<(), Failure> {
    let old = bald_input_cache_fingerprint::decode_patch_blob(patch).ok_or(Failure::Unproven)?;
    if !old.incremental {
        return Err(Failure::Unproven);
    }
    let new = bald_input_fingerprint::fingerprint_for_patch_reusing(
        data,
        &|i| old.check(SectionId::from_usize_unchecked(i)) == SectionCheck::Output,
        &old.window_proofs,
    )
    .ok_or(Failure::Unproven)?;
    let aggregated = |i| old.check(SectionId::from_usize_unchecked(i)) == SectionCheck::Aggregate;
    (old.arch == new.arch
        && old.symtab_idx == new.symtab_idx
        && old.sechash.len() == new.secs.len()
        && old.shdr_hash == new.shdr_hash
        && old.strtab_hash == new.strtab_hash
        && old.masked_symtab_hash == new.masked_symtab_hash
        && old.sym_sizes.len() == new.sym_sizes.len()
        && bald_input_fingerprint::aggregate_hash(&new.secs, aggregated) == old.aggregate_hash)
        .then_some(())
        .ok_or(Failure::Unproven)?;
    // The masked hash omits compact sizes. Only global functions may change size among exported symbols.
    // In particular, a data definition can change a COMMON discrepancy.
    let view = bald_elf64_view::Elf64View::parse(data).map_err(|_| Failure::Unproven)?;
    let section = view.section(new.symtab_idx.ok_or(Failure::Unproven)?.index()).ok_or(Failure::Unproven)?;
    let table = bald_elf64_view::SymbolTable::parse(data, section).map_err(|_| Failure::Unproven)?;
    let sizes = old.sym_sizes.iter().zip(&new.sym_sizes).skip(section.info() as usize);
    table
        .globals()
        .zip(sizes)
        .all(|(symbol, (before, after))| before == after || symbol.info() & 0xf == bald_elf_types::STT_FUNC)
        .then_some(())
        .ok_or(Failure::Unproven)
}
