//! Input-section edits mold offers on the command line: `--zero-to-bss`
//! turns all-zero data into BSS, and `--discard-section` leaves sections of
//! a given name out. Script COMMON discards run after resolution and GC.

use anyhow::Result;
use bald_layout_script_flags::relocations_discarded_in;
use bald_script_claim::{Claim, Discards, FileClaims};
use rayon::prelude::*;
use std::collections::BTreeSet;
pub mod ctf;
mod excluded;
pub mod stabs;

use bald_elf_abi::Shdr;
use bald_elf_types::{
    SHF_ALLOC, SHF_COMPRESSED, SHF_EXCLUDE, SHF_EXECINSTR, SHF_LINK_ORDER, SHF_MERGE, SHF_TLS, SHF_WRITE, SHT_NOBITS,
    SHT_PROGBITS,
};
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, ObjectFile};
use bald_layout_bin_names::{name_irrelevant_type, output_name};
use bald_resolve_types::{Definition, Resolution};
use bald_script_sections::{Place, Sections};

/// Give `object`'s sections these contents and alignments, in order.
fn override_sections<'link>(
    storage: &'link LinkStorage,
    object: &mut ObjectFile<'link>,
    edits: impl IntoIterator<Item = (usize, (&'link [u8], u64))>,
) {
    let mut contents = object.decompressed.cloned().unwrap_or_default();
    for (index, edit) in edits {
        contents.insert(index as u32, edit);
    }
    object.decompressed = Some(contents.retain(storage));
}

/// Discard allocated COMMON after GC has selected the live references. The
/// winning definition still participates in resolution: a strong definition
/// that superseded a tentative one must survive, as must tentative `-r` output.
pub fn discard_common(
    par: &bald_par::Par,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    script: Option<&Sections>,
    files: &[FileRef<'_>],
    discarded: &[Option<Vec<bool>>],
    resolution: &mut Resolution<'_>,
) -> Result<()> {
    let Some(script) = script.filter(|_| resolution.has_common) else {
        return Ok(());
    };
    let selected = bald_layout_common_storage::selected(script);
    let mut all = matches!(script.common_place(), Some(Place::Discard));
    if !selected && !all {
        return Ok(());
    }
    if selected && !script.commands().iter().any(|command| matches!(command, bald_script_sections::Command::Discard(specs) if specs.iter().any(|spec| spec.common))) {
        return Ok(());
    }
    let mut need_owners = selected;
    if selected {
        let mut inputs = files.iter().filter(|file| file.symbols.iter().any(|symbol| symbol.is_common()));
        if let Some(first) = inputs.next()
            && inputs.next().is_none()
        {
            if !matches!(script.common_home(first.origin.source(first.name)), Some(Place::Discard)) {
                return Ok(());
            }
            all = true;
            need_owners = false;
        }
    }
    let owners = need_owners.then(|| bald_layout_common_storage::owners(par, files, resolution));
    let mut changed = false;
    if let Some(owners) = owners {
        for (id, owner) in owners {
            if matches!(
                script.common_home(files[owner.file.index()].origin.source(files[owner.file.index()].name)),
                Some(Place::Discard)
            ) && let Definition::Common { size, .. } = resolution.globals[id.index()].def
            {
                resolution.globals[id.index()].def = Definition::DiscardedCommon { size };
                changed = true;
            }
        }
    } else if all {
        for global in &mut resolution.globals {
            if let Definition::Common { size, .. } = global.def {
                global.def = Definition::DiscardedCommon { size };
                changed = true;
            }
        }
    }
    if !changed {
        return Ok(());
    }
    let check = |(fi, file): (usize, &FileRef<'_>)| -> Result<()> {
        let mut claims = FileClaims::new(script, file.origin.source(file.name));
        for (si, section) in file.sections.iter().enumerate() {
            if section.sh_flags & SHF_ALLOC == 0 || discarded[fi].as_ref().is_some_and(|mask| mask[si]) {
                continue;
            }
            if relocations_discarded_in(&mut claims, file.section_name(section), section.sh_flags) {
                continue;
            }
            for relocation in file.relas_for(si)? {
                let Some(local) = (relocation.sym() as usize).checked_sub(file.first_global) else { continue };
                let Some(&id) = resolution.file_globals[fi].get(local) else { continue };
                let global = &resolution.globals[id.index()];
                if matches!(global.def, Definition::DiscardedCommon { .. }) {
                    return Err(bald_error::invalid_invocation(format!(
                        "{}: `{}` referenced in section `{}`: defined in discarded section `COMMON'",
                        file.name,
                        diagnostics.symbol(global.name()),
                        String::from_utf8_lossy(file.section_name(section)),
                    )));
                }
            }
        }
        Ok(())
    };
    // The first file's error, whichever thread met one first.
    par.iter(files).enumerate().find_map_first(|input| check(input).err()).map_or(Ok(()), Err)
}

/// What a script claims of the file.
fn claims_of<'s, 'f>(script: Option<&'s Sections>, file: &ObjectFile<'f>) -> Option<FileClaims<'s, 'f>> {
    script.map(|script| FileClaims::new(script, file.origin.source(file.name)))
}

/// Excluded definitions are restored and diagnosed for the same live
/// referrers. Skip dead sections before looking up names or script rules.
#[inline]
fn reference_source<'a>(
    file: &ObjectFile<'a>,
    index: usize,
    discarded: Option<&[bool]>,
    gone: &[bool],
    claims: &mut Option<FileClaims<'_, '_>>,
) -> Option<&'a [u8]> {
    let section = &file.sections[index];
    if section.sh_flags & SHF_ALLOC == 0
        || discarded.is_some_and(|mask| mask[index])
        || gone.get(index) == Some(&true)
        || section.sh_flags & SHF_LINK_ORDER != 0 && gone.get(section.sh_link as usize) == Some(&true)
    {
        return None;
    }
    let name = file.section_name(section);
    if file.is_eh_frame(name)
        || name == b".gcc_except_table"
        || claims.as_mut().is_some_and(|claims| relocations_discarded_in(claims, name, section.sh_flags))
    {
        return None;
    }
    Some(name)
}

/// A live allocated section's relocation against a global whose defining
/// section a script's `/DISCARD/` removed, or that a final link drops
/// silently (any `SHF_EXCLUDE` section, a non-empty `.note.GNU-stack`, GCC
/// LTO IR, and under GNU ld `.gnu.warning.*`), would otherwise resolve
/// to zero, and is diagnosed. GNU ld refuses executable references, but
/// accepts some shared links with a zero relative relocation; Bald keeps the
/// stricter diagnostic. `.eh_frame` and `.gcc_except_table` are exempt as in
/// GNU ld. LLD partial links defer these references; GNU partial links still
/// enforce /DISCARD/, while preserving ordinary SHF_EXCLUDE sections. Under
/// `--noinhibit-exec` (`report_only`) each is reported and the link goes on
/// to write its output, as GNU ld's does.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn check_script_discarded_references(
    par: &bald_par::Par,
    (diagnostics, lld, relocatable): (&bald_args_diagnostics::Diagnostics, bool, bool),
    report_only: bool,
    shared_imports: bool,
    script: Option<Option<&Sections>>,
    files: &[FileRef<'_>],
    discarded: &[Option<Vec<bool>>],
    resolution: &mut Resolution<'_>,
) -> Result<()> {
    let Some(script) = script else {
        return Ok(());
    };
    // `--orphan-handling=discard` discards as `/DISCARD/` does.
    let discards = script.and_then(Discards::new);
    let script = script.filter(|_| discards.is_some());
    let excluded = |file: &FileRef<'_>, shdr: &Shdr| {
        !relocatable
            && bald_section_class::features::excluded(
                shdr,
                file.shstrtab.get(shdr.sh_name as usize..).unwrap_or_default(),
                lld,
            )
    };
    if script.is_none() && (relocatable || !files.iter().any(|file| file.section_features.has_excluded(lld))) {
        return Ok(());
    }
    let dropped = |fi: usize, si: usize| discarded[fi].as_ref().is_some_and(|mask| mask[si]);
    let section_gone =
        |fi: usize, file: &FileRef<'_>, si: usize, shdr: &Shdr, claims: &mut Option<FileClaims<'_, '_>>| {
            !name_irrelevant_type(shdr.sh_type)
                && (excluded(file, shdr)
                    || !dropped(fi, si)
                        && discards.zip(claims.as_mut()).is_some_and(|(discards, claims)| {
                            discards.contains_in(claims, file.section_name(shdr), shdr.sh_flags)
                        }))
        };
    // Without script patterns, inspect winning definitions before allocating
    // masks for every section. Only these can need a report or import rewrite.
    let excluded = if relocatable {
        excluded::Definitions::default()
    } else {
        excluded::unresolved_definitions(files, resolution, lld)
    };
    let definitions_checked = script.is_none();
    let dropped_locals = !lld
        && !relocatable
        && files.iter().enumerate().any(|(fi, file)| {
            let mut claims = claims_of(script, file);
            file.section_features.has_excluded(lld)
                && (0..file.first_global).any(|si| {
                    file.sym_real_section(si).is_some_and(|section| {
                        section_gone(fi, file, section.index(), &file.sections[section.index()], &mut claims)
                    })
                })
        });
    if definitions_checked
        && !dropped_locals
        && excluded.is_empty()
        && !par.iter(&resolution.globals).any(|global| {
            let Definition::Section(id) = global.def else {
                return false;
            };
            let file = &files[id.file.index()];
            if file.common_storage.is_some() || !file.section_features.has_excluded(lld) {
                return false;
            }
            file.sym_real_section(id.sym.index()).is_some_and(|section| {
                file.sections.get(section.index()).is_some_and(|shdr| {
                    section_gone(id.file.index(), file, section.index(), shdr, &mut claims_of(script, file))
                })
            })
        })
    {
        return Ok(());
    }
    let gone: Vec<Vec<bool>> = par
        .iter(files)
        .enumerate()
        .map(|(fi, file)| {
            // Without a script, the reader already knows which files have
            // no exclusions. An empty mask keeps all of their sections.
            if file.common_storage.is_some() || (definitions_checked && !file.section_features.has_excluded(lld)) {
                return Vec::new();
            }
            let mut claims = claims_of(script, file);
            let sections = file.sections.iter().enumerate();
            sections.map(|(si, shdr)| section_gone(fi, file, si, shdr, &mut claims)).collect()
        })
        .collect();
    excluded::restore_referenced(files, discarded, &gone, script, resolution, excluded)?;
    if shared_imports && lld {
        // LLD shared links demote visible excluded definitions to imports.
        // Preserve a real dynamic identity, not a silently zero-valued address.
        par.iter_mut(&mut resolution.globals).for_each(|global| {
            if global.visibility != 0 {
                return;
            }
            let Definition::Section(id) = global.def else {
                return;
            };
            let object = &files[id.file.index()];
            let symbol = &object.symbols[id.sym.index()];
            if object.sym_real_section(id.sym.index()).is_some_and(|section| {
                gone[id.file.index()].get(section.index()) == Some(&true)
                    && object.sections[section.index()].sh_flags & SHF_EXCLUDE != 0
                    && !discards.is_some_and(|discards| {
                        discards.contains(
                            object.origin.source(object.name),
                            object.section_name(&object.sections[section.index()]),
                            object.sections[section.index()].sh_flags,
                        )
                    })
            }) {
                global.def = Definition::Dynamic {
                    source: bald_resolve_types::DynamicSource::UNRESOLVED,
                    sym_type: symbol.sym_type(),
                    size: 0,
                    weak: symbol.binding() == bald_elf_types::STB_WEAK,
                };
            }
        });
    }
    let defined_in_gone = |global: &bald_resolve_types::Global| {
        global.def.section().is_some_and(|r| {
            files[r.file.index()]
                .sym_real_section(r.sym.index())
                .is_some_and(|section| gone[r.file.index()].get(section.index()) == Some(&true))
        })
    };
    let local_partial = relocatable && !lld && script.is_some();
    if !local_partial
        && (!definitions_checked || (shared_imports && lld))
        && !par.iter(&resolution.globals).any(defined_in_gone)
    {
        return Ok(());
    }
    // After restoration, only a discarded global can require checking a
    // different object's relocations. Keep lazy CREL decoding errors visible.
    let local_only = definitions_checked && dropped_locals && !par.iter(&resolution.globals).any(defined_in_gone);
    let reports = par.iter(files).enumerate().map(|(fi, file)| -> Result<Vec<String>> {
        if local_only && file.lazy_relas.is_empty() && !gone[fi].contains(&true) {
            return Ok(Vec::new());
        }
        let mut reports = Vec::new();
        let mut claims = claims_of(script, file);
        for si in 0..file.sections.len() {
            let Some(name) = reference_source(file, si, discarded[fi].as_deref(), &gone[fi], &mut claims) else {
                continue;
            };
            for relocation in file.relas_for(si)? {
                let symbol = relocation.sym() as usize;
                let Some(local) = symbol.checked_sub(file.first_global) else {
                    if (local_partial || dropped_locals)
                        && let Some(target) = file.sym_real_section(symbol)
                        && gone[fi].get(target.index()) == Some(&true)
                    {
                        let section_symbol = file.symbols[symbol].sym_type() == bald_elf_types::STT_SECTION;
                        let target_name = file.section_name(&file.sections[target.index()]);
                        let text = format!(
                            "`{}' referenced in section `{}' of {}: defined in discarded section `{}'{}",
                            diagnostics.symbol(if section_symbol {
                                target_name
                            } else {
                                file.sym_name(&file.symbols[symbol])
                            }),
                            String::from_utf8_lossy(name),
                            file.name,
                            String::from_utf8_lossy(target_name),
                            if section_symbol { format!(" of {}", file.name) } else { String::new() },
                        );
                        if !report_only {
                            return Err(bald_error::invalid_invocation(text));
                        }
                        reports.push(text);
                    }
                    continue;
                };
                let Some(&id) = resolution.file_globals[fi].get(local) else {
                    continue;
                };
                let global = &resolution.globals[id.index()];
                if let Definition::Section(r) = global.def
                    && defined_in_gone(global)
                {
                    let owner = &files[r.file.index()];
                    let target = owner.sym_real_section(r.sym.index()).unwrap();
                    let text = format!(
                        "`{}' referenced in section `{}' of {}: defined in discarded section `{}' of {}",
                        diagnostics.symbol(global.name()),
                        String::from_utf8_lossy(name),
                        file.name,
                        String::from_utf8_lossy(owner.section_name(&owner.sections[target.index()])),
                        owner.name,
                    );
                    if !report_only {
                        return Err(bald_error::invalid_invocation(text));
                    }
                    reports.push(text);
                }
            }
        }
        Ok(reports)
    });
    for text in reports.collect::<Result<Vec<_>>>()?.into_iter().flatten() {
        if lld {
            diagnostics.warn(format_args!("{text}"));
            continue;
        }
        eprintln!("bald: error: {text} (--noinhibit-exec: writing the output anyway)");
    }
    Ok(())
}

/// `--zero-to-bss`: give every writable data section that holds nothing but
/// zero bytes and is not relocated the type `SHT_NOBITS`, so the output keeps
/// its address range without storing it. A compiler puts zero-initialized
/// data in `.bss` by itself, except for a section it was told to name
/// (`__attribute__((section(".x")))`) or under `-fno-zero-initialized-in-bss`.
///
/// Objects are frozen once parsed, so an object with such a section is
/// replaced by a copy whose section headers say NOBITS; the rest of the link
/// then treats those sections as it treats any other BSS. Beyond mold's
/// conditions this leaves alone what would break as BSS: TLS data (the TLS
/// template's NOBITS tail is `.tbss`'s alone), `.data.rel.ro` (it must stay
/// inside the RELRO run), and mergeable or compressed sections, whose bytes
/// have other readers.
pub fn zero_to_bss<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    files: &mut [FileRef<'link>],
) -> Result<()> {
    // Keep mixed identifier arrays contiguous for their start/stop bounds.
    // Fully zero arrays can still become NOBITS; naturally incompatible input
    // types retain their distinct orphan identities.
    let mut mixed_identifiers = std::collections::BTreeSet::new();
    for object in files.iter() {
        for (index, section) in object.sections.iter().enumerate() {
            if section.sh_type != SHT_PROGBITS {
                continue;
            }
            let name = object.section_name(section);
            if bald_elf_types::is_c_identifier(name) && !converts(object, index, section)? {
                mixed_identifiers.insert(name);
            }
        }
    }
    let edited = par
        .iter(&*files)
        .map(|obj| {
            let mut zero = Vec::new();
            for (index, shdr) in obj.sections.iter().enumerate() {
                if converts(obj, index, shdr)? && !mixed_identifiers.contains(obj.section_name(shdr)) {
                    zero.push(index);
                }
            }
            if zero.is_empty() {
                return Ok(None);
            }
            let mut sections = obj.sections.to_vec();
            for index in zero {
                sections[index].sh_type = SHT_NOBITS;
            }
            let sections: &'link [Shdr] = storage.retain(sections).as_slice();
            let edited: FileRef<'link> = storage.retain_no_drop(ObjectFile { sections, ..**obj });
            Ok(Some(edited))
        })
        .collect::<Vec<Result<_>>>();
    for (file, edited) in files.iter_mut().zip(edited) {
        if let Some(edited) = edited? {
            *file = edited;
        }
    }
    Ok(())
}

fn converts(obj: &ObjectFile<'_>, index: usize, shdr: &Shdr) -> Result<bool> {
    const REQUIRED: u64 = SHF_ALLOC | SHF_WRITE;
    const EXCLUDED: u64 = SHF_EXECINSTR | SHF_TLS | SHF_MERGE | SHF_COMPRESSED;
    if shdr.sh_type != SHT_PROGBITS
        || shdr.sh_flags & (REQUIRED | EXCLUDED) != REQUIRED
        || shdr.sh_size == 0
        || obj.relocation_count(index) != 0
        || output_name(obj.section_name(shdr)) == b".data.rel.ro"
    {
        return Ok(false);
    }
    // OR-folding a chunk vectorizes where a byte-at-a-time early exit
    // would not; data sections are small enough that finishing a chunk
    // past the first nonzero byte costs nothing.
    Ok(obj.section_bytes(index)?.chunks(256).all(|chunk| chunk.iter().fold(0, |acc, &byte| acc | byte) == 0))
}

/// `--discard-section=NAME`: input sections of exactly these names join the
/// COMDAT discard masks, so they are dropped the way a losing group member
/// is, and a symbol defined in one is not a definition — a reference to it
/// is undefined, as with mold. A kept allocated section that reaches into a
/// discarded one through a local symbol would otherwise point at address
/// zero, so that is an error, worded as GNU ld words it.
pub fn discard_sections(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    names: &BTreeSet<String>,
    script: Option<&Sections>,
    discarded: &mut [Option<Vec<bool>>],
) -> Result<()> {
    par.iter(files).zip(par.iter_mut(discarded)).try_for_each(|(obj, mask)| {
        for (index, shdr) in obj.sections.iter().enumerate() {
            if name_irrelevant_type(shdr.sh_type) {
                continue;
            }
            let name = obj.section_name(shdr);
            if std::str::from_utf8(name).is_ok_and(|name| names.contains(name)) {
                mask.get_or_insert_with(|| vec![false; obj.sections.len()])[index] = true;
            }
        }
        match mask {
            Some(mask) => check_local_references(obj, mask, script),
            None => Ok(()),
        }
    })
}

fn check_local_references(obj: &ObjectFile<'_>, mask: &[bool], script: Option<&Sections>) -> Result<()> {
    let mut claims = claims_of(script, obj);
    for (index, shdr) in obj.sections.iter().enumerate() {
        if mask[index] || shdr.sh_flags & SHF_ALLOC == 0 || name_irrelevant_type(shdr.sh_type) {
            continue;
        }
        let name = obj.section_name(shdr);
        if claims.as_mut().is_some_and(|claims| relocations_discarded_in(claims, name, shdr.sh_flags)) {
            continue;
        }
        // `.eh_frame` drops the FDE of a discarded function, and a
        // SHF_LINK_ORDER section goes with the section it is linked to.
        if obj.is_eh_frame(obj.section_name(shdr))
            || (shdr.sh_flags & SHF_LINK_ORDER != 0 && mask.get(shdr.sh_link as usize).is_some_and(|&gone| gone))
        {
            continue;
        }
        for rela in obj.relas_for(index)? {
            let symbol = rela.sym() as usize;
            if symbol == 0 || symbol >= obj.first_global {
                continue;
            }
            let Some(target) = obj.sym_real_section(symbol) else {
                continue;
            };
            if mask.get(target.index()).is_some_and(|&gone| gone) {
                let target = &obj.sections[target.index()];
                let sym = &obj.symbols[symbol];
                let name = match obj.sym_name(sym) {
                    b"" => obj.section_name(target),
                    name => name,
                };
                return Err(bald_error::invalid_invocation(format!(
                    "`{}' referenced in section `{}' of {}: defined in discarded section `{}'",
                    String::from_utf8_lossy(name),
                    String::from_utf8_lossy(obj.section_name(shdr)),
                    obj.name,
                    String::from_utf8_lossy(obj.section_name(target)),
                )));
            }
        }
    }
    Ok(())
}

/// Resolution excludes final-link definitions before checking for duplicates.
/// Keep ordinary object links allocation-free using the parser's cached screen.
pub fn symbol_discard_masks(
    files: &[FileRef<'_>],
    discarded: &[Option<Vec<bool>>],
    lld: bool,
) -> Option<Vec<Option<Vec<bool>>>> {
    let mut result = None;
    for (fi, file) in files.iter().enumerate() {
        if !file.section_features.has_excluded(lld) {
            continue;
        }
        for (si, section) in file.sections.iter().enumerate() {
            if section.sh_flags & SHF_EXCLUDE == 0 {
                continue;
            }
            let masks = result.get_or_insert_with(|| discarded.to_vec());
            masks[fi].get_or_insert_with(|| vec![false; file.sections.len()])[si] = true;
        }
    }
    result
}
