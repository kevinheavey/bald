//! GNU ld's `.gnu.warning` and `.gnu.warning.SYM` messages, which ld.lld
//! does not deliver.
use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_dynamic::SharedObject;
use bald_input_types::FileRef;
use bald_layout_placement::Placement;
use bald_layout_types::LinkWarning;
use bald_resolve_types::{Definition, Resolution};
use rayon::prelude::*;

/// Report the inputs' `.gnu.warning` text, and each `.gnu.warning.SYM`
/// whose symbol another input references.
#[expect(clippy::too_many_arguments, reason = "the link's `Par` joins the inputs it already took")]
pub fn report(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    warnings: &[LinkWarning<'_>],
    resolution: &Resolution<'_>,
    entry: &[u8],
    gc: bool,
    live: Option<&[&mut [Placement]]>,
    diagnostics: &Diagnostics,
) -> Result<()> {
    for object in files.iter().filter(|o| o.name_flags.gnu_warnings()) {
        if let Some((index, _)) =
            object.sections.iter().enumerate().find(|(_, h)| object.section_name(h) == b".gnu.warning")
        {
            let text = String::from_utf8_lossy(object.section_bytes(index)?);
            diagnostics.warn(format_args!("{}: warning: {}", object.name, text.trim_end_matches('\0')));
        }
    }
    let all_warnings;
    let warnings = if gc {
        // GNU diagnostics belong to the input's warning contract even when
        // GC collects the allocated message section. No ordinary link scans
        // extra section names; the GC route first screens each string table.
        all_warnings = collect_link_warnings(files)?;
        &all_warnings
    } else {
        warnings
    };
    // `.gnu.warning.SYM`: report a warning only when some other input
    // references the symbol, not merely because its defining object exists.
    for warning in warnings {
        let symbol = warning.symbol;
        let referenced = symbol == entry
            || resolution
                .lookup(symbol)
                .is_some_and(|global| global.strong_reference() == Some(bald_resolve_types::StrongReference::Forced))
            || par.iter(files).enumerate().any(|(file, object)| {
                let first = object.first_global.min(object.symbols.len());
                object.symbols[first..].iter().enumerate().any(|(index, candidate)| {
                    let tail = object.sym_name_tail(candidate);
                    candidate.is_undef()
                        && candidate.binding() != bald_elf_types::STB_WEAK
                        && tail.starts_with(symbol)
                        && tail.get(symbol.len()) == Some(&0)
                        && live.is_none_or(|placements| live_reference(object, placements[file], first + index))
                })
            });
        if referenced {
            let text = String::from_utf8_lossy(warning.text);
            let text = text.trim_end_matches('\0');
            // GNU ld names the first reference in input order, as for an
            // undefined reference; one only `-u` or the entry makes has none.
            match first_reference(files, symbol, live) {
                Some(site) => {
                    let lines = bald_undefined_references::lines::LineCache::new(false);
                    let symbol = |name: &[u8]| diagnostics.symbol(name).into_owned();
                    let at = bald_undefined_references::gnu_located((files, &lines), site, symbol, &mut None);
                    diagnostics.warn(format_args!("{at}: warning: {text}"));
                }
                None => diagnostics.warn(format_args!("{text}")),
            }
        }
    }
    Ok(())
}

/// The (file, section, offset) of the first relocation in input order that
/// refers to `symbol` from a live allocated section.
#[cold]
fn first_reference(
    files: &[FileRef<'_>],
    symbol: &[u8],
    live: Option<&[&mut [Placement]]>,
) -> Option<(usize, usize, u64)> {
    files.iter().enumerate().find_map(|(file, object)| {
        let first = object.first_global.min(object.symbols.len());
        let wanted: Vec<usize> = (first..object.symbols.len())
            .filter(|&index| {
                let candidate = &object.symbols[index];
                let tail = object.sym_name_tail(candidate);
                candidate.is_undef() && tail.starts_with(symbol) && tail.get(symbol.len()) == Some(&0)
            })
            .collect();
        if wanted.is_empty() {
            return None;
        }
        (0..object.sections.len()).find_map(|shndx| {
            let kept = live.is_none_or(|placements| placements[file][shndx].out_sec.output_section().is_some());
            if object.sections[shndx].sh_flags & bald_elf_types::SHF_ALLOC == 0 || !kept {
                return None;
            }
            let relas = object.relas_for(shndx).ok()?;
            relas
                .into_iter()
                .find(|rela| wanted.contains(&(rela.sym() as usize)))
                .map(|rela| (file, shndx, rela.r_offset))
        })
    })
}

/// Whether a section `--gc-sections` kept refers to symbol `si`: a
/// reference only collected code made does not trigger the symbol's
/// `.gnu.warning.SYM` (GNU ld PR 31067).
#[cold]
fn live_reference(object: &FileRef<'_>, placements: &[Placement], si: usize) -> bool {
    placements.iter().enumerate().any(|(shndx, placement)| {
        placement.out_sec.output_section().is_some()
            && object.sections[shndx].sh_flags & bald_elf_types::SHF_ALLOC != 0
            && object.relas_for(shndx).is_ok_and(|relas| relas.into_iter().any(|rela| rela.sym() as usize == si))
    })
}

/// The symbols whose use the input objects warn of.
pub fn warned<'link>(files: &[FileRef<'link>]) -> Result<Vec<&'link [u8]>> {
    Ok(collect_link_warnings(files)?.into_iter().map(|warning| warning.symbol).collect())
}

fn collect_link_warnings<'link>(files: &[FileRef<'link>]) -> Result<Vec<LinkWarning<'link>>> {
    let mut warnings = Vec::new();
    for object in files {
        // Parsing flags every section named `.gnu.warning*`; most objects
        // have none, so their string tables need no search.
        if !object.name_flags.gnu_warnings() || memchr::memmem::find(object.shstrtab, b".gnu.warning.").is_none() {
            continue;
        }
        for (index, header) in object.sections.iter().enumerate() {
            if !bald_layout_bin_names::name_irrelevant_type(header.sh_type)
                && let Some(symbol) = object.section_name(header).strip_prefix(b".gnu.warning.")
            {
                warnings.push(LinkWarning { symbol, text: object.section_bytes(index)? });
            }
        }
    }
    Ok(warnings)
}

pub fn report_dso(dsos: &[SharedObject<'_>], resolution: &Resolution<'_>, diagnostics: &Diagnostics) {
    for (index, dso) in dsos.iter().enumerate() {
        for &(symbol, text) in dso.link_warnings() {
            let Some(global) = resolution.lookup(symbol) else {
                continue;
            };
            // A weak reference does not trigger GNU's warning. Neither does
            // a warning in a library whose definition lost to another input.
            if global.strong_reference().is_some()
                && matches!(global.def, Definition::Dynamic { source, .. }
                    if source.dso().is_some_and(|id| id.index() == index))
            {
                diagnostics.warn(format_args!("{}", String::from_utf8_lossy(text).trim_end_matches('\0')));
            }
        }
    }
}
