use anyhow::{Context as _, Result};
use bald_args_common::IcfArg;
use bald_args_diagnostics::Diagnostics;
use bald_elf_reports::write_symbol_counts;
use bald_input_types::{FileRef, InputSectionId, SectionFold};
use bald_resolve_types as resolve;
use bald_timing::Timer;
use std::io::Write as _;
use std::path::Path;
#[derive(Clone, Copy)]
pub struct WhyLiveOptions<'a> {
    pub symbols: &'a [String],
    pub gc_sections: bool,
    pub entry: &'a [u8],
}
#[derive(Clone, Copy)]
pub struct IcfOptions<'a> {
    pub binding: bald_layout_dyn_common::binding::BindingPolicy<'a>,
    pub merge_prescan: Option<&'a bald_layout_bin_merge_dedup::Prescanned<'a>>,
    pub prescan: Option<&'a bald_layout_bin_classify::PreClass<'a>>,
    pub stats: bool,
    pub mode: IcfArg,
    pub relocatable: bool,
    pub keep_unique: &'a [String],
    pub keep_text_prefix: bool,
    pub print_sections: bool,
    pub ignore_data_address_equality: bool,
    /// -shared or --export-dynamic: every eligible definition is exported.
    pub exports_all: bool,
    pub version_script: Option<&'a bald_version_script::VersionScript>,
    pub dynamic_list: Option<&'a bald_version_script::DynamicList>,
    pub script: Option<&'a bald_script_sections::Sections>,
}
#[derive(Clone, Copy)]
pub struct PostResolutionOptions<'a> {
    pub no_define_common: bool,
    /// An executable: commons that are not allocated stay undefined.
    pub executable: bool,
    pub why_live: WhyLiveOptions<'a>,
    pub symbol_counts: Option<&'a Path>,
    pub icf: IcfOptions<'a>,
}
pub struct PostResolutionRequest<'a, 'link> {
    pub options: PostResolutionOptions<'a>,
    pub timer: &'a mut Timer,
    pub output_transaction: &'a bald_output_io::OutputTransaction,
    pub files: &'a [FileRef<'link>],
    pub dsos: &'a [bald_dynamic::SharedObject<'link>],
    pub needed: &'a [bald_dynamic::SharedObject<'link>],
    pub archive_counts: &'a [(String, usize, usize)],
    pub arch: bald_elf_types::Arch,
    pub resolution: &'a mut resolve::Resolution<'link>,
    pub discarded: &'a mut [Option<Vec<bool>>],
}

pub fn apply(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    request: PostResolutionRequest<'_, '_>,
) -> Result<Vec<SectionFold>> {
    let PostResolutionRequest {
        options,
        timer,
        output_transaction,
        files,
        dsos,
        needed,
        archive_counts,
        arch,
        resolution,
        discarded,
    } = request;
    if options.no_define_common {
        for global in &mut resolution.globals {
            if matches!(global.def, resolve::Definition::Common { .. })
                && options.executable
                && !dsos.iter().any(|dso| dso.definition(global.name()).is_some())
            {
                // Nothing defines an executable's inhibited common at run time.
                return Err(bald_error::resolution(format!(
                    "undefined reference to `{}' (INHIBIT_COMMON_ALLOCATION leaves the common unallocated)",
                    String::from_utf8_lossy(global.name())
                )));
            }
            if matches!(global.def, resolve::Definition::Common { .. }) {
                global.def = resolve::Definition::Dynamic {
                    source: resolve::DynamicSource::UNRESOLVED,
                    sym_type: bald_elf_types::STT_OBJECT,
                    size: 0,
                    weak: false,
                };
            }
        }
    }
    report_why_live(diagnostics, options.why_live, files, resolution, discarded, options.icf.binding.lld)?;
    timer.phase("gc");
    if let Some(path) = options.symbol_counts {
        timer
            .exclude(|| write_symbol_counts(par, path, output_transaction, files, dsos, resolution, archive_counts))?;
    }
    let mode = match (options.icf.mode, options.icf.relocatable) {
        (IcfArg::None, _) | (_, true) => return Ok(Vec::new()),
        (IcfArg::Safe, false) => bald_icf_types::IcfMode::Safe,
        (IcfArg::All, false) => bald_icf_types::IcfMode::All,
    };
    let folds = compute_icf(par, diagnostics, options.icf, mode, files, (dsos, needed), resolution, discarded, arch)?;
    timer.phase("icf");
    Ok(folds)
}

fn report_why_live(
    diagnostics: &Diagnostics,
    options: WhyLiveOptions<'_>,
    files: &[FileRef<'_>],
    resolution: &resolve::Resolution<'_>,
    discarded: &[Option<Vec<bool>>],
    lld: bool,
) -> Result<()> {
    if options.symbols.is_empty() {
        return Ok(());
    }
    if !options.gc_sections {
        diagnostics.warn(format_args!("--why-live: nothing was collected, so everything is live (--gc-sections)"));
    }
    let chains = bald_gc_why_live::why_live(files, resolution, discarded, options.entry, options.symbols, lld)?;
    // A glob can report millions of lines.
    let mut stdout = std::io::BufWriter::new(std::io::stdout().lock());
    let place = |&section: &InputSectionId| section_label(files, section);
    let mut write = || -> std::io::Result<()> {
        for chain in &chains {
            writeln!(
                stdout,
                "bald: live symbol: {} in {}",
                String::from_utf8_lossy(&chain.symbol),
                place(&chain.section)
            )?;
            for step in &chain.referrers {
                writeln!(stdout, ">>> referenced by {}", place(step))?;
            }
            writeln!(stdout, ">>> which is {}", chain.root_reason)?;
        }
        stdout.flush()
    };
    write().context("cannot write --why-live report")
}

#[expect(clippy::too_many_arguments, reason = "ICF keeps its phase inputs explicit")]
fn compute_icf(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    options: IcfOptions<'_>,
    mode: bald_icf_types::IcfMode,
    files: &[FileRef<'_>],
    (dsos, needed): (&[bald_dynamic::SharedObject<'_>], &[bald_dynamic::SharedObject<'_>]),
    resolution: &mut resolve::Resolution<'_>,
    discarded: &mut [Option<Vec<bool>>],
    arch: bald_elf_types::Arch,
) -> Result<Vec<SectionFold>> {
    // Share GC's answers, including misses, with the later dynamic export scan. Without GC, ICF performs those same lookups early, once.
    if !options.exports_all
        && (mode == bald_icf_types::IcfMode::Safe || !options.ignore_data_address_equality)
        && resolution.dso_name_globals.is_empty()
        && !dsos.is_empty()
    {
        resolution.dso_name_globals = bald_dynamic::map_export_names(par, (dsos, needed), resolution.batch_lookup());
    }
    let keep_unique = options
        .keep_unique
        .iter()
        .filter_map(|name| {
            use resolve::Definition as D;
            // lld warns unless the name is defined in an input section (COMMON's included) by now.
            let section = resolution.lookup(name.as_bytes()).and_then(|global| match global.def {
                D::Section(reference) => (files[reference.file.index()].sym_real_section(reference.sym.index()))
                    .map(|section| Some(InputSectionId::new(reference.file, section))),
                D::Common { .. } | D::DiscardedCommon { .. } => Some(None),
                D::LinkerDefined | D::Absolute { .. } | D::WeakUndef | D::DeferredUndef | D::Dynamic { .. } => None,
            });
            if section.is_none() && options.binding.lld {
                diagnostics.warn(format_args!("could not find symbol {name} to keep unique"));
            }
            section.flatten()
        })
        .collect::<rustc_hash::FxHashSet<_>>();
    let exported = exported_sections(par, options, files, resolution);
    let policy = bald_icf::AddressPolicy {
        binding: options.binding,
        merge_prescan: options.merge_prescan,
        keep_unique: &keep_unique,
        exported: &exported,
        ignore_data_address_equality: options.ignore_data_address_equality,
        diagnostics,
        script: options.script,
        keep_text_prefix: options.keep_text_prefix,
        prescan: options.prescan,
    };
    let bald_icf::Folding { mut folds, dependents } =
        bald_icf::compute_with_dependents(par, files, discarded, resolution, mode, arch, &policy)?;
    if arch.is_ppc64() && !options.binding.lld {
        bald_ppc64_tocs::folds::keep_apart(par, files, discarded, &mut folds);
    }
    if options.print_sections {
        let mut stdout = std::io::stdout().lock();
        report_icf(files, &folds, options.binding.lld, &mut stdout)
            .and_then(|()| stdout.flush())
            .context("cannot write --print-icf-sections report")?;
    }
    discard_folded(par, files, &folds, discarded, &dependents, arch);
    Ok(folds)
}

/// Discard the folded sections. SHF_LINK_ORDER and `.ARM.exidx` dependents
/// follow the representative of a folded section.
fn discard_folded(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    folds: &[SectionFold],
    discarded: &mut [Option<Vec<bool>>],
    dependents: &[Vec<bald_input_types::SectionId>],
    arch: bald_elf_types::Arch,
) {
    use rayon::prelude::*;
    if folds.is_empty() {
        return;
    }
    debug_assert_eq!(files.len(), dependents.len());
    // ICF emits folds in input order today. Keep report order intact if a
    // target-specific pass ever changes that order.
    let mut sorted;
    let folds = if folds.is_sorted_by_key(|fold| fold.removed()) {
        folds
    } else {
        sorted = folds.to_vec();
        par.sort_unstable_by_key(&mut sorted, |fold| fold.removed());
        &sorted
    };
    let mut by_file: Vec<&[SectionFold]> = vec![&[]; files.len()];
    for group in folds.chunk_by(|a, b| a.removed().file() == b.removed().file()) {
        by_file[group[0].removed().file().index()] = group;
    }
    (par.iter_mut(discarded).zip(files).zip(by_file).zip(dependents)).for_each(
        |(((gone, file), chunk), dependents)| {
            if chunk.is_empty() {
                return;
            }
            let gone = gone.get_or_insert_with(|| vec![false; file.sections.len()]);
            for fold in chunk {
                gone[fold.removed().section().index()] = true;
            }
            // Only newly folded sections pull their dependents with them. A
            // section already dead on entry may have died for another reason.
            for &section in dependents {
                let index = section.index();
                if gone[index] {
                    continue;
                }
                let shdr = &file.sections[index];
                if arch == bald_elf_types::Arch::Ppc64V1 && file.section_name(shdr).starts_with(b".opd") {
                    continue;
                }
                let link = shdr.sh_link;
                if chunk.binary_search_by_key(&link, |fold| fold.removed().section().get()).is_ok() {
                    gone[index] = true;
                }
            }
        },
    );
}

/// Known export sections: GC export roots for -shared/--export-dynamic, otherwise
/// --dynamic-list and DSO definitions/references, including definitions without relocations.
fn exported_sections(
    par: &bald_par::Par,
    options: IcfOptions<'_>,
    files: &[FileRef<'_>],
    resolution: &resolve::Resolution<'_>,
) -> Vec<InputSectionId> {
    if options.exports_all {
        return bald_gc_start_stop::exports::exported_section_roots(par, files, resolution, options.version_script);
    }
    let section_of = |id: bald_input_types::GlobalId| {
        let global = &resolution.globals[id.index()];
        if !matches!(global.visibility(), 0 | 3)
            || options
                .version_script
                .is_some_and(|script| script.classify_global::<false>(&resolution.globals, id.index()).is_none())
        {
            return None;
        }
        let resolve::Definition::Section(reference) = global.def else {
            return None;
        };
        let object = &files[reference.file.index()];
        let symbol = object.symbols.get(reference.sym.index())?;
        let section = object.sym_real_section(reference.sym.index())?;
        Some((InputSectionId::new(reference.file, section), symbol.sym_type()))
    };
    let mut exported: Vec<InputSectionId> = resolution
        .dso_name_globals
        .iter()
        .flatten()
        .filter_map(|id| section_of(*id))
        .map(|(section, _)| section)
        .collect();
    if let Some(list) = options.dynamic_list {
        exported.extend(resolution.globals.iter().enumerate().filter_map(|(id, global)| {
            let (section, sym_type) = section_of(bald_input_types::GlobalId::from_usize_unchecked(id))?;
            list.matches(global.name(), sym_type == bald_elf_types::STT_OBJECT).then_some(section)
        }));
    }
    exported
}

fn report_icf(
    files: &[FileRef<'_>],
    folds: &[SectionFold],
    lld: bool,
    writer: &mut dyn std::io::Write,
) -> std::io::Result<()> {
    let mut by_representative: rustc_hash::FxHashMap<InputSectionId, Vec<InputSectionId>> =
        rustc_hash::FxHashMap::default();
    for fold in folds {
        by_representative.entry(fold.representative()).or_default().push(fold.removed());
    }
    let describe = |section| section_label(files, section);
    let mut representatives = by_representative.into_iter().collect::<Vec<_>>();
    representatives.sort();
    for (representative, mut gone) in representatives {
        let prefix = if lld { "" } else { "bald: " };
        writeln!(writer, "{prefix}selected section {}", describe(representative))?;
        gone.sort();
        for section in gone {
            writeln!(writer, "{prefix}  removing identical section {}", describe(section))?;
        }
    }
    Ok(())
}

/// `file:(section)`, as ld names an input section.
fn section_label(files: &[FileRef<'_>], section: InputSectionId) -> String {
    let object = &files[section.file().index()];
    format!(
        "{}:({})",
        object.name,
        String::from_utf8_lossy(object.section_name(&object.sections[section.section().index()]))
    )
}

/// Most folded classes already share alignment and need no replacement headers.
pub fn icf_needs_alignment(files: &[FileRef<'_>], folds: &[SectionFold]) -> bool {
    folds.iter().any(|fold| {
        let a = fold.removed();
        let b = fold.representative();
        files[a.file().index()].sections[a.section().index()].sh_addralign
            > files[b.file().index()].sections[b.section().index()].sh_addralign
    })
}

/// Raise the retained first member's alignment without changing its identity.
/// Only files with a stricter folded member receive copied section headers.
/// Returns whether a merge section's alignment changed: only that can
/// stale the pre-layout's merge-string prescan, since classification reads
/// no alignment.
pub fn align_icf_members<'link>(
    par: &bald_par::Par,
    files: &mut [FileRef<'link>],
    folds: &[SectionFold],
    enabled: bool,
) -> bool {
    if !enabled {
        return false;
    }
    // Every fold reads two cold section headers, and few are stricter than
    // the member kept: find those in parallel.
    let stricter: Vec<_> = {
        use rayon::prelude::*;
        let files: &[FileRef<'link>] = files;
        par.iter(folds)
            .filter_map(|fold| {
                let (removed, kept) = (fold.removed(), fold.representative());
                let align = files[removed.file().index()].sections[removed.section().index()].sh_addralign;
                let section = &files[kept.file().index()].sections[kept.section().index()];
                (align > section.sh_addralign).then_some((kept, align))
            })
            .collect()
    };
    let merge = stricter.iter().any(|(kept, _)| {
        files[kept.file().index()].sections[kept.section().index()].sh_flags & bald_elf_types::SHF_MERGE != 0
    });
    let mut changes = rustc_hash::FxHashMap::default();
    for (kept, align) in stricter {
        let headers =
            changes.entry(kept.file().index()).or_insert_with(|| files[kept.file().index()].sections.to_vec());
        headers[kept.section().index()].sh_addralign = headers[kept.section().index()].sh_addralign.max(align);
    }
    for (index, headers) in changes {
        let file = files[index];
        let mut object = (*file).clone();
        object.sections = file.storage.retain(headers);
        files[index] = file.storage.retain_no_drop(object);
    }
    merge
}
