//! The rest of a relocatable (`-r`) ELF link once symbols are resolved:
//! bin the kept sections, lay them out without addresses, and write the
//! object, its map and its split debug information.

use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_args_elf::LinkArgs;
use bald_elf_diagnostics::{ScriptWarningFlush, partial_warnings};
use bald_elf_post::post_process_debug;
use bald_elf_types::Arch;
use bald_input_types::{FileRef, SectionFold};
use bald_layout_orphan_diagnostics::{StackNote, report_relocatable as report_orphans};

/// What the relocatable link's finish reads.
pub struct RelocatableLink<'a, 'link> {
    pub input_context: &'a bald_input_load::InputContext<'link>,
    pub diagnostics: &'a Diagnostics,
    pub output_transaction: &'a bald_output_io::OutputTransaction,
    pub args: &'a LinkArgs<'a, 'a>,
    pub files: &'a [FileRef<'link>],
    pub dsos: &'a [bald_dynamic::SharedObject<'link>],
    pub opts: &'a bald_layout_options::Options<'a>,
    pub discarded: &'a [Option<Vec<bool>>],
    pub icf_folds: &'a [SectionFold],
    pub arch: Arch,
    pub e_flags: u32,
    pub early_defined: Option<&'a bald_script_early::SortedFacts>,
    pub cross_ref_from: Option<(usize, &'a [usize])>,
    pub script_warnings: &'a ScriptWarningFlush<'a>,
    pub archive_members: Option<&'a Vec<u8>>,
    /// The native objects of inputs that also carry IR nothing claimed.
    pub object_only_native: Option<Vec<FileRef<'link>>>,
}

/// Finish a relocatable link; `write_native` links the native-only objects
/// GNU ld appends.
pub fn finish<'link>(
    par: &bald_par::Par,
    link: RelocatableLink<'_, 'link>,
    resolution: &mut bald_resolve_types::Resolution<'link>,
    timer: &mut bald_timing::Timer,
    lto: &mut Option<bald_link_lto_plugin::Plugins<'link>>,
    write_native: impl FnOnce(&LinkArgs<'_, '_>, Vec<FileRef<'link>>) -> Result<Vec<u8>>,
) -> Result<()> {
    let RelocatableLink {
        input_context,
        diagnostics,
        output_transaction,
        args,
        files,
        dsos,
        opts,
        discarded,
        icf_folds,
        arch,
        e_flags,
        early_defined,
        cross_ref_from,
        script_warnings,
        archive_members,
        object_only_native,
    } = link;
    let storage = input_context.storage();
    if !dsos.is_empty()
        && (dsos.iter().any(|dso| dso.archive_mode.is_none()) || {
            bald_elf_common_policy::gc_exports::has_needed_libraries(par, opts, files, dsos, &*resolution)
        }?)
    {
        return Err(bald_error::invalid_invocation("shared libraries cannot appear in a relocatable (-r) link"));
    }
    let mut deletions = if args.elf.layout.gc_sections || !args.elf.linking.ld_lld {
        bald_output_rel_metadata::unwind::deletions(par, files, &*resolution, discarded)?
    } else {
        Default::default()
    };
    if !args.elf.linking.ld_lld {
        let ordered = (args.elf.script.script_sections.is_none() || args.elf.script.defsyms_only)
            && args.elf.layout.section_order == bald_args_elf::SectionOrder::Input
            && args.elf.layout.section_ordering.is_empty()
            && args.elf.layout.section_ordering_script.is_none();
        bald_eh_frame_policy::partial_deletions(par, files, discarded, ordered, &mut deletions)?;
    }
    let mut bin = bald_layout_bin::bin_sections(
        par,
        bald_layout_bin::BinInputs {
            storage,
            output_transaction,
            diagnostics,
            cache: input_context.cache_recorder(),
            objects: (files, dsos),
            resolution: &*resolution,
            core_options: bald_layout_build_options::bin_options(opts),
            finish_options: bald_layout_build_options::bin_finish_options(opts),
            folds: icf_folds,
            deletions: &deletions,
        },
        discarded,
    )?;
    let alignment_padding = bald_elf_partial_align::prepare(files, &mut bin, arch)?;
    let script = args.elf.script.script_sections.as_deref();
    // LLD always makes a stack note for a partial link, GNU when an input or
    // `-z [no]execstack` asks for one; a script pattern can take it.
    let lld = args.elf.linking.ld_lld;
    let stack_note = (lld || opts.image.gnu_stack.is_some()).then(|| {
        script.map_or(StackNote::Own, |sc| {
            bald_layout_orphan_diagnostics::stack_note(sc, files.first().filter(|_| !lld).map(|file| file.name))
        })
    });
    let policy = (arch, lld, args.elf.linking.orphan_handling, stack_note == Some(StackNote::Orphan));
    script.map(|sc| report_orphans(diagnostics, sc, &bin.outsecs.secs, &bin.placements, policy)).transpose()?;
    let script_symbols = match script {
        Some(sc) => {
            Some(bald_layout_script_relocatable::assign(sc, &mut bin, &*resolution, files, arch, early_defined)?)
        }
        None => {
            if !lld {
                bald_layout_script_relocatable::group_by_kind(&mut bin);
            }
            None
        }
    };
    bald_elf_partial_align::unwind_tails(par, files, &mut bin, &deletions)?;
    bald_elf_partial_align::addresses(&mut bin, &args.elf.layout.section_start, args.elf.linking.ld_lld);
    let report = opts.image.cet.execute_only_report;
    if report != bald_args_elf::CetReport::None {
        let all: Vec<_> =
            (0..bin.outsecs.secs.len()).map(bald_layout_merge_types::OutputSectionId::from_usize_unchecked).collect();
        let order = if bin.script_aux.order().is_empty() { &all } else { bin.script_aux.order() };
        let inputs = (files, bin.placements.as_slice(), icf_folds);
        bald_arm_purecode::report(diagnostics, inputs, (&bin.outsecs.secs, order), report, arch)?;
    }
    if let Some(symbols) = &script_symbols {
        symbols.apply_types(script, files, resolution);
        for message in &symbols.warnings {
            diagnostics.warn(format_args!("{message}"));
        }
    }
    bald_elf_cross_refs::partial(
        par,
        files,
        resolution,
        &bin,
        script_symbols.as_ref().map(bald_layout_script_relocatable::Symbols::view),
        bald_elf_cross_refs::PartialPolicy {
            script,
            lld: args.elf.linking.ld_lld,
            page: opts.target.page_size,
            groups: &args.elf.linking.no_cross_refs,
            from: cross_ref_from,
        },
    )?;
    timer.phase("layout");
    bald_memory_advice::metadata_pages(false);
    bald_elf_gc_report::merge_sections(args, files, discarded, &bin.merge)?;
    let scheme = bald_elf_partial_policy::compression(args.elf.layout.compress_debug, &args.elf.layout.compress_rules);
    let compress = args.elf.layout.compress_debug != bald_args_elf::DebugCompress::None
        || !args.elf.layout.compress_rules.is_empty();
    let mut script_data = if let Some(sc) = script.filter(|_| !bin.script_data.is_empty()) {
        let mut objects = bald_script_object_values::object_symbols(
            Some(sc),
            &*resolution,
            files,
            &bin.placements,
            &bin.merge,
            &bin.script_merge,
        );
        bald_script_object_values::add_common_symbols(
            Some(sc),
            &*resolution,
            bin.common_sec,
            &bin.common_offsets,
            &mut objects,
        );
        bald_layout_script_output::relocatable_data_writes(
            sc,
            &bin.outsecs.secs,
            (script_symbols.as_ref().map(bald_layout_script_relocatable::Symbols::view), &objects),
            &bin.script_data,
            (arch.default_max_page_size(), script_symbols.as_ref().map_or(0, |symbols| symbols.memory_cursor)),
        )?
    } else {
        Vec::new()
    };
    script_warnings.flush();
    let stack = (opts.image.execstack, opts.image.missing_stack_note);
    bald_elf_diagnostics::check_partial_stack(par, args, files, stack, diagnostics)?;
    partial_warnings(par, args, files, &bin.link_warnings, &*resolution, diagnostics)?;
    if let Some(native) = object_only_native {
        bald_elf_partial_policy::object_only::append(args, native, files, &mut bin, &mut script_data, write_native)?;
    }
    args.common.map_file.as_deref().map(|path| output_transaction.check_artifact(par, path)).transpose()?;
    bald_output_rel::write(
        par,
        storage,
        bald_output_rel::RelocatableOutput {
            alignment_padding: &alignment_padding,
            entry: (args.common.entry.requested())
                .then_some((args.common.entry.as_bytes(), args.common.thumb_entry.is_some())),
            diagnostics,
            script_data: &script_data,
            output_machine: opts.target.output_machine,
            osabi: opts.target.osabi,
            abi_version: opts.target.abi_version,
            cache: input_context.cache_recorder(),
            stats: args.common.stats,
            compression_reuse: args.elf.linking.incremental,
            path: &args.common.output,
            compress: compress.then_some(&scheme as &bald_output_rel_compress::Scheme<'_>),
            transaction: output_transaction,
            stack_note: stack_note.is_some_and(|note| note != StackNote::Taken),
            deletions: &deletions,
            symbols: bald_elf_partial_policy::symbols(args, arch.is_32bit()),
            script_symbols: script_symbols.as_ref().map(bald_layout_script_relocatable::Symbols::view),
            note_offsets: script_symbols.as_ref().map_or(&[][..], |symbols| symbols.note_offsets.as_slice()),
        },
        files,
        &*resolution,
        &bin,
        arch,
        e_flags,
    )?;
    bald_elf_diagnostics::MapOptions {
        path: args.common.map_file.as_deref(),
        print: args.elf.diagnostics.print_map,
        lld: args.elf.linking.ld_lld,
        archive_members: archive_members.map_or(&[], Vec::as_slice),
    }
    .write_parts(par, output_transaction, &[], |lld, archive| {
        let order: Vec<_> =
            (0..bin.outsecs.secs.len()).map(bald_layout_merge_types::OutputSectionId::from_usize_unchecked).collect();
        bald_elf_map::render_map_parts(
            par,
            archive,
            files,
            &*resolution,
            bald_elf_map::MapLayout {
                full: None,
                order: &order,
                outsecs: &bin.outsecs.secs,
                placements: &bin.placements,
                deletions: None,
                regions: &[],
                script: args.elf.script.script_sections.as_deref(),
            },
            (lld, diagnostics.demangles()),
        )
    })?;
    timer.phase("write");
    if bald_elf_post::requested(args.elf) {
        post_process_debug(
            par,
            diagnostics,
            &args.common.output,
            args.elf,
            output_transaction,
            None,
            None,
            (input_context.cache_read(), args.common.stats, storage),
        )?;
        timer.phase("debug-split");
    }
    if let Some(plugin) = lto {
        if !args.elf.diagnostics.save_temps {
            plugin.cleanup()?;
        }
        timer.phase("lto-cleanup");
    }
    Ok(())
}
