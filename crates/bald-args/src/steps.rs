//! What the steps after the last word need besides the parser's state.
use anyhow::{Error, Result, bail};
use bald_args_build_id::StyleError;
use bald_args_common::side_output::SideOutput;
use bald_args_common::{CommonArgs, EntryPoint, Input, NamedFilePosition};
use bald_args_diagnostics::Diagnostics;
use bald_args_elf::{ElfArgs, OrphanHandling, SectionOrder};
use bald_args_elf_formats::Memtag;
use bald_args_finish::{Derived, Outputs, Rest};
use bald_args_macho::MachoArgs;
use bald_args_native::rejected::{RejectedElfInputs, normalize_input_paths};
use bald_args_pe::PeArgs;
use bald_args_pe_gnu::ParserDriver;
use bald_args_state::{CommonState, ElfDynamicState, ElfLinkState, InputState, OptimizationState, ParseState};
use bald_error::implementation::anyhow_context as context_error_literal;
use bald_input_script::CliScriptOrder;
use bald_script_sections::Sections;
use bald_version_script::{CheckedText, VersionScript};
use std::path::{Path, PathBuf};

pub struct Steps<'link, 'arg> {
    pub diagnostics: &'link Diagnostics,
    pub driver: ParserDriver,
    pub incremental: bald_args_incremental::Hints,
    pub rejected: Option<&'link mut Option<RejectedElfInputs<'arg>>>,
}

impl<'arg> Rest<'arg> for Steps<'_, 'arg> {
    fn thumb(&mut self, common: &mut CommonArgs<'arg>) {
        let Some(symbol) = common.thumb_entry.as_deref() else { return };
        let entry = &mut common.entry;
        if entry.explicit() && entry.text() != symbol {
            self.diagnostics.warn(format_args!("'--thumb-entry {symbol}' is overriding '-e {}'", entry.text()));
        }
        entry.set_explicit(symbol);
    }

    fn formats(&mut self, state: &mut ParseState<'arg>) -> Result<()> {
        if state.macho.ld64_syntax && state.diagnostics.args.save_temps {
            bail!("option -save-temps is not supported by bald: Mach-O LTO keeps no intermediate files");
        }
        if state.macho.ld64_syntax
            && let Some(option) = state.macho.balanced_order.refused()
        {
            bail!("option {option} is not supported by bald: sections are not ordered by balanced partitioning");
        }
        if state.macho.ld64_syntax
            && let Some((option, why)) = state.macho.negatable_refusals.refused()
        {
            bail!("option {option} is not supported by bald: {why}");
        }
        bald_args_pe_compat::mingw_guard(&mut state.pe, |warning| {
            self.diagnostics.mingw_driver_warning(format_args!("{warning}"));
        });
        Ok(())
    }

    fn check(&mut self, state: &ParseState<'arg>) -> Result<()> {
        let bp = &state.optimization.args.balanced_order;
        if (bp.startup || bp.startup_compression) && bp.traces.is_none() {
            bail!("startup section ordering requires --irpgo-profile");
        }
        if bp.enabled() && !state.optimization.args.call_graph_order.is_empty() {
            bail!("balanced section ordering is incompatible with --call-graph-ordering-file");
        }
        // GNU ld's lexsup.c refuses the pair too.
        if state.elf_link.z.no_section_headers && state.common.mode.relocatable() {
            bail!("-r and -z nosectionheader may not be used together");
        }
        if self.driver.is_pe() && !state.common.mode.lld() && !state.pe.lld_link {
            bald_args_native::elf_output::check_gnu_filtees(state).map_err(bald_error::invalid_invocation)?;
            if state.optimization.args.big_endian == Some(true) {
                self.diagnostics.warn(format_args!("could not find any targets that match endianness requirement"));
            }
        }
        Ok(())
    }

    fn lld(&mut self, state: &mut ParseState<'arg>) -> Result<()> {
        if state.elf_link.z.no_section_headers {
            state.common.args.strip_all = true;
            state.diagnostics.args.gdb_index = false;
        }
        // The kept records would name symbols the stripped table no longer has.
        if state.optimization.args.emit_relocs && state.common.args.strip_all && !state.common.mode.relocatable() {
            bail!("--strip-all and --emit-relocs may not be used together");
        }
        let pe = self.driver.is_pe();
        if state.common.mode.relocatable()
            && (state.common.mode.pie() || state.common.mode.shared())
            && bald_args_native::is_elf_lld(state, pe)
            && bald_args_native::has_link_inputs(state)
            && let Err(error) = bald_args_native::elf_output::resolve(state, pe)
        {
            RejectedElfInputs::mode_error(self.rejected.take(), std::mem::take(state), pe);
            return Err(error);
        }
        Ok(())
    }

    fn incremental(&mut self, state: &ParseState<'arg>) -> Option<bool> {
        let pe_gnu = self.driver.is_pe();
        let plain_first = if pe_gnu || state.pe.lld_link {
            let stripped = state.common.args.strip_debug || state.common.args.strip_all;
            !state.pe.lld_link && state.pe.pdb.is_none() && !stripped
        } else {
            cfg!(unix) && !state.macho.ld64_syntax
        };
        let patchable = self.incremental.patchable.filter(|_| !pe_gnu);
        let hints = bald_args_incremental::Hints { plain_first, patchable, ..self.incremental };
        bald_args_incremental::decide(state, hints)
    }

    fn check_words(&mut self, state: &ParseState<'arg>) -> Result<()> {
        bald_args_lto::validate_elf(state)?;
        if state.common.mode.lld() || state.pe.lld_link {
            super::check_lld_globs(self.diagnostics, state)?;
        }
        let z = &state.elf_link.z;
        let cet = &z.flags.cet;
        if cet.retpoline_plt {
            // lld refuses a forced IBT mark over a PLT without landing pads.
            if cet.ibt {
                let ibt = if cet.force_ibt { "force-ibt" } else { "ibt" };
                bail!("-z {ibt} may not be used with -z retpolineplt");
            }
            // glibc would rewrite the marked entries into indirect branches.
            if z.mark_plt {
                bail!("-z mark-plt may not be used with -z retpolineplt");
            }
        }
        Ok(())
    }

    fn style_error(&mut self, error: StyleError) -> Error {
        error.into()
    }

    fn startup(&mut self, state: &mut ParseState<'arg>) {
        bald_args_startup::prepend(state);
    }

    fn bare_metal(&mut self, state: &mut ParseState<'arg>) {
        state.elf_link.z.relro = false;
        if !state.elf_layout.args.section_start.iter().any(|(name, _)| name == ".stack") {
            state.elf_layout.args.section_start.push((".stack".into(), 0x80000));
        }
        state.elf_dynamic.args.defsyms.push(("_stack".into(), 0x80000));
    }

    fn definitions(&mut self, order: &mut Option<Box<CliScriptOrder>>, values: &[(String, u64)]) {
        bald_args_defsym_order::implicit::snapshot(&mut None, order, (values, false));
    }

    fn scripts(&mut self, state: &mut ParseState<'arg>) -> Result<()> {
        // Event endpoints still name the source command program. INSERT can prune
        // duplicate PROVIDEs, so preserve that program before applying its ranges.
        let dynamic = &mut state.elf_dynamic;
        bald_args_defsym_order::implicit::snapshot(
            &mut state.script.script_sections,
            &mut dynamic.cli_script_order,
            (&dynamic.args.defsyms, !dynamic.defsym_order.is_empty()),
        );
        if let Some(sections) = state.script.script_sections.as_mut()
            && sections.pending_inserts
        {
            bald_script_inserts::apply(sections)?;
            sections.pending_inserts = false;
        }
        let ordered_defsyms_only = bald_args_script::ordered_defsym_assignments(
            &mut state.script.script_sections,
            dynamic,
            state.common.mode.relocatable(),
            state.common.mode.lld(),
        )?;
        state.script.defsyms_only = bald_args_script::add_defsym_assignments(
            &mut state.script.script_sections,
            &dynamic.defsym_exprs,
            &mut dynamic.args.defsyms,
            &mut dynamic.args.defsym_aliases,
            state.common.mode.relocatable(),
            state.common.mode.lld(),
        )? || ordered_defsyms_only;
        if state.common.mode.lld() {
            state.script.defsyms_only |= super::promote_wrapped_definitions(
                &mut state.script.script_sections,
                &mut dynamic.args.defsyms,
                &mut dynamic.args.defsym_aliases,
                &dynamic.args.wrap,
            );
        }
        let mut sections = state.script.script_sections.as_mut();
        if let Some(script) = sections.as_deref_mut() {
            script.lld = state.common.mode.lld();
        }
        if state.common.mode.lld() {
            bald_script_wrap::roots::original_reads(
                sections.as_deref(),
                &dynamic.args.defsym_aliases,
                &dynamic.args.wrap,
                &mut dynamic.args.wrap_script_reads,
            );
            bald_script_wrap::rename_value_names(&mut dynamic.args.defsyms, &dynamic.args.wrap);
            bald_script_wrap::rename_assignments(
                sections.as_deref_mut(),
                &mut dynamic.args.defsym_aliases,
                &dynamic.args.wrap,
            );
        }
        bald_script_wrap::rename_references(sections, &mut dynamic.args.defsym_aliases, &dynamic.args.wrap);
        bald_args_script::apply_address_overrides(state);
        Ok(())
    }

    fn warnings(
        &mut self,
        ignored_style: bool,
        common: &CommonState<'arg>,
        ignored_z: &mut Vec<String>,
        script: &mut Vec<String>,
        memtag: &mut Memtag,
    ) -> Result<()> {
        let diagnostics = self.diagnostics;
        if ignored_style {
            diagnostics.warn(format_args!("unrecognized --build-id style ignored"));
        }
        // GNU ld checks only the final map destination, after -w and --fatal-warnings.
        if common.empty_map_file && !common.print_map && !common.mode.lld() && !common.llvm_grammar {
            diagnostics.warn(format_args!("no file/directory name provided for map output; ignored"));
        }
        for value in ignored_z.drain(..) {
            if common.args.fatal_warnings && !diagnostics.silenced() {
                return Err(bald_error::invalid_invocation(format!("unsupported option: -z {value}")));
            }
            diagnostics.warn(format_args!("-z {value} ignored"));
        }
        script.drain(..).for_each(|w| diagnostics.warn(format_args!("{w}")));
        memtag.settle(|w| diagnostics.warn(format_args!("{w}")));
        Ok(())
    }

    fn arrange(&mut self, state: &mut ParseState<'arg>) -> Result<()> {
        if state.elf_link.args.orphan_handling == OrphanHandling::Discard
            && let Some(sections) = state.script.script_sections.as_mut()
            && sections.insert().is_none()
        {
            sections.set_discard_orphans();
        }
        bald_args_script::load_script_named_files(state)?;
        if let (order @ (SectionOrder::SortByName | SectionOrder::SortByAlignment), Some(sections)) =
            (&state.elf_layout.args.section_order, state.script.script_sections.as_mut())
        {
            bald_script_sort_section::apply(sections, *order == SectionOrder::SortByAlignment);
        }
        Ok(())
    }

    fn position(&mut self, input: &InputState<'arg>) -> NamedFilePosition {
        input.named_file_position(0)
    }

    fn check_pages(&mut self, state: &ParseState<'arg>) -> Result<()> {
        if !state.common.mode.lld()
            && let (Some(common), Some(maximum)) =
                (state.elf_link.z.flags.common_page_size, state.elf_link.z.max_page_size)
            && common > maximum
        {
            bail!("common page size ({common:#x}) > maximum page size ({maximum:#x})");
        }
        if state.common.mode.lld() && state.elf_link.args.orphan_handling == OrphanHandling::Discard {
            bail!("unknown --orphan-handling mode: discard");
        }
        Ok(())
    }

    fn output_format(&mut self, state: &mut ParseState<'arg>) -> Result<()> {
        state.finish_output_format()
    }

    fn static_inputs(&mut self, inputs: &mut Vec<Input<'arg>>) {
        bald_args_common::finish_library_search(inputs, true);
    }

    fn replaces(&mut self, sections: &Sections) -> bool {
        sections.insert().is_none()
    }

    fn safe_thunks(&mut self, macho: &mut MachoArgs) -> Result<()> {
        if macho.arch.is_some_and(|arch| !arch.is_arm64()) {
            bail!("--icf=safe_thunks is only supported on arm64 targets");
        }
        macho.warnings.push("--icf=safe_thunks uses safe ICF without address-taken thunks".into());
        Ok(())
    }

    fn check_bundle(&mut self, state: &ParseState<'arg>) -> Result<()> {
        if state.macho.platform.variant.is_some() && !state.common.mode.shared() && !state.macho.bundle {
            bail!("zippered output requires -dylib or -bundle");
        }
        if state.macho.bundle_loader.is_some() && !state.macho.bundle {
            bail!("-bundle_loader can only be used with MachO bundle output");
        }
        Ok(())
    }

    fn script_entry(&mut self, state: &mut ParseState<'arg>) {
        state.take_script_entry();
    }

    fn version_script(&mut self, texts: Vec<CheckedText>, lld: bool) -> Result<VersionScript> {
        bald_args_implicit_directives::version_files(texts, lld).map_err(|e| context_error_literal(e, "version script"))
    }

    fn default_version(
        &mut self,
        script: Option<VersionScript>,
        common: &CommonArgs<'arg>,
        lld: bool,
    ) -> VersionScript {
        let output = &common.output;
        let name = common.soname.clone().unwrap_or_else(|| {
            let base = output.file_name().unwrap_or(output.as_os_str());
            base.to_string_lossy().into_owned()
        });
        script.unwrap_or_else(|| VersionScript::empty(lld)).with_default_version(&name)
    }

    fn check_inputs(&mut self, state: &ParseState<'arg>) -> Result<()> {
        if !bald_args_native::has_link_inputs(state) {
            bail!("no input files");
        }
        if state.elf_link.args.no_define_common && !state.common.mode.shared() {
            bail!("--no-define-common may not be used without -shared");
        }
        Ok(())
    }

    fn input_paths(&mut self, input: &mut InputState<'arg>, link: &ElfLinkState, macho: &MachoArgs, lld: bool) {
        normalize_input_paths(input, link, macho, lld);
    }

    fn outputs(
        &mut self,
        mut outputs: Outputs,
        root: Option<PathBuf>,
        repro: bool,
        time_trace: SideOutput,
        debug_file: SideOutput,
    ) -> (Outputs, Derived) {
        let root = root.as_deref();
        // Resolve the logical trace name first so explicit and derived names
        // pass through the same output-path rebase exactly once.
        let mut time_trace = time_trace.into_trace(&outputs.image);
        bald_chroot::rebase(root, &mut outputs.image);
        if let bald_args_common::GcReport::File(path) = &mut outputs.gc_report {
            bald_chroot::rebase(root, path);
        }
        for path in [&mut outputs.map, &mut outputs.dependencies, &mut time_trace].into_iter().flatten() {
            bald_chroot::rebase(root, path);
        }
        if repro && outputs.reproduce.is_none() {
            outputs.reproduce = Some(bald_args_common::side_output::beside(&outputs.image, ".repro.tar"));
        }
        let debug_file = debug_file.into_debug(&outputs.image, |path| bald_chroot::rebase(root, path));
        (outputs, Derived { time_trace, debug_file })
    }

    fn map_file(&mut self, map: PathBuf, image: &Path) -> PathBuf {
        bald_args_gnu_defaults::map_file(&map, image)
    }

    fn address(&mut self, entry: &EntryPoint) -> bool {
        bald_args_elf_formats::gnu_entry_address(entry.text()).is_some()
    }

    fn mode_error(&mut self, state: &ParseState<'arg>, why: &'static str) -> Error {
        bald_args_native::elf_output::error(state, self.driver.is_pe(), false, why)
    }

    fn pe(
        &mut self,
        pe: &mut PeArgs,
        common: &CommonState<'arg>,
        link: &ElfLinkState,
        dynamic: &ElfDynamicState,
        optimization: &OptimizationState,
    ) -> Result<()> {
        // LLD's MinGW driver passes it on as -force:multiple, which warns.
        pe.force_multiple |= link.z.multiple_definitions.allowed() && matches!(self.driver, ParserDriver::Mingw);
        let warn = |warning: &str| self.diagnostics.warn(format_args!("{warning}"));
        let (plugins, llvm_options) =
            ((link.args.plugin.as_deref(), &link.args.plugins[..]), &common.args.llvm_options);
        bald_args_pe_compat::mingw_lto(plugins, self.driver.is_pe(), &link.args.plugin_opts, llvm_options, (pe, warn))?;
        pe.excluded_libraries = dynamic.args.exclude_libs.clone();
        pe.no_call_graph_profile_sort = !optimization.args.call_graph_profile_sort.enabled();
        pe.call_graph_order = optimization.args.call_graph_order.clone();
        pe.call_graph_order_file = optimization.args.call_graph_order_file;
        Ok(())
    }

    fn fragment(&mut self, elf: &mut ElfArgs) -> Result<()> {
        bald_args_ordering_fragment::apply(elf)
    }

    fn check_link(&mut self, elf: &ElfArgs) -> Result<()> {
        if elf.linking.in_implib.is_some() && !elf.linking.cmse_implib {
            bail!("--in-implib may not be used without --cmse-implib");
        }
        Ok(())
    }

    fn out_implib(&mut self, pe: &PeArgs) -> Option<PathBuf> {
        pe.out_implib.clone()
    }
}
