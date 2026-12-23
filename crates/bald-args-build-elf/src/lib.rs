use bald_args_elf::{
    Bsymbolic, DiagnosticsArgs, ElfArgs, LayoutArgs, LinkingArgs, Magic, OptimizationArgs, OutputKind, ScriptArgs,
};
use bald_args_state::{
    DiagnosticsState, ElfDynamicState, ElfLayoutState, ElfLinkState, OptimizationState, ScriptState,
};
use bald_args_unresolved::Preference;
use std::path::PathBuf;
pub struct ElfBuildStates {
    pub build_id: Option<bald_args_elf::BuildId>,
    pub lld: bool,
    pub elf_layout: ElfLayoutState,
    pub elf_link: ElfLinkState,
    pub elf_dynamic: ElfDynamicState,
    pub diagnostics: DiagnosticsState,
    pub script: ScriptState,
    pub optimization: OptimizationState,
}

#[inline(always)]
pub fn build_elf_args(
    states: ElfBuildStates,
    (output_kind, left_shared_mode): (OutputKind, bool),
    separate_debug_file: Option<PathBuf>,
    aux_hash: u64,
    library_dirs: (bool, bool),
    late_static: bool,
    late_as_needed: bool,
) -> anyhow::Result<ElfArgs> {
    let ElfBuildStates { lld, build_id, elf_layout, elf_link, elf_dynamic, diagnostics, script, optimization } = states;
    let ElfLayoutState { args: mut layout, static_mode, eh_frame_hdr_explicit, .. } = elf_layout;
    let ElfLinkState { args: linking, z, unresolved_diagnostics, .. } = elf_link;
    let ElfDynamicState { args: mut dynamic, dynamic_list_explicit, cli_script_order, .. } = elf_dynamic;
    let OptimizationState { args: optimization, branch_to_branch, opt_level, .. } = optimization;
    let (search_dirs, replaces_default_script) = script.search_dirs;
    let policy = z.unresolved.resolve(left_shared_mode);
    let control = &mut layout.control;
    control.keep_text_section_prefix = z.keep_text_section_prefix;
    control.separate_code = z.separate_code;
    control.max_page_size = z.max_page_size;
    control.linker_version = script.linker_version && !script.explicit_script;
    control.nmagic_relro = z.relro && layout.magic == Magic::NMagic;
    // --section-order and -N/-n lack a safe page boundary for RELRO.
    let relro = z.relro && (control.section_order.is_empty() || z.relro_explicit) && layout.magic == Magic::Normal;
    if let Some(list) = &mut dynamic.dynamic_list {
        list.set_explicit_input(dynamic_list_explicit);
    }
    dynamic.dynamic_data |=
        matches!(dynamic.bsymbolic, Bsymbolic::Functions | Bsymbolic::NonWeakFunctions) && !dynamic_list_explicit;
    dynamic.aux_hash = aux_hash;
    let packing = z
        .packing_format
        .resolve(z.pack_relative_relocs)
        .map_err(|mode| anyhow::anyhow!("unknown --pack-dyn-relocs format: {mode}"))?;
    let optimize = opt_level.is_some_and(|level| level >= 2);
    Ok(ElfArgs {
        output_kind,
        layout: LayoutArgs {
            execstack: if z.flags.execstack_if_needed && z.execstack != Some(true) { None } else { z.execstack },
            no_section_headers: z.no_section_headers,
            build_id,
            relro,
            // A patch finds the unwind records of the code it adds a place
            // only through the search table: an incremental link makes one
            // unless told not to, as a static link's driver does not ask.
            // GNU ld and LLD would not check the unwind records for one.
            eh_frame_hdr_implied: !layout.eh_frame_hdr,
            eh_frame_hdr: layout.eh_frame_hdr
                || linking.incremental && !eh_frame_hdr_explicit && !output_kind.is_relocatable(),
            now: z.now,
            pack_relative_relocs: packing.relr(),
            pack_relative_relocs_glibc: packing.glibc(),
            android_packed_relocs: packing.android(),
            mark_plt: z.mark_plt,
            max_page_size: z.max_page_size,
            ..layout
        },
        linking: LinkingArgs {
            standard_library_dirs: library_dirs.0 && !replaces_default_script,
            no_standard_libraries: library_dirs.1,
            static_mode,
            late_static,
            late_as_needed,
            undef_action: unresolved_diagnostics.action(lld),
            noinhibit_exec: unresolved_diagnostics.retains_output(),
            z_flags: z.flags,
            allow_shlib_undefined: policy.libraries() == Preference::Ignore,
            report_shlib_undefined: policy.libraries() == Preference::Report,
            no_undefined: policy.no_undefined(),
            unresolved: policy.mode(),
            ..linking
        },
        dynamic,
        diagnostics: DiagnosticsArgs { separate_debug_file, ..diagnostics.args },
        script: ScriptArgs {
            script_position: script.script_position,
            script_group: script.script_group,
            startup_declared: script.startup_file.is_some(),
            cli_script_order,
            script_sections: script.script_sections.map(std::sync::Arc::new),
            script_targets: script.script_targets,
            format_events: script.format_events,
            input_format_events: script.input_format_events,
            script_output_arch: script.script_output_arch,
            force_group_allocation: script.force_group_allocation,
            literal_input_mode: script.literal_input_mode,
            defsyms_only: script.defsyms_only,
            search_dirs,
            replaces_default_script,
        },
        optimization: OptimizationArgs {
            branch_to_branch: branch_to_branch.unwrap_or(optimize),
            tail_merge_strings: optimize,
            ..optimization
        },
    })
}
