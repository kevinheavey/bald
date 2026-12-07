//! Which ELF links make names private (`bald_resolve_private`), stage 1:
//! behind `BALD_INTERNAL_PRIVATE_DEFS=1`, x86-64 static executables under
//! `--gc-sections` with nothing that looks names up after resolution or
//! reads a global per input row in ways not yet taught about private rows.
use bald_args_elf::LinkArgs;
use bald_input_types::FileRef;
use bald_resolve_private::Policy;

/// Facts about the link beyond its arguments.
#[derive(Clone, Copy)]
pub struct Shape {
    pub has_dsos: bool,
    pub has_lto: bool,
}

/// The private-definition policy for this link, or `None` to resolve every
/// name to a global as before. `roots` are the names forced undefined
/// (`-u`, `--require-defined`, script and LTO roots), which stay global.
pub fn policy<'a>(
    args: &LinkArgs<'_, '_>,
    files: &[FileRef<'_>],
    shape: Shape,
    roots: impl IntoIterator<Item = &'a [u8]>,
) -> Option<Policy> {
    if !bald_env::private_defs() || !supported(args, files, shape) {
        return None;
    }
    let (common, elf) = (args.common, args.elf);
    let hooks = [common.init.as_deref().unwrap_or("_init"), elf.linking.fini.as_deref().unwrap_or("_fini")];
    let named = (elf.dynamic.undefined.iter().map(|name| name.as_bytes()))
        .chain(elf.dynamic.require_defined.iter().map(String::as_bytes))
        .chain(hooks.iter().map(|name| name.as_bytes()))
        .chain([common.entry_name()]);
    let mut names: Vec<&[u8]> = named.collect();
    for name in roots {
        names.push(name);
    }
    Some(Policy::new(names))
}

fn supported(args: &LinkArgs<'_, '_>, files: &[FileRef<'_>], shape: Shape) -> bool {
    let (common, elf) = (args.common, args.elf);
    let (layout, linking, dynamic, diagnostics) = (&elf.layout, &elf.linking, &elf.dynamic, &elf.diagnostics);
    // PIE included: a private row's absolute references become relative
    // relocations, as a local's do.
    let executable = !elf.output_kind.is_shared() && !elf.output_kind.is_relocatable();
    // Versioned names (`foo@V`) fold into their base names by lookup.
    let x86_64 = !files.is_empty()
        && files
            .iter()
            .all(|file| file.e_machine == bald_elf_types::EM_X86_64 && !file.elf32 && !file.versioned_globals);
    let names_by_lookup = !dynamic.undefined_glob.is_empty()
        || !dynamic.wrap.is_empty()
        || !dynamic.defsyms.is_empty()
        || !dynamic.defsym_aliases.is_empty()
        || !dynamic.extraction_definitions.is_empty()
        || !dynamic.exclude_libs.is_empty()
        || dynamic.version_script.is_some()
        || dynamic.dynamic_list.is_some()
        || linking.export_dynamic
        || !linking.just_symbols.is_empty()
        || linking.retain_symbols.is_some()
        || !linking.no_cross_refs.is_empty()
        || !linking.plugins.is_empty()
        || linking.plugin.is_some()
        || elf.script.script_sections.is_some()
        || !layout.content.discard_sections.is_empty()
        || !layout.symbol_order.is_empty()
        || !layout.keep_unique.is_empty()
        || layout.control.order_symbols().next().is_some()
        || !elf.optimization.call_graph_order.is_empty();
    let reports = !diagnostics.trace_symbols.is_empty()
        || diagnostics.cref
        || diagnostics.print_map
        || common.map_file.is_some()
        || !diagnostics.why_live.is_empty()
        || diagnostics.why_extract.is_some()
        || diagnostics.print_symbol_counts.is_some()
        || diagnostics.print_symbol_order.is_some()
        || diagnostics.print_dependencies;
    executable
        && x86_64
        && !shape.has_lto
        && !linking.incremental
        && common.icf == bald_args_common::IcfArg::None
        && !elf.optimization.emit_relocs
        && !names_by_lookup
        && !reports
}
