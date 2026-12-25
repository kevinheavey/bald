use anyhow::Result;
use bald_args_elf::{LinkArgs, UndefAction};
use bald_layout::{LayoutInputs, compute as compute_layout};
use bald_layout_control::Incremental;
use bald_layout_options::Options;
use bald_layout_types::Layout;
use bald_resolve_types::{Definition, Resolution};
const NAME: &[u8] = b"__ehdr_start";

#[inline]
pub fn compute<'link>(
    par: &bald_par::Par,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    cache: bald_input_cache_state::CacheRecorder<'link>,
    inputs: LayoutInputs<'_, '_, 'link>,
    resolution: &mut Resolution<'link>,
    pre: Option<bald_layout_bin_types::PreLayout<'link>>,
    args: &LinkArgs<'_, '_>,
) -> Result<Layout<'link>> {
    let layout = compute_any(par, diagnostics, cache, inputs, resolution, pre, args)?;
    if let Some(path) = bald_env::layout_dump() {
        bald_layout_dump::write(par, &path, (inputs.files, inputs.dsos), resolution, &layout)?;
    }
    Ok(layout)
}

#[inline]
fn compute_any<'link>(
    par: &bald_par::Par,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    cache: bald_input_cache_state::CacheRecorder<'link>,
    inputs: LayoutInputs<'_, '_, 'link>,
    resolution: &mut Resolution<'link>,
    pre: Option<bald_layout_bin_types::PreLayout<'link>>,
    args: &LinkArgs<'_, '_>,
) -> Result<Layout<'link>> {
    if args.elf.linking.ld_lld
        || (!inputs.options.image.headerless
            && inputs.options.script.sections.is_none()
            && inputs.options.image.magic == bald_args_elf::Magic::Normal)
    {
        return compute_layout(par, diagnostics, cache, inputs, resolution, pre)
            .map_err(bald_error_core::Error::into_anyhow);
    }
    compute_optional(par, diagnostics, cache, inputs, resolution, pre, args)
}
#[cold]
fn compute_optional<'link>(
    par: &bald_par::Par,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    cache: bald_input_cache_state::CacheRecorder<'link>,
    inputs: LayoutInputs<'_, '_, 'link>,
    resolution: &mut Resolution<'link>,
    pre: Option<bald_layout_bin_types::PreLayout<'link>>,
    args: &LinkArgs<'_, '_>,
) -> Result<Layout<'link>> {
    let candidate = (!args.elf.linking.ld_lld
        && (inputs.options.image.headerless
            || inputs.options.script.sections.is_some()
            || inputs.options.image.magic != bald_args_elf::Magic::Normal))
        .then(|| resolution.lookup_idx(NAME))
        .flatten()
        .filter(|id| matches!(resolution.globals[id.index()].def, Definition::LinkerDefined))
        .filter(|_| !bald_dso_selection_policy::required::explicit_header(args.elf));
    let layout = compute_layout(par, diagnostics, cache, inputs, resolution, pre)
        .map_err(bald_error_core::Error::into_anyhow)?;
    let Some(id) = candidate.filter(|_| {
        inputs.options.image.headerless
            || bald_layout_types::loaded_header_address(
                layout.script.script_phdrs.as_deref(),
                &layout.image.segments,
                bald_layout_placement::elf_class(layout.target.arch),
            )
            .is_none()
    }) else {
        return Ok(layout);
    };
    drop(layout);
    rebind_missing(par, diagnostics, inputs, resolution, id, args)?;
    compute_layout(par, diagnostics, cache, inputs, resolution, None).map_err(bald_error_core::Error::into_anyhow)
}
#[cold]
fn rebind_missing<'link>(
    par: &bald_par::Par,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    inputs: LayoutInputs<'_, '_, 'link>,
    resolution: &mut Resolution<'link>,
    id: bald_input_types::GlobalId,
    args: &LinkArgs<'_, '_>,
) -> Result<()> {
    resolution.globals[id.index()].def = Definition::WeakUndef;
    resolution.globals[id.index()].rank = bald_resolve_types::RANK_UNDEF;
    resolution.values.set(id, bald_input_types::SymbolValue::ZERO);
    let script_symbols = inputs.options.script.sections.map(|s| s.symbols()).unwrap_or_default();
    let classification = bald_resolve_bind_undefined::classify::<false>(
        par,
        &mut resolution.globals,
        &[id],
        bald_resolve_bind_undefined::Inputs {
            script_layout: inputs.options.script.sections,
            explicit_undefined: &|name| args.elf.dynamic.undefined.iter().any(|root| root.as_bytes() == name),
            script_symbols: &script_symbols,
            files: inputs.files,
            discarded: inputs.discarded,
            dsos: inputs.dsos,
            // BFD's unavailable optional header symbol is not an unresolved
            // shared-output import, though a real DSO can still provide it.
            shared: false,
            magic: false,
            dynamic: args.elf.output_kind.is_shared() || args.elf.output_kind.is_pie() || !inputs.dsos.is_empty(),
            pic: args.elf.output_kind.is_shared() || args.elf.output_kind.is_pie(),
            relocatable: false,
            no_undefined: args.elf.linking.no_undefined,
            unresolved: args.elf.linking.unresolved,
            undef_action: args.elf.linking.undef_action,
            symbols: args.elf.linking.z_flags.symbols,
            phys_start_stop: false,
            standard_symbols: true,
        },
    );
    resolution.strong_dynamic_references.extend(classification.strong_dynamic_references);
    // Recheck this newly missing optional definition, without repeating warnings
    // already emitted for unrelated unresolved names during initial resolution.
    let undefined = std::mem::replace(&mut resolution.undefined, vec![id]);
    let tail = std::mem::replace(&mut resolution.undefined_tail, resolution.globals.len());
    let result = bald_undefined_diagnose::diagnose_live_undefined(
        par,
        diagnostics,
        resolution,
        bald_undefined_diagnose::UndefinedDiagnosticInputs {
            gc_sections: args.elf.layout.gc_sections,
            pic: args.elf.output_kind.is_pie(),
            relocatable: false,
            script: inputs.options.script.sections,
            discarded: inputs.discarded,
            files: inputs.files,
            unresolved: bald_args_elf::Unresolved::ReportAll,
            undef_action: match args.elf.linking.undef_action {
                UndefAction::ReportOnly => UndefAction::ReportOnly,
                UndefAction::Warn | UndefAction::Fail => UndefAction::Fail,
            },
            ignore_unresolved: &args.elf.linking.ignore_unresolved,
            // ELF finish checks explicit header requirements after the final layout.
            require_defined: &[],
            shared: false,
            no_undefined: args.elf.linking.no_undefined,
            ld_lld: false,
            debug: bald_layout_bin_names::DebugOutput::new(args.common.strip_debug, false, false)
                .with_gdb_only(args.common.strip_debug_gdb),
        },
    );
    resolution.undefined = undefined;
    resolution.undefined_tail = tail;
    if id.index() < tail && !resolution.undefined.contains(&id) {
        resolution.undefined.push(id);
    }
    // Bind real providers and diagnose using the input visibility first. Only
    // an unavailable automatic anchor is omitted from the rebuilt dynamic table.
    if result.is_ok() && matches!(resolution.globals[id.index()].def, Definition::WeakUndef) {
        resolution.globals[id.index()].visibility = 2;
    }
    result
}

/// Takes the room an incremental link leaves for patches out of `opts`, and
/// says whether to lay the image out again: a script's regions, assertions
/// and addresses, or those of options, may only have space for a plain link's.
#[cold]
pub fn drop_patch_room(opts: &mut Options<'_>, args: &LinkArgs<'_, '_>) -> bool {
    let image = &mut opts.image;
    let pinned = opts.script.sections.is_some()
        || !opts.script.section_start.is_empty()
        || image.control.rodata_segment.is_some()
        || image.control.ldata_segment.is_some();
    if !pinned || !image.incremental.enabled() {
        return false;
    }
    image.incremental = Incremental::Off;
    image.spare_program_headers = args.elf.layout.spare_program_headers.unwrap_or(0);
    // Only patches asked for an implied table.
    opts.sections.eh_frame_hdr &= !opts.sections.eh_frame_hdr_implied;
    true
}
