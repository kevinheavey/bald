#![cfg_attr(windows, allow(dead_code))]
use anyhow::Result;
use bald_error::implementation::{io_context as io_lit, io_context_message as io_msg};
use bald_input_load::InputContext;
use bald_input_origin::archive_member_is_excluded;
use bald_input_types::RawInput;
use bald_link_lto_generated::index_order::ordinary_position;
use bald_link_lto_generated::{LibraryOptions, integrate_generated};
use bald_link_lto_plugin::generated::{Metadata, Objects};
use bald_link_lto_plugin::runtime::ArchiveSelection;
use bald_link_lto_plugin::{BackendShape, PluginOptions, PluginSetup, Plugins, finish_plugin, load_plugins};
use bald_link_lto_summaries as summaries;
use bald_lto::GeneratedInputs;
use bald_lto_abi::{
    LDPK_COMMON, LDPK_DEF, LDPK_WEAKDEF, LDPR_PREVAILING_DEF, LDPR_PREVAILING_DEF_IRONLY_EXP, PluginId,
};
use bald_lto_comdat::Selection;
use bald_lto_extraction_history::versions::version_definitions as claimed_versions;
use bald_lto_rescan::{generated::retain_shared, reload::record_shared};
use bald_lto_resolution::{
    ClaimMode, ClaimedFile, NativeSymbols, ResolutionOptions, build_resolutions, strong_references,
};
use bald_lto_symbols::references::{dso_references, script_symbols};
use rustc_hash::{FxHashMap, FxHashSet};
use std::ffi::c_int;
pub type ExcludedLtoSymbols = FxHashSet<Vec<u8>>;
#[derive(Clone, Copy)]
pub struct SymbolOptions<'a> {
    pub duplicate_warnings: Option<&'a bald_args_diagnostics::Diagnostics>,
    pub extraction_reports: bool,
    pub backrefs: Option<&'a bald_args_diagnostics::Diagnostics>,
    pub trace_symbols: &'a [String],
    pub entry: &'a [u8],
    pub init_fini: [Option<&'a str>; 2],
    pub undefined: &'a [bald_script_name::Name],
    pub undefined_globs: &'a [String],
    pub wrap: &'a [String],
    pub defsyms: &'a [(String, u64)],
    pub defsym_aliases: &'a [(String, String)],
    pub script: Option<&'a bald_script_sections::Sections>,
    pub exclude_libs: &'a [String],
    pub exports_all: bool,
    pub allow_multiple_definitions: bool,
    pub demangle: bool,
    pub version_script: Option<&'a bald_version_script::VersionScript>,
    pub no_undefined_version: bool,
    pub dynamic_list: Option<&'a bald_version_script::DynamicList>,
    pub needed: &'a [bald_dynamic::SharedObject<'a>],
    pub extraction: bald_resolve_extract_types::Roots<'a>,
}
#[derive(Clone, Copy)]
pub struct RunOptions<'a> {
    pub diagnostics: &'a bald_args_diagnostics::Diagnostics,
    pub check_targets: fn(&[RawInput<'_>], Option<&[bool]>) -> Result<()>,
    pub plugin: PluginOptions<'a>,
    pub symbols: SymbolOptions<'a>,
    pub libraries: LibraryOptions<'a>,
}
use bald_link_lto_select::{reports, select_archive_ir, wrapping};

use bald_lto_initial_bindings::Retained;

struct ClaimedInputs<'link, 'names> {
    retained: Retained<RawInput<'link>>,
    claimed: Vec<ClaimedFile<'link>>,
    insertion_symbols:
        Vec<(&'link str, &'link [bald_input_types::LazySym<'link>], &'link [bald_input_types::GsymMeta])>,
    claimed_member: bool,
    excluded_symbols: ExcludedLtoSymbols,
    claimed_bytes: usize,
    native: NativeSymbols<'names>,
    comdats: Option<Selection>,
    temporary_directory: Option<tempfile::TempDir>,
}
#[expect(clippy::too_many_arguments, reason = "Claiming borrows independent plugin and input state.")]
fn claim_inputs<'link: 'names, 'names>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    raw: Vec<RawInput<'link>>,
    selection: Option<&ArchiveSelection>,
    plugins: &mut [PluginSetup<'link>],
    symbol_options: SymbolOptions<'names>,
    lto_count: usize,
    mut reconstructed: Option<Box<summaries::Claims<'link>>>,
    index_options: &[String],
) -> Result<ClaimedInputs<'link, 'names>> {
    let storage = input_context.storage();
    let insertion_symbols = reconstructed.as_mut().map(|claims| std::mem::take(&mut claims.1)).unwrap_or_default();
    let mut temporary_directory = None;
    let mut extract = |module: &mut bald_lto_input_fd::module::Module<'_>, index: usize| -> Result<String> {
        if let Some(path) = module.path() {
            return Ok(bald_input_file_name::of_path(path).into_owned());
        }
        if temporary_directory.is_none() {
            temporary_directory = Some(
                tempfile::Builder::new()
                    .prefix("bald-lto-in-")
                    .tempdir()
                    .map_err(|error| io_lit(error, "cannot create LTO temporary directory"))?,
            );
        }
        let path = temporary_directory
            .as_ref()
            .expect("temporary directory was just created")
            .path()
            .join(format!("m{index}.o"));
        module.stage(&path).map_err(|error| io_msg(error, format!("cannot write LTO temporary {}", path.display())))?;
        Ok(bald_input_file_name::of_path(&path).into_owned())
    };
    let raw_count = raw.len();
    let mut claimed = Vec::with_capacity(lto_count);
    let mut claimed_member = None;
    let mut excluded_symbols = ExcludedLtoSymbols::default();
    let mut claimed_bytes = 0usize;
    let mut retained = Retained::with_capacity(raw_count - lto_count);
    let mut native = NativeSymbols::default();
    let mut dso_only = Vec::new();
    native.lld = symbol_options.extraction.ld_lld;
    native.after_plugin.extend(selection.into_iter().flat_map(|selection| &selection.after_plugin));
    native.references.extend(
        selection
            .iter()
            .flat_map(|selection| &selection.runtime.names)
            .map(|name| storage.retain(name.as_bytes().to_vec()).as_slice()),
    );
    native.references.insert(symbol_options.entry);
    for name in symbol_options.init_fini.into_iter().flatten() {
        native.references.insert(name.as_bytes());
    }
    for undefined in symbol_options.undefined {
        native.references.insert(undefined.as_bytes());
    }
    for wrapped in symbol_options.wrap {
        native.redefined.insert(storage.retain(format!("__real_{wrapped}").into_bytes()).as_slice());
    }
    for (_, target) in symbol_options.defsym_aliases {
        native.references.insert(target.as_bytes());
    }
    bald_lto_symbols::references::seed_script(
        &mut native,
        (symbol_options.script, symbol_options.extraction.ld_lld),
        (symbol_options.defsyms, symbol_options.defsym_aliases),
        (symbol_options.extraction.expressions, selection.and_then(|s| s.script_provided.as_deref())),
    );
    if symbol_options.extraction.ld_lld {
        for dso in symbol_options.needed {
            record_shared(par, &mut native, dso);
            native.references.extend(dso_references(dso));
        }
    }
    let mut claim_names: FxHashMap<std::borrow::Cow<'_, str>, usize> = FxHashMap::default();
    let index_options = (symbol_options.extraction.ld_lld && bald_lto_index::skipped::enabled(index_options))
        .then(|| (index_options, bald_lto_index::skipped::empty_object_suffix(index_options)));
    let index_order = selection.and_then(|selection| selection.index_order.as_deref());
    let batch = plugins.len() == 1 && reconstructed.is_none() && plugins[0].plugin.is_isolated();
    let mut prepared = std::collections::VecDeque::new();
    let mut inputs = bald_link_lto_generated::index_order::inputs(raw, index_order);
    while let Some((index, unit)) = inputs.next() {
        let place = bald_lto_symbols::order::position(
            index,
            selection.map_or(0, |selection| selection.extracted[index]),
            index_order.filter(|_| symbol_options.extraction.ld_lld),
        );
        match unit {
            RawInput::Lto(unit) => {
                let probe =
                    |i: usize, unit: &bald_input_types::LtoUnit<'_>| unit.lazy && selection.is_some_and(|s| !s.live[i]);
                let probed = probe(index, unit);
                if batch && prepared.is_empty() {
                    let following = inputs.indexed_lto_prefix();
                    if !following.is_empty() {
                        let names: Vec<_> = std::iter::once((index, unit))
                            .chain(following)
                            .map(|(i, unit)| {
                                (
                                    bald_link_lto_generated::index_order::next_claim_name(
                                        unit,
                                        &mut claim_names,
                                        symbol_options.extraction.ld_lld,
                                        index_options,
                                    ),
                                    unit.data,
                                    !probe(i, unit),
                                )
                            })
                            .collect();
                        let views: Vec<_> =
                            names.iter().map(|(name, data, used)| (name.as_str(), *data, *used)).collect();
                        let handles = plugins[0].plugin.claim_many_with_used(&views)?;
                        prepared.extend(names.into_iter().zip(handles).map(|((name, _, _), handle)| (name, handle)));
                    }
                }
                let (claim_name, preclaimed) = match prepared.pop_front() {
                    Some((name, handle)) => (name, Some(handle)),
                    None => (
                        bald_link_lto_generated::index_order::next_claim_name(
                            unit,
                            &mut claim_names,
                            symbol_options.extraction.ld_lld,
                            index_options,
                        ),
                        None,
                    ),
                };
                let mut claim = reconstructed.as_mut().and_then(|claims| claims.take(unit, plugins));
                for (owner, setup) in plugins.iter_mut().enumerate() {
                    if claim.is_some() {
                        break;
                    }
                    let mut module = summaries::module(input_context, unit, unit.data, setup.plugin.is_isolated());
                    let name = if setup.gcc { extract(&mut module, index)? } else { claim_name.clone() };
                    let handle = match preclaimed {
                        Some(handle) => handle,
                        None => setup.plugin.claim_module(&name, module, !probed)?,
                    };
                    if let Some(handle) = handle {
                        if let Some(index) = &mut setup.index {
                            index.inputs.push((handle.0, name, unit.data));
                        }
                        claim = Some((PluginId(owner).claim(handle), setup.plugin.take_symbols(handle)));
                        break;
                    }
                }
                if let Some((id, symbols)) = claim {
                    if unit.has_object_only {
                        let objects = bald_input_parse_object_only::load(
                            par,
                            storage,
                            unit.name,
                            unit.data,
                            (unit.archive_name_len, unit.rank),
                        )?;
                        for object in objects {
                            retained.push(index, RawInput::Object(object));
                        }
                    }
                    let excluded = archive_member_is_excluded(
                        unit.name,
                        unit.archive_name_len,
                        symbol_options.exclude_libs,
                        symbol_options.extraction.ld_lld,
                    );
                    if excluded && !symbol_options.extraction.ld_lld {
                        let defined = [LDPK_DEF, LDPK_WEAKDEF, LDPK_COMMON];
                        for symbol in symbols.iter().filter(|s| defined.contains(&s.kind)) {
                            excluded_symbols.insert(symbol.name.clone());
                        }
                    }
                    claimed_bytes = claimed_bytes.saturating_add(unit.data.len());
                    let mode = if !probed {
                        claimed_member.get_or_insert(unit.archive_name_len != 0);
                        ClaimMode::Loaded
                    } else if plugins[id.owner.0].gcc {
                        ClaimMode::GccProbe
                    } else {
                        ClaimMode::LlvmProbe
                    };
                    claimed.push(ClaimedFile { id, mode, name: unit.name, position: place, symbols, excluded });
                } else if !probed && bald_input_scan::is_bitcode(unit.data) {
                    // A selected LLVM member no plugin took (GCC's alone is
                    // loaded) has no native code: dropping it would leave its
                    // definitions to a later library, or undefined. GNU ld
                    // refuses it too.
                    return Err(bald_error::unsupported(format!(
                        "{}: LLVM bitcode (LTO) object, but no linker plugin claimed it. \
                         Pass -plugin <LLVMgold.so>, or recompile without -flto / with -ffat-lto-objects",
                        unit.name
                    )));
                } else {
                    retained.push(
                        index,
                        bald_link_lto_fat::selected_native(
                            par,
                            storage,
                            unit,
                            selection.map_or(0, |s| s.extracted[index]),
                        )?,
                    );
                }
            }
            unit @ (RawInput::Member(_) | RawInput::Object(_)) => {
                retained.push(index, unit);
            }
            RawInput::Dso(dso) => {
                if symbol_options.extraction.ld_lld {
                    record_shared(par, &mut native, &dso);
                    native.references.extend(dso_references(&dso));
                } else if !dso.as_needed {
                    record_shared(par, &mut native, &dso);
                    dso_only.extend(dso_references(&dso).filter(|&name| native.references.insert(name)));
                } else {
                    for name in dso_references(&dso) {
                        let at = native.shared_references.entry(name).or_insert(index);
                        *at = (*at).max(index);
                    }
                }
                retained.push(index, RawInput::Dso(dso));
            }
        }
    }
    wrapping::move_reference_visibility(&mut claimed, symbol_options.wrap, symbol_options.extraction.ld_lld);
    forget_hidden_dso_references(&mut native, &claimed, dso_only);
    bald_lto_symbols::initial_bindings::prepare_commons(&claimed, &mut native);
    let comdats = bald_lto_symbols::groups::select(
        par,
        storage,
        retained.units(),
        (
            retained.positions(),
            selection.map(|s| s.live.as_slice()),
            selection.map(|s| s.extracted.as_slice()),
            index_order.filter(|_| symbol_options.extraction.ld_lld),
        ),
        index_order.filter(|_| !symbol_options.extraction.ld_lld),
        &claimed,
        |file| plugins[file.id.owner.0].plugin.comdat_keys(file.id.local),
        (&mut native, selection.map_or(&[], |selection| selection.runtime.call_members.as_slice())),
    )?;
    for name in symbol_options.wrap {
        // Wrapping redirects real references; listing a name alone does not
        // make an otherwise unused bitcode wrapper externally used (GNU ld PR
        // 31956), so an unreferenced one is IR-only and LTO may drop it.
        // GCC lists no builtin (`malloc`) its IR calls, so there a wrapper
        // that calls `__real_` counts as used.
        // LLD wraps an object's calls to its own definition too.
        let gnu = !symbol_options.extraction.ld_lld;
        let wrapper = storage.retain(format!("__wrap_{name}").into_bytes()).as_slice();
        let real = storage.retain(format!("__real_{name}").into_bytes()).as_slice();
        let ir_reference = |wanted: &[u8]| {
            claimed.iter().any(|file| {
                file.symbols.iter().any(|symbol| {
                    (symbol.kind == bald_lto_abi::LDPK_UNDEF || gnu && symbol.kind == bald_lto_abi::LDPK_WEAKUNDEF)
                        && symbol.name == wanted
                })
            })
        };
        if native.references.contains(name.as_bytes())
            || !gnu && native.defines(name.as_bytes(), true)
            || ir_reference(name.as_bytes())
            || (gnu || plugins.iter().any(|plugin| plugin.gcc))
                && (native.references.contains(real) || ir_reference(real))
        {
            native.references.insert(wrapper);
        }
        if gnu {
            native.references.insert(real);
        }
        if gnu || native.references.contains(real) || native.references.contains(wrapper) {
            native.references.insert(name.as_bytes());
        }
    }
    if index_order.is_some() && !symbol_options.extraction.ld_lld {
        retained = retained.physical_order();
    }
    Ok(ClaimedInputs {
        retained,
        claimed,
        insertion_symbols,
        claimed_member: claimed_member.unwrap_or(false),
        excluded_symbols,
        claimed_bytes,
        native,
        comdats,
        temporary_directory,
    })
}
pub struct RunOutput<'link> {
    pub provenance: Option<Box<bald_lto_extraction_history::Provenance<'link>>>,
    pub raw_inputs: Vec<RawInput<'link>>,
    pub plugin: Option<Plugins<'link>>,
    pub excluded_symbols: ExcludedLtoSymbols,
    pub lto_objects: Objects<'link>,
    pub trace: bald_elf_symbol_trace::Deferred,
}
impl<'link> RunOutput<'link> {
    fn unchanged(
        raw_inputs: Vec<RawInput<'link>>,
        trace: bald_elf_symbol_trace::Deferred,
        provenance: Option<Box<bald_lto_extraction_history::Provenance<'link>>>,
        version_definitions: Vec<&'link [u8]>,
    ) -> Self {
        Self {
            provenance,
            raw_inputs,
            trace,
            plugin: None,
            excluded_symbols: ExcludedLtoSymbols::default(),
            lto_objects: Objects::uncompiled(version_definitions),
        }
    }
}
pub fn run<'link: 'options, 'options>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    raw: Vec<RawInput<'link>>,
    options: RunOptions<'options>,
) -> Result<RunOutput<'link>> {
    let storage = input_context.storage();
    let mut raw = raw;
    let mut plugins = Vec::new();
    let mut plugin_wrap = options.symbols.wrap.to_vec();
    if options.symbols.extraction.ld_lld {
        plugin_wrap.extend(options.symbols.defsyms.iter().map(|(name, _)| name.clone()));
        plugin_wrap.extend(options.symbols.defsym_aliases.iter().map(|(name, _)| name.clone()));
        if let Some(script) = options.symbols.script {
            let overrides = script.effective_assignments().filter(|a| !a.provide);
            plugin_wrap.extend(overrides.map(|a| String::from_utf8_lossy(a.name.as_bytes()).into_owned()));
        }
        for unit in &raw {
            if let RawInput::Object(object) = unit {
                plugin_wrap.extend(
                    object.symbols[object.first_global..]
                        .iter()
                        .filter(|symbol| symbol.is_abs())
                        .map(|symbol| String::from_utf8_lossy(object.sym_name(symbol)).into_owned()),
                );
            }
        }
        plugin_wrap.sort_unstable();
        plugin_wrap.dedup();
    }
    let kind = bald_lto_symbols::classify(&raw);
    let opaque = kind == bald_lto_symbols::InputKind::Opaque;
    if kind == bald_lto_symbols::InputKind::Mixed
        && !options.symbols.extraction.ld_lld
        && options.plugin.previous.is_empty()
        && !bald_link_lto_plugin::requested(par, input_context, &raw, options.plugin)
    {
        return Ok(RunOutput::unchanged(raw, Default::default(), None, Vec::new()));
    }
    let reconstructed = if opaque {
        plugins = load_plugins(par, input_context, &raw, options.plugin, &plugin_wrap)?;
        Some(summaries::claim(
            input_context,
            &mut raw,
            &mut plugins,
            input_context.verbose(),
            options.symbols.extraction.ld_lld,
            options.plugin.arguments,
        )?)
    } else {
        None
    };
    let expanded = ((opaque || options.plugin.lld) && !options.symbols.undefined_globs.is_empty()).then(|| {
        bald_resolve_extract_globs::catalog_inputs(
            options.symbols.extraction.ld_lld,
            options.symbols.undefined,
            options.symbols.undefined_globs,
            &raw,
        )
    });
    let glob_start = options.symbols.extraction.undefined.len();
    let undefined = expanded.as_deref().unwrap_or(options.symbols.undefined);
    let options = RunOptions {
        symbols: SymbolOptions {
            undefined,
            extraction: bald_resolve_extract_types::Roots {
                undefined: expanded.as_deref().unwrap_or(options.symbols.extraction.undefined),
                ..options.symbols.extraction
            },
            ..options.symbols
        },
        ..options
    };
    let mut version_definitions = bald_link_lto_generated::lazy_version_definitions(
        &raw,
        options.symbols.extraction.ld_lld && options.symbols.version_script.is_some(),
    );
    let (mut trace, mut history) = (bald_elf_symbol_trace::Deferred::default(), None);
    let (mut raw, mut selection, pending_fat) = select_archive_ir(
        par,
        input_context,
        raw,
        options.symbols.extraction,
        (options.plugin.lld && expanded.is_some()).then_some((options.symbols.undefined_globs, glob_start)),
        options.plugin.arguments,
        options.plugin.path,
        (options.symbols.trace_symbols, opaque.then_some(&mut trace)),
        (options.symbols.extraction_reports, options.symbols.backrefs, &mut history),
    )?;
    let report_names =
        options.plugin.lld.then(|| bald_link_lto_generated::ReportNames::capture(&raw, options.plugin.lld));
    let archive_live = selection.as_ref().map(|selection| selection.live.as_slice());
    (options.check_targets)(&raw, archive_live)?;
    let lto_count = raw.iter().filter(|u| matches!(u, RawInput::Lto(_))).count();
    if lto_count == 0 {
        for setup in &mut plugins {
            setup.plugin.cleanup()?;
        }
        bald_link_lto_plugin::finish_empty_assembly(options.plugin.arguments)?;
        let provenance = reports::without_codegen(
            par,
            input_context,
            &mut raw,
            None,
            &pending_fat,
            history,
            (options.symbols.extraction, !options.plugin.kind.is_relocatable()),
        )?;
        return Ok(RunOutput::unchanged(raw, trace, provenance, version_definitions));
    }
    if reconstructed.is_none() {
        if options.plugin.lld && !options.symbols.wrap.is_empty() {
            plugin_wrap = bald_link_lto_select::wrapping::optimizer_names(&raw, &plugin_wrap, options.symbols.wrap);
        }
        plugins = load_plugins(par, input_context, &raw, options.plugin, &plugin_wrap)?;
    }
    if plugins.is_empty() {
        bald_link_lto_plugin::finish_empty_assembly(options.plugin.arguments)?;
        let provenance = reports::without_codegen(
            par,
            input_context,
            &mut raw,
            None,
            &pending_fat,
            history,
            (options.symbols.extraction, !options.plugin.kind.is_relocatable()),
        )?;
        return Ok(RunOutput::unchanged(raw, trace, provenance, version_definitions));
    }
    let deferred_bindings = if !options.symbols.extraction.ld_lld {
        bald_link_lto_plugin::runtime::retain_shared(
            par,
            storage,
            &mut raw,
            selection.as_mut(),
            options.symbols.extraction,
        )
    } else {
        Vec::new()
    };
    if let Some(selection) = &selection {
        bald_lto_symbols::order::retain_members(
            par,
            storage,
            &mut raw,
            &selection.live,
            &selection.extracted,
            selection.index_order.as_deref().filter(|_| !options.symbols.extraction.ld_lld),
        )?;
    }
    let reads = if options.symbols.extraction.ld_lld {
        None
    } else {
        Some(
            bald_lto_extraction_history::reads::ReadOrder::capture(
                &raw,
                selection.as_ref().map(|selection| selection.live.as_slice()),
                selection.as_ref().and_then(|selection| selection.index_order.as_deref()),
                pending_fat.iter().map(|pending| (pending.position, pending.unit)),
            )
            .ok_or_else(|| bald_error::implementation::missing("invalid plugin read positions"))?,
        )
    };
    let ClaimedInputs {
        mut retained,
        claimed,
        insertion_symbols,
        claimed_member,
        mut excluded_symbols,
        claimed_bytes,
        mut native,
        comdats,
        temporary_directory,
    } = claim_inputs(
        par,
        input_context,
        raw,
        selection.as_ref(),
        &mut plugins,
        options.symbols,
        lto_count,
        reconstructed,
        options.plugin.arguments,
    )?;
    // GCC records used offload objects while declining their native host
    // symbols. Its all_symbols_read hook emits the device registration
    // objects even when there are no host IR resolutions.
    let offload = storage.has_gcc_offload() && plugins.iter().any(|setup| setup.gcc);
    if claimed.is_empty() && !offload {
        for setup in &mut plugins {
            setup.plugin.cleanup()?;
        }
        bald_link_lto_plugin::finish_empty_assembly(options.plugin.arguments)?;
        let (mut kept, kept_positions) = retained.into_parts();
        let provenance = reports::without_codegen(
            par,
            input_context,
            &mut kept,
            Some(kept_positions),
            &pending_fat,
            history,
            (options.symbols.extraction, !options.plugin.kind.is_relocatable()),
        )?;
        return Ok(RunOutput::unchanged(kept, trace, provenance, version_definitions));
    }
    if plugins.len() > 1 {
        bald_lto_symbols::initial_bindings::cross_plugin(storage, &claimed, &mut native);
    }
    let (lto_references, mut lto_undefined, mut ir) = strong_references(&claimed, options.symbols.extraction.ld_lld);
    if let Some(ir) = ir.as_mut().filter(|_| !options.symbols.wrap.is_empty()) {
        ir.strong_wrapped_definitions =
            wrapping::strong_definitions(claimed.iter().flat_map(|file| &file.symbols), options.symbols.wrap);
    }
    if !options.symbols.extraction.ld_lld {
        bald_lto_rescan::reload::reopen_commons(par, &mut retained, &claimed, &mut native);
        bald_lto_symbols::initial_bindings::preserve_with_native_history(
            par,
            &mut retained,
            &lto_references,
            (selection.as_ref().and_then(|s| s.index_order.as_deref()), &claimed),
            &deferred_bindings,
            &native,
        );
        let reads = bald_lto_symbols::references::provided_reads(
            options.symbols.extraction.expressions,
            selection.as_ref().and_then(|s| s.script_provided.as_deref()),
        );
        ir = native.settled_ir_references(
            claimed.iter().flat_map(|file| &file.symbols).map(|s| s.name.as_slice()).chain(reads),
        );
    }
    if let Some(selection) = &selection
        && !selection.script_definitions.is_empty()
    {
        ir.get_or_insert_with(Default::default)
            .definitions
            .extend(selection.script_definitions.iter().cloned().map(|name| (name, 0)));
    }
    if !options.symbols.extraction.ld_lld {
        if !lto_references.is_empty() {
            bald_link_lto_generated::deferred::references(
                par,
                retained.units(),
                (retained.positions(), selection.as_ref().and_then(|s| s.index_order.as_deref()), &claimed),
                &lto_undefined,
                &mut native,
            );
        }
        bald_lto_symbols::initial_bindings::preserve_definitions_at(
            retained.units(),
            retained.positions(),
            selection.as_ref().and_then(|s| s.index_order.as_deref()),
            &claimed,
            &mut native,
        );
        bald_lto_rescan::reload::preserve_with_plan(
            par,
            &mut retained,
            &claimed,
            &lto_references,
            options.symbols.undefined.iter().map(|name| name.as_bytes()),
            options.symbols.extraction.expressions,
            &mut native,
            &mut ir,
        );
        if !native.common_bindings.is_empty() {
            ir.get_or_insert_with(Default::default).common_bindings = std::mem::take(&mut native.common_bindings);
        }
    }
    let common_exclusions = if options.symbols.extraction.ld_lld {
        bald_lld_common_owners::exclusions(
            retained.units(),
            retained.positions(),
            selection.as_ref().and_then(|s| s.index_order.as_deref()),
            &claimed,
            options.symbols.exclude_libs,
        )
    } else {
        Vec::new()
    };
    if !common_exclusions.is_empty() {
        native.common_exclusions = Some(Box::new(common_exclusions.iter().cloned().collect()));
    }
    if options.symbols.extraction.ld_lld && !options.symbols.wrap.is_empty() {
        // GCC's plugin has no get_wrap_symbols hook (ld.lld cannot link GCC IR).
        let gcc = claimed.iter().filter(|file| !file.probed() && plugins[file.id.owner.0].gcc);
        for (name, definer) in bald_lto_wrap::ir_bypassed_wraps(
            options.symbols.wrap,
            gcc.map(|f| (f.name, f.symbols.iter().map(|s| (&s.name[..], s.definition_rank().is_some())))),
        ) {
            options.diagnostics.warn(format_args!(
                "--wrap={name}: {definer} defines {name} in GCC LTO IR, and GCC's plugin cannot exclude wrapped \
                 symbols from optimization; calls to {name} from other GCC IR objects may bypass __wrap_{name}"
            ));
        }
    }
    let mut resolutions = build_resolutions(
        &claimed,
        &native,
        ResolutionOptions {
            exports_all: options.symbols.exports_all,
            preserve_all: options.plugin.kind.is_relocatable(),
            allow_multiple_definitions: options.symbols.allow_multiple_definitions,
            duplicate_warnings: options.symbols.duplicate_warnings,
            lld: options.symbols.extraction.ld_lld,
            comdats: comdats.as_ref(),
            demangle: options.symbols.demangle,
            version_script: options.symbols.version_script,
            dynamic_list: options.symbols.dynamic_list,
        },
    )?;
    if !resolutions.plugin_definitions.is_empty() {
        ir.get_or_insert_with(Default::default).plugin_definitions =
            std::mem::take(&mut resolutions.plugin_definitions);
    }
    if options.symbols.extraction.ld_lld {
        if !common_exclusions.is_empty() {
            ir.get_or_insert_with(Default::default).common_exclusions = common_exclusions;
        }
        excluded_symbols = bald_lto_symbols::order::excluded(&resolutions);
    }
    if (options.symbols.extraction.ld_lld || options.symbols.no_undefined_version)
        && (options.symbols.version_script.is_some()
            || options.symbols.script.is_some_and(|script| script.effective_assignments().any(|a| a.provide)))
    {
        version_definitions.extend(claimed_versions(
            storage,
            &resolutions,
            options.symbols.version_script.is_some(),
            options
                .symbols
                .script
                .into_iter()
                .flat_map(|script| script.effective_assignments())
                .filter(|a| a.provide)
                .map(|a| a.name.as_bytes()),
        ));
    }
    if options.symbols.extraction.ld_lld {
        bald_lto_symbols::lld::preserve(
            par,
            storage,
            &mut retained,
            selection.as_ref().and_then(|s| s.index_order.as_deref()),
            &claimed,
            (options.symbols.extraction.keep_commons, &native),
        )?;
    }
    let mut prevailing = options.symbols.extraction.ld_lld.then(|| bald_lto_symbols::order::prevailing(&resolutions));
    let native_preempted = (!options.symbols.extraction.ld_lld)
        .then(|| bald_link_lto_generated::preemption::native_names(&resolutions, &native));
    let mut generated_at = if options.symbols.extraction.ld_lld {
        bald_link_lto_generated::index_order::lld_position(
            retained.positions(),
            &claimed,
            selection.as_ref().and_then(|s| s.index_order.as_deref()),
        )
    } else {
        let at = bald_link_lto_generated::index_order::read_frontier(
            retained.units(),
            retained.positions(),
            &claimed,
            selection.as_ref().and_then(|s| s.index_order.as_deref()),
            claimed_member,
        );
        bald_input_rank::plugin_insertion(retained.units(), at, claimed_member)
    };
    let mut generated = GeneratedInputs::default();
    let has_regular = retained.pairs().any(|(unit, position)| {
        matches!(unit, RawInput::Object(_))
            || matches!(unit, RawInput::Member(_))
                && selection.as_ref().is_some_and(|selection| selection.live[position])
    });
    let mut gcc_objects = FxHashSet::default();
    let count = plugins.len();
    if options.symbols.extraction.ld_lld {
        bald_link_lto_generated::sections::apply(&mut plugins, &native, &claimed)?;
    }
    let mut by_plugin: Vec<Vec<(usize, Vec<c_int>)>> = (0..count).map(|_| Vec::new()).collect();
    // Keep implicit shared exports visible without blocking devirtualization.
    let whole_program = options.plugin.lld
        && matches!(options.plugin.kind, bald_lto_abi::OutputKind::Shared)
        && options.plugin.arguments.iter().any(|arg| arg == "whole-program-visibility");
    let (visibility, dispatch) = resolutions.into_dispatch();
    for (id, mut values) in dispatch {
        if whole_program && !plugins[id.owner.0].gcc {
            for value in values.iter_mut().filter(|v| **v == LDPR_PREVAILING_DEF_IRONLY_EXP) {
                *value = LDPR_PREVAILING_DEF;
            }
        }
        by_plugin[id.owner.0].push((id.local.0, values));
    }
    for (setup, values) in plugins.iter_mut().zip(by_plugin) {
        if values.is_empty() && !(offload && setup.gcc) {
            continue;
        }
        if let Some(index) = &setup.index
            && index.emit(&values)?
            && index.only
        {
            bald_env::isolated::complete()?;
            std::process::exit(0);
        }
        let shape = BackendShape { claimed_units: values.len(), claimed_bytes, has_regular };
        let output = finish_plugin(&mut setup.plugin, values, options.plugin.kind, shape, setup.gcc_wrapper.as_mut())?;
        for warning in output.warnings {
            options.diagnostics.warn(format_args!("{warning}"));
        }
        if let Some(index) = &setup.index
            && index.finish_direct_output()?
        {
            bald_env::isolated::complete()?;
            std::process::exit(0);
        }
        if options.plugin.lld
            && options.plugin.save_temps
            && !setup.gcc
            && let Some(plan) = &setup.index
        {
            bald_lto_saved_objects::native_objects(
                plan,
                options.plugin.output,
                options.plugin.arguments,
                &output.objects,
            )?;
        }
        if setup.gcc {
            gcc_objects.extend(output.objects.iter().cloned());
        }
        generated.objects.extend(output.objects);
        generated.libraries.extend(output.libraries);
        generated.library_paths.extend(output.library_paths);
    }
    let generated_count = generated.objects.len();
    let library_rescan = (!options.symbols.extraction.ld_lld && generated_count != 0)
        .then_some(retained.units().len() + generated_count);
    if generated_count != 0 || !generated.libraries.is_empty() {
        bald_input_rank::rescan_after_plugin(retained.units(), generated_at, false);
    }
    for setup in &mut plugins {
        setup.gcc_wrapper = None;
        setup.resolution_file = None;
    }
    let strong =
        if options.symbols.extraction.ld_lld { lto_undefined.iter().copied().collect() } else { Default::default() };
    let saved_objects = (options.plugin.lld && options.plugin.save_temps).then(|| generated.objects.clone());
    let (kept, kept_positions) = retained.into_parts();
    let mut out = integrate_generated(
        par,
        input_context,
        kept,
        generated_at,
        generated,
        (options.plugin.kind, report_names.as_ref().map(|names| (options.plugin.output, names))),
        options.libraries,
        ((options.symbols.wrap, ir.as_deref()), &strong, &gcc_objects, native_preempted.as_ref()),
    )?;
    if !options.symbols.extraction.ld_lld {
        retain_shared(&mut out, generated_at..generated_at + generated_count, (&kept_positions, &claimed), &native);
    }
    if let Some(objects) = saved_objects {
        bald_lto_assembly::saved::select(
            options.plugin.output,
            options.plugin.arguments,
            plugins
                .iter()
                .filter_map(|setup| setup.index.as_ref())
                .flat_map(|plan| plan.inputs.iter().map(|(_, name, _)| name.as_str())),
            &objects,
        )?;
    }
    let mut restored_reads = Vec::new();
    let (start, restored) = bald_link_lto_generated::pending_fat::restore(
        par,
        storage,
        &mut out,
        &pending_fat,
        (&kept_positions, |input, read| restored_reads.push((input, read))),
        (generated_at, generated_count, ordinary_position(&claimed), claimed_member),
        options.symbols.extraction,
        (&lto_undefined, &visibility, Some(&native), !options.plugin.kind.is_relocatable()),
    )?;
    generated_at = start;
    let library_rescan = library_rescan.map(|at| at + restored);
    let mut held = bald_lto_symbols::groups::preserve(
        par,
        storage,
        &mut out,
        generated_at..generated_at + generated_count,
        comdats.as_ref(),
        &claimed,
        |file| plugins[file.id.owner.0].plugin.comdat_keys(file.id.local),
        prevailing.as_mut(),
        native_preempted.as_ref(),
    )?;
    if options.symbols.extraction.ld_lld && !visibility.is_empty() {
        let names: Vec<_> = visibility
            .iter()
            .filter(|(name, _)| native.redefined.contains(name.as_slice()))
            .map(|(name, &visibility)| (name.as_slice(), visibility))
            .collect();
        if !names.is_empty() {
            let holder = bald_lto_comdat::object::visibility_holder(par, storage, &names)?;
            out.insert(generated_at, RawInput::Object(holder));
            held += 1;
        }
    }
    if let Some(prevailing) = prevailing {
        bald_lto_symbols::order::suppress_native_groups(
            par,
            storage,
            &mut out,
            generated_at..generated_at + generated_count + held,
            &prevailing,
            options.symbols.allow_multiple_definitions,
            comdats.as_ref(),
        )?;
    }
    bald_lto_symbols::apply_bindings(
        par,
        storage,
        &mut out,
        &visibility,
        if options.symbols.extraction.ld_lld { &[] } else { options.symbols.wrap },
        &lto_undefined,
        native.weak_references.as_deref(),
    )?;
    if library_rescan.is_some() {
        lto_undefined.extend(bald_lto_rescan::weak_member_references(&out, native.rescan_weak.as_deref()));
    }
    drop(temporary_directory);
    let provenance = (reads.is_some() || history.is_some()).then(|| {
        let origins = bald_lto_extraction_history::reads::OutputOrigins::new(
            kept_positions,
            pending_fat.iter().map(|pending| pending.position),
            restored_reads,
            generated_at..generated_at + generated_count + held,
            held,
        );
        Box::new(bald_lto_extraction_history::Provenance::new(origins, reads, history))
    });
    Ok(RunOutput {
        provenance,
        trace,
        raw_inputs: out,
        plugin: Some(Plugins(plugins.into_iter().map(|setup| setup.plugin).collect())),
        excluded_symbols,
        lto_objects: Objects {
            start: generated_at,
            count: generated_count + held,
            metadata: Some(Box::new(Metadata {
                insertion_symbols,
                script_provided: selection.as_ref().and_then(|s| s.script_provided.clone()),
                script_symbols: script_symbols(
                    &claimed,
                    options.symbols.extraction.expressions,
                    selection.as_ref().and_then(|s| s.script_positions.as_deref()),
                ),
                ir,
                library_rescan: library_rescan.map(|at| at + held),
                rescan_original: claimed_member && !options.symbols.extraction.ld_lld,
                references: lto_references.into_iter().map(|name| String::from_utf8_lossy(name).into_owned()).collect(),
                undefined: wrapping::undefined(lto_undefined, options.symbols.wrap),
                version_definitions,
            })),
        },
    })
}

/// GNU ld counts a shared library's reference to an IR definition only when
/// the definition is visible from outside (ld/plugin.c
/// `is_visible_from_outside`): a hidden or internal one stays IR-only, so the
/// plugin may internalize it and the library binds elsewhere. Forget those of
/// `dso_only`, the names only shared libraries referenced so far (native
/// objects record theirs later).
fn forget_hidden_dso_references<'a>(
    native: &mut NativeSymbols<'a>,
    claimed: &[ClaimedFile<'_>],
    dso_only: Vec<&'a [u8]>,
) {
    if dso_only.is_empty() {
        return;
    }
    // Merged visibility is the most constraining one: any internal or hidden
    // mention hides the name.
    let hidden: FxHashSet<&[u8]> = (claimed.iter().filter(|file| !file.probed()).flat_map(|file| &file.symbols))
        .filter(|symbol| matches!(symbol.visibility, 1 | 2))
        .map(|symbol| symbol.name.as_slice())
        .collect();
    for name in dso_only {
        if hidden.contains(name) {
            native.references.remove(name);
        }
    }
}

#[test]
fn physical_order_preserves_repeated_fat_input_positions() {
    let mut inputs = Retained::with_capacity(3);
    inputs.push(3, "shared");
    inputs.push(0, "native");
    inputs.push(0, "extra");
    let inputs = inputs.physical_order();
    assert_eq!(inputs.units(), ["native", "extra", "shared"]);
    assert_eq!(inputs.positions(), [0, 0, 3]);
    let (mut units, positions) = inputs.into_parts();
    units.insert(positions.partition_point(|&at| at < 1), "generated");
    assert_eq!(units, ["native", "extra", "generated", "shared"]);
}
