mod reexports;

use anyhow::{Context, Result};
use bald_process_lifetime::ProcessLifetime;
use rustc_hash::FxHashSet;
use std::path::Path;

use bald_macho_discover::{Discovery, DiscoveryInputs, discover};
use bald_macho_dylib::MachoDylib;
use bald_macho_exports::{WeakDefinitionInputs, interposable_definitions, weak_definitions};
use bald_macho_finish::{FinishContext, FinishDynamic, FinishInput, finish};
use bald_macho_finish_emit::{
    EmitCommandOptions, EmitConfig, EmitContext, EmitOptions, EmitSymbolOptions, IndirectTables,
};
use bald_macho_input::MachoObject;
use bald_macho_layout::{LayoutOptions, LayoutRequest, layout as layout_image};
use bald_macho_patch_snapshot::record::{IncrementalSource, PatchSource};
use bald_macho_prepare::{Prepared, prepare};
use bald_macho_tls_check as tls;

use bald_macho_core::{Arch, MachoOpts};

use bald_macho_link_image::addresses::{AddressImage, AddressImports, AddressOptions, AddressRequest, AddressSymbols};
use bald_macho_link_image::image::{ImageLink, ImageOptions, ImageRequest, ImageSynthetics};
use bald_macho_link_synthetics::SyntheticRequest;

pub struct LinkedImage<'link> {
    /// Complete except for the UUID and code signature: see `signature`.
    /// The file up to its link-edit data, then the rest.
    pub image: Vec<u8>,
    /// See `EmitOutput::holes`.
    pub holes: Vec<std::ops::Range<u64>>,
    pub linkedit: Vec<u8>,
    /// Where `linkedit` starts in the file; see `EmitOutput::linkedit`.
    pub linkedit_start: usize,
    /// What was already written to `MachoOpts::early_output`.
    pub early: Option<bald_macho_finish_emit::EarlyWrite>,
    pub map: Option<String>,
    /// `--print-symbol-order`'s text, when asked for.
    pub symbol_order: Option<Vec<u8>>,
    pub unused_dylibs: Vec<String>,
    pub warnings: Vec<String>,
    pub signature: bald_macho_finish_emit::PendingSignature,
    pub patch: Option<PatchSource<'link>>,
}

/// The definitions of the names in `aliases`, the only ones selecting an
/// alias asks for: whether each is weak, and its object's position from 1. A
/// strong definition replaces a weak one; otherwise the first is kept.
fn alias_definitions<'link>(
    par: &bald_par::Par,
    aliases: &[(String, String)],
    objects: &[MachoObject<'link>],
) -> rustc_hash::FxHashMap<&'link [u8], (bool, usize)> {
    use rayon::prelude::*;
    let named: rustc_hash::FxHashSet<u64> = (aliases.iter())
        .flat_map(|(real, alias)| [real, alias])
        .map(|name| bald_macho_input::SymbolName::new(name.as_bytes()).raw_hash())
        .collect();
    let found: Vec<Vec<(&[u8], bool)>> = (par.iter(objects))
        .map(|object| {
            (object.symbols.iter().enumerate())
                .filter(|(_, symbol)| {
                    !symbol.is_stab() && symbol.is_ext() && (symbol.is_defined_sect() || symbol.is_absolute())
                })
                .filter(|&(index, _)| named.contains(&object.symbol_hash(index)))
                .map(|(_, symbol)| (object.sym_name(symbol), symbol.is_weak_def()))
                .collect()
        })
        .collect();
    let mut definitions = rustc_hash::FxHashMap::default();
    for (position, names) in found.into_iter().enumerate() {
        for (name, weak) in names {
            let entry = definitions.entry(name).or_insert((weak, position + 1));
            if entry.0 && !weak {
                *entry = (weak, position + 1);
            }
        }
    }
    definitions
}

pub fn link<'link>(
    par: &bald_par::Par,
    output: &Path,
    opts: &MachoOpts,
    inputs: (Vec<MachoObject<'link>>, bald_macho_names_ahead::Ahead<'link>),
    dylibs: Vec<MachoDylib>,
    dylib_uses: &[bald_macho_core::DylibUse],
    phase: &mut dyn FnMut(&str),
) -> Result<LinkedImage<'link>> {
    let duplicates = bald_par::Mutex::new(None);
    let linked = link_unique(par, output, opts, inputs, dylibs, dylib_uses, (phase, &duplicates));
    bald_macho_symbol_errors::unless_duplicates(duplicates, opts.error_limit, linked)
}

/// As `link`, but leaves names defined more than once in `duplicates`
/// if it fails before it reports them.
fn link_unique<'link>(
    par: &bald_par::Par,
    output: &Path,
    opts: &MachoOpts,
    (objects, interned): (Vec<MachoObject<'link>>, bald_macho_names_ahead::Ahead<'link>),
    dylibs: Vec<MachoDylib>,
    dylib_uses: &[bald_macho_core::DylibUse],
    (phase, duplicates): (&mut dyn FnMut(&str), &bald_macho_symbol_errors::Duplicates),
) -> Result<LinkedImage<'link>> {
    let args = opts.args;
    // Treat object aliases like -alias throughout resolution, GC, exports,
    // and emission. Objects without N_INDR need no extra symbol traversal.
    // Command-line aliases enter the symbol table before object definitions.
    let mut aliases = opts.aliases.to_vec();
    let mut alias_positions = vec![0; aliases.len()];
    let mut hidden_aliases = Vec::new();
    let mut hidden_sources = Vec::new();
    let mut explicit_alias_roots = Vec::new();
    for (position, object) in objects.iter().enumerate().filter(|(_, object)| object.has_indirect_symbols) {
        for symbol in object
            .symbols
            .iter()
            .filter(|symbol| !symbol.is_stab() && symbol.is_ext() && symbol.n_type_field() == bald_macho_types::N_INDR)
        {
            let target = std::str::from_utf8(object.indirect_target(symbol))
                .context("non-UTF-8 indirect alias target is unsupported")?;
            let name =
                std::str::from_utf8(object.sym_name(symbol)).context("non-UTF-8 indirect alias name is unsupported")?;
            if symbol.is_private_ext() {
                hidden_sources.push((target.to_owned(), name.to_owned()));
            }
            aliases.push((target.to_owned(), name.to_owned()));
            alias_positions.push(position + 1);
        }
    }
    let input_aliases = aliases.len() != opts.aliases.len();
    let mut effective = *opts;
    if !aliases.is_empty() {
        let definitions = alias_definitions(par, &aliases, &objects);
        let selected = bald_macho_aliases::strength::select(
            &aliases,
            &alias_positions,
            |name| definitions.get(name.as_bytes()).copied(),
            args.demangle,
        )?;
        explicit_alias_roots.extend(
            selected.iter().filter(|&&index| alias_positions[index] == 0).map(|&index| aliases[index].1.clone()),
        );
        aliases = selected.into_iter().map(|index| std::mem::take(&mut aliases[index])).collect();
        hidden_aliases
            .extend(bald_macho_aliases::kept(hidden_sources, &aliases).into_iter().map(|(_, name)| name.into()));
        if !hidden_aliases.is_empty() {
            hidden_aliases.extend_from_slice(opts.unexported_symbols.unwrap_or_default());
            effective.unexported_symbols = Some(&hidden_aliases);
        }
        // The patch format records command-line aliases, not N_INDR inputs.
        effective.record_patch &= !input_aliases;
    }
    let opts = &MachoOpts { aliases: &aliases, ..effective };
    let Prepared {
        mut warnings,
        init_offsets,
        arch,
        mode,
        mut dylib_uses,
        previous_dylibs,
        mut names,
        object_names,
        mut import_ordinal,
        flat_ok,
        mut objects,
        mut dylibs,
        mut folds,
        live,
        mut out_secs,
        mut placements,
        mut globals,
        mut section_boundaries,
        commons,
        alias_common_targets,
        import_aliases,
        mut weak_imports,
        resolved_imports,
        hidden_weak,
        mut undefined_roots,
        symbol_order,
    } = prepare(par, opts, (&explicit_alias_roots, duplicates), (objects, interned), dylibs, dylib_uses, phase)?;
    let (page, stub_size) = (arch.page(), arch.stub_size());
    if let Some(live) = &live {
        aliases.retain(|(_, alias)| names.find(alias.as_bytes()).is_none_or(|name| live.name_is_referenced(name)));
    }
    let opts = &MachoOpts { aliases: &aliases, ..effective };
    // As ld64, which names the first in its own order.
    if args.no_weak_imports
        && let Some(name) =
            (weak_imports.iter()).filter(|name| import_ordinal.contains_key(name)).map(|&name| &names[name]).min()
    {
        let name = bald_macho_names::diagnostic_symbol(name, args.demangle);
        anyhow::bail!("weak import of symbol '{name}' not supported because of option: -no_weak_imports");
    }
    let dylib = mode.is_dylib_like();
    let base = opts.header.base_for(mode, arch);
    let dylib_weak_exports: FxHashSet<&[u8]> = (dylibs.iter())
        .flat_map(|dylib| dylib.weak_exports.iter().map(Vec::as_slice))
        .chain(opts.loader_weak_exports.iter().map(Vec::as_slice))
        .collect();
    let has_weak_dylib_exports = !dylib_weak_exports.is_empty();
    let has_weak_rust_dylib_exports =
        opts.header.incremental && dylib_weak_exports.iter().any(|name| bald_macho_exports::is_rust_name(name));
    let weak_inputs = WeakDefinitionInputs {
        objects: &objects,
        globals: &globals,
        hidden_weak: &hidden_weak,
        object_names: &object_names,
        names: &names,
        aliases: opts.aliases,
        exported: opts.exported_symbols,
        unexported: opts.unexported_symbols,
        dylib_weak_exports: &dylib_weak_exports,
        mode,
    };
    let mut weak_defs = weak_definitions(par, &weak_inputs);
    // A flat-namespace dylib reaches its own exports as the weak ones,
    // through stubs and bound slots, but bound by flat lookup.
    let interposable = if args.flat_namespace {
        interposable_definitions(&weak_inputs, |name| commons.get(&name).is_some_and(|common| !common.private))
    } else {
        FxHashSet::default()
    };
    weak_defs.extend(interposable.iter().copied());
    // Under flat lookup a selector stub's dispatcher is imported even when
    // no input names it, as ld64 makes it an undefined proxy.
    if flat_ok
        && names.find(b"_objc_msgSend").is_none()
        && objects.iter().any(|object| {
            (object.symbols.iter())
                .any(|symbol| symbol.is_undef() && object.sym_name(symbol).starts_with(b"_objc_msgSend$"))
        })
    {
        names.intern_unchecked(b"_objc_msgSend");
    }
    let Discovery {
        mut stub_names,
        objc_stub_names,
        objc_msg_send,
        mut got_names,
        mut import_all,
        mut local_got,
        pers_names,
        pers_idx,
        unwind,
        undefined_personalities,
        undefined,
        tlvp,
    } = discover(
        par,
        DiscoveryInputs {
            arch,
            has_dyld: mode.has_dyld(),
            objects: &objects,
            live: live.as_ref(),
            names: &names,
            object_names: &object_names,
            globals: &globals,
            commons: &commons,
            import_ordinal: &import_ordinal,
            flat_ok,
            weak_defs: &weak_defs,
        },
    )
    .map_err(anyhow::Error::msg)?;
    if opts.header.objc_stubs_small
        && arch == Arch::Arm64
        && !objc_stub_names.is_empty()
        && let Some(dispatcher) = objc_msg_send.filter(|name| {
            !globals.contains_key(name)
                || weak_defs.contains(name)
                || matches!(globals.get(name), Some(bald_macho_core::Def::Absolute { .. }))
        })
        && !stub_names.contains(&dispatcher)
    {
        stub_names.push(dispatcher);
    }
    // `-undefined warning` only warns about these, below.
    let warn_undefined = args.undefined == bald_args_macho::UndefinedTreatment::Warning;
    let mut warned_roots = if warn_undefined { std::mem::take(&mut undefined_roots) } else { Vec::new() };
    let defined =
        |name| globals.contains_key(&name) || commons.contains_key(&name) || alias_common_targets.contains_key(&name);
    let provided = |name| defined(name) || mode.has_dyld() && (flat_ok || import_ordinal.contains_key(&name));
    if !mode.is_dylib_like() {
        let candidates = bald_macho_core::entry_candidates(opts.entry, args.static_executable);
        if !candidates.iter().any(|candidate| names.find(candidate.as_bytes()).is_some_and(provided)) {
            undefined_roots.insert(0, (candidates[0].clone().into_bytes(), "the entry point"));
        }
    }
    // A dropped personality would leave the LSDA without the routine that
    // runs it, so a throw skips cleanups.
    let undefined = if undefined || !undefined_roots.is_empty() || !undefined_personalities.is_empty() {
        bald_macho_symbol_errors::undefined(
            par,
            bald_macho_symbol_errors::Undefined {
                objects: &objects,
                applied: &|atom| placements.get(atom).is_some(),
                live: live.as_ref(),
                names: &names,
                object_names: &object_names,
                provided: &|name| {
                    provided(name)
                        || names[name].starts_with(b"___dtrace_")
                        || objc_msg_send.is_some() && names[name].starts_with(b"_objc_msgSend$")
                },
                roots: &undefined_roots,
                personalities: &undefined_personalities,
                demangle: args.demangle,
                error_limit: opts.error_limit,
            },
        )
    } else {
        None
    };
    // ld64.lld reports the undefined symbols, then the duplicate ones.
    let duplicates = duplicates.with(Option::take);
    if let Some(error) = bald_macho_symbol_errors::error(undefined.into_iter().chain(duplicates), opts.error_limit) {
        return Err(error);
    }
    for name in opts.undefined {
        if let Some(id) = names.find(name.as_bytes()) {
            let id = import_aliases.get(&id).copied().unwrap_or(id);
            if !globals.contains_key(&id) && !commons.contains_key(&id) && import_ordinal.contains_key(&id) {
                import_all.insert(id);
            }
        }
    }
    if mode.has_dyld() && !mode.is_dylib_like() {
        let candidates = bald_macho_core::entry_candidates(opts.entry, args.static_executable);
        if let Some(name) = candidates.iter().find_map(|candidate| names.find(candidate.as_bytes()))
            && !globals.contains_key(&name)
            && (flat_ok || import_ordinal.contains_key(&name))
        {
            if !stub_names.contains(&name) {
                stub_names.push(name);
            }
            if !got_names.contains(&name) {
                got_names.push(name);
            }
            import_all.insert(name);
        }
    }
    tls::check(tls::Inputs {
        arch,
        objects: &objects,
        placements: &placements,
        object_names: &object_names,
        names: &names,
        globals: &globals,
        dylibs: &dylibs,
        loader_thread_locals: opts.loader_thread_local_exports,
        ordinals: &import_ordinal,
        tlvp: tlvp.names(),
    })?;
    let reexports = reexports::plan(
        reexports::Request {
            opts,
            mode,
            objects: &objects,
            names: &names,
            globals: &globals,
            commons: &commons,
            import_ordinal: &import_ordinal,
            import_aliases: &import_aliases,
        },
        &mut import_all,
    )?;
    if warn_undefined {
        // Before flattening the ordinals, known dylib exports and explicit -U
        // exemptions have providers. Only live imports without one need a warning.
        let mut missing: FxHashSet<_> = (import_all.iter().copied())
            .filter(|id| !import_ordinal.contains_key(id) && !bald_macho_names::unreported_undefined(&names[*id]))
            .collect();
        let mut roots: Vec<_> = missing.iter().map(|&id| (names[id].to_vec(), "")).collect();
        roots.sort_unstable();
        missing.extend(warned_roots.iter().filter_map(|(name, _)| names.find(name)));
        roots.append(&mut warned_roots);
        if !mode.is_dylib_like()
            && let Some(entry) = bald_macho_core::entry_candidates(opts.entry, args.static_executable)
                .iter()
                .find(|candidate| names.find(candidate.as_bytes()).is_some_and(|id| missing.contains(&id)))
        {
            roots.push((entry.clone().into_bytes(), "the entry point"));
        }
        if !roots.is_empty()
            && let Some(report) = bald_macho_symbol_errors::undefined(
                par,
                bald_macho_symbol_errors::Undefined {
                    objects: &objects,
                    applied: &|atom| placements.get(atom).is_some(),
                    live: live.as_ref(),
                    names: &names,
                    object_names: &object_names,
                    provided: &|name| !missing.contains(&name),
                    roots: &roots,
                    personalities: &[],
                    demangle: args.demangle,
                    error_limit: 0,
                },
            )
        {
            warnings.extend(report.into_messages());
        }
    }
    init_offsets.finish_discovery(&mut objects);
    // Library load policy follows the references that resolution saw,
    // including dead atoms. Emitted symbol/bind tables stay live-only.
    let dylib_imports = || import_all.iter().chain(&resolved_imports);
    let unused = bald_macho_dylib_plan::unused(dylibs.len(), dylib_imports(), &import_ordinal);
    let unused_dylibs =
        (unused.iter()).filter(|_| args.warn_unused_dylibs).map(|&index| dylibs[index].install_name.clone()).collect();
    bald_macho_dylib_plan::weaken_optional(&mut dylib_uses, dylib_imports(), &import_ordinal, &weak_imports);
    bald_macho_dylib_plan::fulfil_previous(&previous_dylibs, dylib_imports(), &import_ordinal, &names, &mut dylib_uses);
    let planned: Vec<String> =
        if opts.header.incremental { bald_macho_dylib_plan::named(&dylibs, &dylib_uses) } else { Vec::new() };
    let mut left_out_exports = FxHashSet::default();
    let removed_weak = bald_macho_dylib_plan::strip(
        &unused,
        args.dead_strip_dylibs,
        &mut dylibs,
        &mut dylib_uses,
        &mut import_ordinal,
        &mut left_out_exports,
    );
    let left_out_dylibs =
        (planned.into_iter()).filter(|name| dylibs.iter().all(|dylib| dylib.install_name != *name)).collect();
    // Preserve native overrides through a stripped public reexport. ld64.lld
    // does not announce newly generated LTO definitions through this path.
    let native_weak_overrides: FxHashSet<&[u8]> = removed_weak
        .iter()
        .filter_map(|name| names.find(name))
        .filter(|name| match globals.get(name) {
            Some(bald_macho_core::Def::Section { obj, .. }) => !objects[obj.index()].lto_generated,
            Some(bald_macho_core::Def::Absolute { .. }) => objects.iter().any(|object| {
                !object.lto_generated
                    && object.symbols.iter().any(|symbol| {
                        symbol.is_ext()
                            && symbol.is_absolute()
                            && !symbol.is_weak_def()
                            && object.sym_name(symbol) == &names[*name]
                    })
            }),
            _ => false,
        })
        .map(|name| &names[name])
        .collect();
    drop(removed_weak);
    let optional_dylibs = if opts.header.incremental {
        dylib_uses
            .iter()
            .enumerate()
            .filter(|(_, usage)| usage.optional && !usage.reexport && !usage.upward)
            .map(|(index, _)| index as u32 + 1)
            .collect()
    } else {
        Vec::new()
    };
    let imported_weak_defs =
        bald_macho_finish::imported_weak_definitions(&dylibs, &names, &import_ordinal, opts.loader_weak_exports);
    // Export-trie reexports name load commands even when ordinary imports
    // use flat lookup. Capture only these targets after dylib renumbering.
    let reexport_ordinals = (args.flat_namespace && !reexports.is_empty()).then(|| {
        reexports
            .iter()
            .filter_map(|&(_, target)| import_ordinal.get(&target).map(|&ordinal| (target, ordinal)))
            .collect::<rustc_hash::FxHashMap<_, _>>()
    });
    if args.flat_namespace {
        bald_macho_dylib_plan::flatten(&mut import_ordinal);
    }
    let thumb_tails = if arch == Arch::Arm {
        bald_macho_link_image::addresses::thumb_tail_targets(
            &out_secs,
            &objects,
            &object_names,
            &stub_names,
            &objc_stub_names,
        )
    } else {
        Vec::new()
    };
    let interwork = if arch == Arch::Arm {
        bald_macho_arm_interwork::plan_interwork(
            &out_secs,
            bald_macho_arm_interwork::Modes {
                objects: &objects,
                names: &object_names,
                globals: &globals,
                sections: &bald_macho_reloc_target::SectionIndex::new(&objects),
            },
            &stub_names.iter().chain(&objc_stub_names).copied().collect(),
        )
    } else {
        bald_macho_arm_interwork::Interwork::default()
    };
    let mut synthetic = bald_macho_link_synthetics::add(SyntheticRequest {
        thumb_tails,
        interwork_size: interwork.size,
        sectcreate: opts.sectcreate,
        out_secs: &mut out_secs,
        names: &names,
        tlvp_names: tlvp.names(),
        objc_stub_names: &objc_stub_names,
        stub_names: &stub_names,
        got_names: &got_names,
        local_got_names: local_got.names(),
        commons: &commons,
        stub_size,
        arch,
        unwind,
        got_const: opts.header.data_const != Some(false),
        header: opts.header,
        personality_count: pers_names.len(),
        no_unwind_info: arch == Arch::Arm || args.no_compact_unwind,
        incremental: opts.header.incremental,
    })?;
    section_boundaries.complete(&mut out_secs, opts.header)?;
    // Remapped images cannot place new atoms by their original section names.
    // Synthetic reserves would also collide with explicit rename destinations.
    let renamed = !(opts.header.section_renames.is_empty() && opts.header.segment_renames.is_empty());
    if opts.header.incremental && !renamed && bald_macho_incremental_fits::empty_sections_fit(out_secs.len()) {
        bald_macho_core::add_incremental_sections(&mut out_secs);
    }
    // armv7k objects carry compact unwind, which bald cannot yet turn into
    // __unwind_info for 32-bit ARM: frames that only it describes do not
    // unwind, so an exception through them terminates.
    if arch == Arch::Arm
        && !args.no_compact_unwind
        && (objects.iter().flat_map(|object| &object.sections))
            .any(|section| section.size != 0 && section.is_section(bald_macho_types::SectionKind::CompactUnwind))
    {
        warnings.push(String::from(
            "32-bit ARM compact unwind is not supported: no __unwind_info is written, so exceptions cannot unwind \
             through functions without __eh_frame entries",
        ));
    }
    let mut islands = bald_macho_thunks::Planner::default();
    // Discovery reserved __unwind_info for every live record and every FDE
    // and an end for each, in regular pages. With atoms placed, the entries
    // are known by place and by encoding, as relocation encodes and folds
    // them into compressed pages; patch links keep regular pages and the
    // reserve. An island between two functions keeps the first one's end:
    // count again once islands are placed.
    let unwind_reserve = (synthetic.unwind.filter(|_| !opts.header.incremental))
        .zip(arch.as_64())
        .map(|(section, arch)| (section, out_secs[section.index()].extent, arch));
    let size_unwind =
        |out_secs: &mut [bald_macho_core::OutSec], placements: &bald_macho_core::MachoPlacements| -> Result<()> {
            let Some((section, reserve, arch)) = unwind_reserve else { return Ok(()) };
            // No entry lies further from the first than the whole image,
            // aligned, by -sectalign too.
            let sectalign = args.sectalign.iter().map(|&(.., align)| align).max().unwrap_or(0);
            let span = (out_secs.iter()).fold(0u64, |span, section| {
                let align = 1u64.checked_shl(section.align_pow2.max(sectalign).max(16)).unwrap_or(u64::MAX);
                span.saturating_add(section.extent.allocated()).saturating_add(align)
            });
            let inputs = bald_macho_unwind_bound::Inputs {
                arch,
                objects: &objects,
                placements,
                folds: &folds,
                object_names: &object_names,
                personality_indices: &pers_idx,
            };
            let counts = bald_macho_unwind_bound::counts(par, &inputs, span, pers_names.len());
            let size = u64::try_from(bald_macho_unwind_table::size_bound(counts))?;
            // The bound covers compressed pages, which can outgrow a regular
            // reserve of one or two entries by their table.
            out_secs[section.index()].extent = if size > 0 { size.into() } else { reserve };
            Ok(())
        };
    size_unwind(&mut out_secs, &placements)?;
    // x86_64 and arm64 GOT loads may need a slot the placed image proves.
    let far_got = matches!(arch, bald_macho_core::Arch::X86_64 | bald_macho_core::Arch::Arm64);
    let mut original_extents =
        (far_got && opts.header.incremental).then(|| out_secs.iter().map(|s| s.extent).collect::<Vec<_>>());
    let layout = loop {
        let image = layout_image(LayoutRequest {
            output,
            options: LayoutOptions {
                sectalign: &args.sectalign,
                install_name: opts.install_name,
                chained_fixups: opts.chained_fixups,
                init_routine: opts.init.is_some(),
                rpaths: opts.rpaths,
                headerpad: args.headerpad,
                headerpad_max: args.headerpad_max,
                header: opts.header,
                segments: &section_boundaries.segment_names(),
                bounded: &(section_boundaries.section_ids().into_iter())
                    .chain(synthetic.sectcreate.iter().map(|&(section, _)| section))
                    .collect::<Vec<_>>(),
                platform_version: args.platform.version,
            },
            objects: &objects,
            dylibs: &dylibs,
            out_secs: &mut out_secs,
            arch,
            page,
            mode,
        })?;
        if !far_got
            || bald_macho_discover::far_got::extend(
                &out_secs,
                &placements,
                &objects,
                &object_names,
                &globals,
                &synthetic,
                bald_macho_discover::far_got::Slots { imports: &got_names, local: &mut local_got },
            ) == 0
        {
            if arch == Arch::Arm64
                && islands.extend(
                    par,
                    bald_macho_thunks::Inputs {
                        objects: &objects,
                        object_names: &object_names,
                        globals: &globals,
                        stubs: [
                            bald_macho_thunks::Stubs {
                                section: synthetic.stubs,
                                names: &stub_names,
                                base: 0,
                                stride: stub_size,
                            },
                            bald_macho_thunks::Stubs {
                                section: synthetic.objc_stubs,
                                names: &objc_stub_names,
                                base: synthetic.objc_stubs_base,
                                stride: synthetic.objc_encoding.stride(),
                            },
                        ],
                    },
                    &mut out_secs,
                    &mut placements,
                    original_extents.as_deref_mut(),
                )?
            {
                size_unwind(&mut out_secs, &placements)?;
                continue;
            }
            break image;
        }
        // Replan until GOT growth creates no further out-of-range loads.
        // Restore input sizes so incremental reserves are applied just once.
        if let Some(sizes) = &original_extents {
            for (section, size) in out_secs.iter_mut().zip(sizes) {
                section.extent = *size;
            }
        }
        bald_macho_link_synthetics::grow_got(
            &mut out_secs,
            &mut synthetic.got,
            got_names.len() + local_got.names().len(),
            opts.header,
        )?;
        if let Some(sizes) = &mut original_extents {
            *sizes = out_secs.iter().map(|s| s.extent).collect();
        }
    };
    let mut thunks = islands.finish();
    // __PAGEZERO and __TEXT, then the data segments, for segment$ bounds.
    let mut segments: Vec<(&str, u64, u64)> = vec![("__TEXT", base, layout.text_vmsize)];
    if !dylib && base > 0 {
        segments.push(("__PAGEZERO", 0, base));
    }
    segments.extend(layout.data_segs.iter().map(|segment| (segment.name.as_str(), segment.vmaddr, segment.vmsize)));
    let mut addresses = bald_macho_link_image::addresses::resolve(AddressRequest {
        options: AddressOptions { mode, entry: opts.entry, demangle: args.demangle, stub_size, arch },
        image: AddressImage { out_secs: &out_secs, placements: &placements, objects: &objects, synthetic: &synthetic },
        imports: AddressImports {
            stub_names: &stub_names,
            objc_stub_names: &objc_stub_names,
            got_names: &got_names,
            local_got: &local_got,
            tlvp: &tlvp,
            all: import_all,
        },
        symbols: AddressSymbols {
            names: &names,
            alias_common_targets,
            section_boundaries: &section_boundaries,
            segments: &segments,
            globals: &mut globals,
        },
        section_order: (&layout.text_out, &layout.data_out),
    })?;
    if let Some((section, tails)) = &synthetic.thumb_tails {
        addresses.imports.interwork = interwork.place(out_secs[section.index()].addr, tails.len());
    }
    let mut image = bald_macho_link_image::image::build(
        par,
        ImageRequest {
            options: ImageOptions {
                arch,
                page,
                init: opts.init,
                demangle: args.demangle,
                sectcreate: opts.sectcreate,
                stub_size,
                linkedit_fileoff: layout.linkedit_fileoff,
                flat_ok,
            },
            link: ImageLink {
                objects: &objects,
                placements: &placements,
                names: &names,
                globals: &globals,
                import_ordinal: &import_ordinal,
            },
            synthetics: ImageSynthetics {
                synthetic: &synthetic,
                stub_names: &stub_names,
                objc_stub_names: &objc_stub_names,
                objc_msg_send,
                got_names: &got_names,
                local_got: &local_got,
            },
            out_secs,
            addresses,
        },
    )?;
    init_offsets.write(
        &mut image.output,
        &bald_macho_reloc_target::RelocTargetContext {
            out_secs: &image.out_secs,
            placements: &placements,
            objects: &objects,
            object_names: &object_names,
            globals: &globals,
            demangle: args.demangle,
        },
        &image.imports,
        base,
    )?;
    phase("macho-layout");
    // A patch could move a section or segment while its section$/segment$
    // bounds keep their recorded addresses, and rebuilds the export trie
    // without re-exports.
    let record_patch = opts.record_patch && section_boundaries.is_empty() && reexports.is_empty();
    // A plain-byte patch keeps branch-thunk islands: they lie between atoms,
    // and it leaves every relocated field, so each branch keeps its route
    // and each thunk its code while no address moves.
    let section_offsets = record_patch.then(|| PatchSource::offsets(&image.out_secs));
    // Converted tables retain a plain-byte snapshot: unchanged initializer
    // inputs do not prevent patching an ordinary function body. Their input
    // and output shapes differ, so the general placer must not replay them.
    // Incremental islands belong to their callers. Include their space
    // in the slots recorded for the placer, even for the last atom.
    let incremental = (record_patch && opts.header.incremental && init_offsets.is_empty())
        .then(|| (PatchSource::sections(&image.out_secs), image.imports.clone(), std::mem::take(&mut thunks.growth)));
    let emitted = finish(
        par,
        FinishInput {
            context: FinishContext {
                replan: opts.replan,
                early_output: opts.early_output,
                phase,
                folds: &folds,
                optimize_hints: opts.optimize_hints,
                error_limit: opts.error_limit,
                demangle: args.demangle,
                link: EmitContext {
                    output,
                    options: EmitOptions {
                        symbols: EmitSymbolOptions {
                            folded: (!opts.header.keep_icf_stabs && !folds.is_empty()).then_some(&folds),
                            discard_locals: opts.discard_locals,
                            debug_map: !opts.strip_debug,
                            ast_paths: &args.ast_paths,
                            exported: opts.exported_symbols,
                            unexported: opts.unexported_symbols,
                            aliases: opts.aliases,
                            oso_prefix: opts.oso_prefix,
                        },
                        commands: EmitCommandOptions {
                            header: opts.header,
                            flat_namespace: args.flat_namespace,
                            compatibility_version: args.compatibility_version,
                            current_version: args.current_version,
                            platform_version: args.platform.version,
                            rpaths: opts.rpaths,
                        },
                        map: opts.emit_map,
                        dead_strip: opts.dead_strip,
                    },
                    objects: &objects,
                    dylibs: &dylibs,
                    placements: &placements,
                    names: &names,
                    object_names: &object_names,
                    globals: &globals,
                    hidden_weak: &hidden_weak,
                },
                dynamic: FinishDynamic {
                    native_weak_overrides: &native_weak_overrides,
                    loader_weak_exports: opts.loader_weak_exports,
                    imported_weak_defs: &imported_weak_defs,
                    import_ordinal: &import_ordinal,
                    weak_imports: &weak_imports,
                    pers_idx: &pers_idx,
                    indirect: IndirectTables {
                        synthetic: &synthetic,
                        stub_names: &stub_names,
                        got_names: &got_names,
                        local_got_names: local_got.names(),
                        tlvp_names: tlvp.names(),
                    },
                    weak_defs: &weak_defs,
                    interposable: &interposable,
                    reexports: &reexports,
                    reexport_ordinals: reexport_ordinals.as_ref(),
                },
            },
            config: EmitConfig { arch, mode, page, dylib_uses },
            layout,
            image,
            thunks,
        },
    )?;
    let (incremental, object_names) = if let Some((sections, imports, island_growth)) = incremental {
        let source = IncrementalSource {
            island_growth,
            lto_facts: opts.lto_facts.clone(),
            has_weak_exports: emitted.weak_exports,
            weak_dylib_imports: imported_weak_defs,
            dead_strip: opts.dead_strip,
            optional_dylibs,
            left_out_dylibs,
            left_out_exports,
            has_weak_dylib_exports,
            has_weak_rust_dylib_exports,
            names: std::mem::take(&mut names),
            object_names,
            globals: std::mem::take(&mut globals),
            sections,
            imports,
            import_ordinal: std::mem::take(&mut import_ordinal),
            weak_imports: std::mem::take(&mut weak_imports),
        };
        (Some(source), None)
    } else {
        (None, Some(object_names))
    };
    let patch = section_offsets
        .map(|offsets| PatchSource::take(&mut objects, &mut placements, &mut folds, offsets, incremental));
    if opts.retain_link {
        let _retained = ProcessLifetime::new((
            objects,
            dylibs,
            names,
            object_names,
            placements,
            globals,
            folds,
            live,
            commons,
            hidden_weak,
            (stub_names, got_names),
        ));
    }
    Ok(LinkedImage {
        image: emitted.image,
        holes: emitted.holes,
        linkedit: emitted.linkedit,
        linkedit_start: emitted.linkedit_start,
        early: emitted.early,
        map: emitted.map,
        symbol_order,
        unused_dylibs,
        warnings,
        signature: emitted.signature,
        patch,
    })
}
