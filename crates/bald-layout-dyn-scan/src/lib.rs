mod ifunc_binding;
mod library_names;
mod refused;
use anyhow::Result;
use bald_elf_types::{Arch, EM_ARM, EM_PPC, EM_SPARCV9, SHT_NOBITS, STT_OBJECT};
use bald_input_origin::archive_member_is_excluded;
use bald_input_storage::par_collect_ok;
use bald_input_types::{DsoId, FileId, FileRef, GlobalId, InputSymbolId};
use bald_layout_dyn_common::binding::BindingPolicy;
use bald_layout_dyn_common::export_versions::exported_spelling;
use bald_layout_dyn_common::split_symver;
use bald_layout_types::GlobalSet;
use bald_par::ParIteratorExt;
use bald_reloc_scan::{GF_INTERPOSABLE, GF_NOTEXT_WORD, GF_UNDEFINED_WEAK};
use bald_reloc_scan::{ScanCommonInputs, ScanContext, ScanInputs, ScanResult, X86ScanOptions};
use bald_reloc_scan_dispatch::scan_file;
use bald_resolve_types::{Definition, Global, Resolution};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
pub struct ScanPre {
    pub direct_sites: Option<Box<bald_reloc_recovery_records::DirectSites>>,
    pub exports: Vec<GlobalId>,
    pub dso_name_globals: Vec<Option<GlobalId>>,
    pub library_exports: usize,
    pub export_node: bald_version_script::ExportNodes,
    pub explicit_ver: FxHashMap<GlobalId, (Vec<u8>, bool)>,
    pub preemptible: GlobalSet,
    pub global_flags: Vec<u8>,
    pub per_file_got: Vec<ScanResult>,
    pub ifunc_exports: Vec<InputSymbolId>,
}
#[derive(Clone, Copy)]
pub struct ScanPrepareOptions<'a> {
    pub binding: BindingPolicy<'a>,
    pub memtag: bool,
    pub diagnostics: Option<&'a bald_args_diagnostics::Diagnostics>,
    pub export_dynamic: bool,
    pub no_undefined_version: bool,
    pub dynamic_undefined_weak: Option<bool>,
    pub pie_loader: bool,
    pub no_dynamic_linker: bool,
    pub pie: bool,
    pub script: Option<&'a bald_script_sections::Sections>,
    pub gc_sections: bool,
    pub allow_shlib_undefined: bool,
    pub needed: &'a bald_layout_dyn_common::needed::NeededLibraries<'a>,
    pub notext_weak_words: bool,
    pub parsed_version_classes: bool,
}
#[derive(Clone, Copy)]
pub struct ScanOptions<'a> {
    pub emit_symtab: bool,
    pub tls_ie_layout: bool,
    pub noinhibit_exec: bool,
    pub gold: bool,
    pub arch: Arch,
    pub pie: bool,
    pub pack_relative_relocs: bool,
    pub arm: bald_args_elf::ArmOptions,
    pub x86_no_reloc_overflow: bool,
    pub notext_words: bool,
    pub notext_protected: bool,
    pub no_copy_reloc: bool,
    pub x86_relax: bool,
    pub x86_far_got: Option<&'a rustc_hash::FxHashSet<bald_got_key::GotTarget>>,
    /// The TOCs of a GNU ppc64 link laid out again for several.
    pub ppc64_tocs: Option<&'a std::sync::Arc<bald_ppc64_tocs::Plan>>,
    pub prepare: ScanPrepareOptions<'a>,
}
pub struct ScanPrepare {
    exports: Vec<GlobalId>,
    dso_name_globals: Vec<Option<GlobalId>>,
    library_exports: usize,
    export_node: bald_version_script::ExportNodes,
    explicit_ver: FxHashMap<GlobalId, (Vec<u8>, bool)>,
    preemptible: GlobalSet,
    gflags: Vec<u8>,
    has_interposable: bool,
    has_absolute: bool,
    has_ifuncs: bool,
    ifunc_exports: Vec<InputSymbolId>,
}
mod collected;
/// Bind every export locally in a program that turned out to be static.
pub fn localize_static(globals: usize, bindings: (&mut GlobalSet, &mut [u8], &mut Vec<GlobalId>)) {
    bald_layout_gnu_got_exports::localize_static(globals, bindings);
}
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn drop_unneeded_exports(
    par: &bald_par::Par,
    (files, dsos): (&[FileRef], &[bald_dynamic::SharedObject]),
    resolution: &Resolution,
    opts: &ScanPrepareOptions<'_>,
    used_dsos: &FxHashSet<DsoId>,
    (exports, library_exports): (&mut Vec<GlobalId>, usize),
    explicit_ver: &mut FxHashMap<GlobalId, (Vec<u8>, bool)>,
    bindings: (&mut GlobalSet, &mut [u8], &mut Vec<GlobalId>),
) {
    bald_layout_gnu_got_exports::drop_unneeded_exports(
        par,
        (files, dsos),
        resolution,
        (opts.binding.lld, opts.binding.shared, opts.needed, opts.script, opts.dynamic_undefined_weak == Some(true)),
        used_dsos,
        (exports, library_exports),
        explicit_ver,
        bindings,
    );
}
pub fn scan_prepare(
    par: &bald_par::Par,
    files: &[FileRef],
    dsos: &[bald_dynamic::SharedObject],
    resolution: &Resolution,
    opts: ScanPrepareOptions<'_>,
) -> Result<ScanPrepare> {
    let ScanPrepareOptions {
        binding,
        memtag,
        diagnostics,
        export_dynamic,
        no_undefined_version,
        dynamic_undefined_weak,
        pie_loader,
        no_dynamic_linker,
        pie,
        script,
        needed,
        notext_weak_words,
        ..
    } = opts;
    let BindingPolicy { shared, dynamic_list, version_script, exclude_libs, excluded_lto_symbols, .. } = binding;
    let lld_exports = binding.lld;
    let mut script_defined: FxHashSet<&[u8]> =
        script.map(|sc| sc.symbols().iter().map(|(name, ..)| *name).collect()).unwrap_or_default();
    for (&id, original) in resolution.rejected_symbols.iter() {
        if original.original.is_none() {
            script_defined.remove(resolution.globals[id.index()].name());
        }
    }
    let (gnu_executable_tls, gnu_weak_executable_tls) =
        bald_layout_gnu_got_exports::tls_binding(files, !lld_exports && !shared, pie_loader || !dsos.is_empty(), pie);
    let list_only_exports = !shared && !export_dynamic && dynamic_list.is_some();
    let has_ifuncs = par.iter(files).any(|obj| obj.symbol_features.has_ifunc());
    let collect_ifuncs = shared
        && !lld_exports
        && has_ifuncs
        && files.first().is_some_and(|file| matches!(file.e_machine, EM_ARM | EM_PPC | EM_SPARCV9));
    let ifunc_exports = bald_par::Mutex::new(Vec::new());
    let record_ifunc = |global: &Global| {
        if let Definition::Section(origin) = global.def
            && files[origin.file.index()].symbols[origin.sym.index()].sym_type() == bald_elf_types::STT_GNU_IFUNC
            && (global.visibility() == 3 || files[origin.file.index()].e_machine == EM_ARM)
        {
            ifunc_exports.with(|exports| exports.push(origin));
        }
    };
    let has_excluded_lto = !excluded_lto_symbols.is_empty();
    let discards = script.filter(|_| lld_exports).and_then(bald_script_claim::Discards::new);
    let discarded = |origin: InputSymbolId| {
        let object = files[origin.file.index()];
        discards.is_some_and(|discards| {
            object.sym_real_section(origin.sym.index()).is_some_and(|section| {
                let header = &object.sections[section.index()];
                discards.contains(object.origin.source(object.name), object.section_name(header), header.sh_flags)
            })
        })
    };
    let mut exports: Vec<GlobalId> = Vec::new();
    let mut dso_name_globals = Vec::new();
    let mut export_node = bald_version_script::ExportNodes::default();
    let mut explicit_ver: FxHashMap<GlobalId, (Vec<u8>, bool)> = FxHashMap::default();
    if shared || export_dynamic || list_only_exports {
        let nonexported_versions = bald_par::Mutex::new(Vec::new());
        let remember_nonexported = |index: usize, global: &Global, parsed: Option<Option<(&[u8], bool)>>| {
            let unversioned_input =
                matches!(global.def, Definition::Section(origin) if !files[origin.file.index()].versioned_globals);
            let excluded = lld_exports
                && matches!(global.def, Definition::Section(origin) if {
                    let obj = &files[origin.file.index()];
                    archive_member_is_excluded(obj.name, obj.origin.archive_name_len(), exclude_libs, true)
                        || has_excluded_lto && excluded_lto_symbols.contains(global.name())
                });
            if !excluded
                && !global.version_alias
                && !unversioned_input
                && (shared || lld_exports)
                && !matches!(global.def, Definition::WeakUndef | Definition::DeferredUndef | Definition::Dynamic { .. })
                && let Some((version, default)) = parsed.unwrap_or_else(|| split_symver(global.name()).1)
            {
                let entry = (GlobalId::from_usize_unchecked(index), (version.to_vec(), default));
                nonexported_versions.with(|versions| versions.push(entry));
            }
        };
        let exported_vis = |id: GlobalId, g: &Global| {
            if g.version_alias {
                return false;
            }
            if list_only_exports
                && !dynamic_list.is_some_and(|list| {
                    list.matches(
                        g.name(),
                        matches!(g.def, Definition::Common { .. } | Definition::DiscardedCommon { .. }) || {
                            g.def
                                .section()
                                .is_some_and(|r| files[r.file.index()].symbols[r.sym.index()].sym_type() == STT_OBJECT)
                        },
                    )
                })
            {
                return false;
            }
            let visible = matches!(g.visibility(), 0 | 3);
            match g.def {
                Definition::Section(r) => {
                    let obj = &files[r.file.index()];
                    if discarded(r) {
                        return false;
                    }
                    if (archive_member_is_excluded(obj.name, obj.origin.archive_name_len(), exclude_libs, lld_exports)
                        || (has_excluded_lto && excluded_lto_symbols.contains(g.name())))
                        && !(lld_exports
                            && resolution.lookup_idx(g.name()).is_some_and(|id| resolution.is_defsym_alias(id)))
                    {
                        return false;
                    }
                    visible
                }
                Definition::Common { .. } | Definition::DiscardedCommon { .. } => visible,
                Definition::LinkerDefined
                    if bald_resolve_types::start_stop_suffix(g.name()).is_some()
                        || ((bald_resolve_types::STANDARD_LINKER_SYMBOLS.contains(&g.name())
                            || !lld_exports && bald_elf_reserved_symbols::gnu_export_bound(g.name()))
                            || !lld_exports && !shared && g.name() == b"__executable_start")
                        || g.name() == b"__global_pointer$"
                        || script_defined.contains(g.name())
                        || (resolution.linker_aliases.iter()).any(|&(alias, _)| alias == g.name()) =>
                {
                    visible
                        || !lld_exports
                            && resolution.start_stop_defined.contains(&id)
                            && !resolution.is_defsym_alias(id)
                }
                Definition::Absolute { .. } => visible,
                Definition::WeakUndef if gnu_weak_executable_tls && g.tls & bald_resolve_types::TLS_REFERENCE != 0 => {
                    visible
                }
                Definition::LinkerDefined | Definition::WeakUndef => false,
                Definition::DeferredUndef | Definition::Dynamic { .. } => false,
            }
        };
        if version_script.is_none() {
            use std::sync::atomic::{AtomicBool, Ordering};
            let has_symver = AtomicBool::new(false);
            let classify = |(gidx, g): (usize, &Global)| {
                if !exported_vis(GlobalId::from_usize_unchecked(gidx), g) {
                    remember_nonexported(gidx, g, None);
                    return None;
                }
                if g.name().contains(&b'@') {
                    has_symver.store(true, Ordering::Relaxed);
                }
                Some(GlobalId::from_usize_unchecked(gidx))
            };
            exports = bald_layout_gnu_got_exports::scan_exports(
                par,
                &resolution.globals,
                classify,
                collect_ifuncs.then_some(&record_ifunc),
            );
            if has_symver.load(Ordering::Relaxed) {
                if lld_exports && !shared {
                    let defaults: FxHashSet<_> = exports
                        .iter()
                        .filter_map(|&id| {
                            let (base, version) = split_symver(resolution.globals[id.index()].name());
                            version.is_some_and(|(_, default)| default).then_some(base)
                        })
                        .collect();
                    exports.retain(|&id| {
                        let (base, version) = split_symver(resolution.globals[id.index()].name());
                        !version.is_some_and(|(_, default)| !default && defaults.contains(base))
                    });
                }
                let versions: Vec<_> = par
                    .iter(&exports)
                    .filter_map(|&gidx| {
                        split_symver(resolution.globals[gidx.index()].name())
                            .1
                            .map(|(version, default)| (gidx, version.to_vec(), default))
                    })
                    .collect();
                explicit_ver.reserve(versions.len());
                for (gidx, version, default) in versions {
                    explicit_ver.insert(gidx, (version, default));
                }
            }
        } else if let Some(vs) = version_script {
            let classify = |(gidx, g): (usize, &Global)| {
                if !exported_vis(GlobalId::from_usize_unchecked(gidx), g) {
                    remember_nonexported(gidx, g, None);
                    return None;
                }
                let unversioned = matches!(g.def, Definition::Section(o) if !files[o.file.index()].versioned_globals);
                let symver = if unversioned { None } else { split_symver(g.name()).1 };
                // Linker-made `__start_`/`__stop_` symbols obey the script
                // too, in both personalities (gold PR 18548): ld.lld 18
                // exports them past `local: *;`.
                let version = if matches!(g.def, Definition::Absolute { version_name: true, .. }) {
                    vs.node_named(g.name()).map(bald_version_script::ExportVersion::Node)
                } else if !lld_exports && symver.is_some() && shared && export_dynamic {
                    Some(bald_version_script::ExportVersion::Base)
                } else if !lld_exports && symver.is_some() && !shared {
                    vs.classify_full(g.name())
                } else if let Some(class) =
                    bald_version_codes::class(opts.parsed_version_classes, files, resolution, gidx, g.name())
                {
                    class
                } else {
                    vs.classify_global::<false>(&resolution.globals, gidx)
                };
                let Some(version) = version else {
                    remember_nonexported(gidx, g, Some(symver));
                    return None;
                };
                // A program can export a weak thread-local symbol that nothing defines, for a library loaded later. Only a
                // definition has one of the script's versions: the loader would look for `x@V1` in that library.
                let version = if matches!(g.def, Definition::WeakUndef) {
                    bald_version_script::ExportVersion::Base
                } else {
                    version
                };
                Some((
                    GlobalId::from_usize_unchecked(gidx),
                    version,
                    symver.map(|(version, default)| (version.to_vec(), default)),
                ))
            };
            let classified = bald_layout_gnu_got_exports::scan_exports(
                par,
                &resolution.globals,
                classify,
                collect_ifuncs.then_some(&record_ifunc),
            );
            exports.reserve(classified.len());
            explicit_ver.reserve(classified.len().min(64));
            for (gidx, version, symver) in classified {
                exports.push(gidx);
                if let bald_version_script::ExportVersion::Node(node) = version {
                    export_node.insert(resolution.globals.len(), gidx.index(), node);
                }
                if let Some(symver) = symver {
                    explicit_ver.insert(gidx, symver);
                }
            }
        }
        explicit_ver.extend(nonexported_versions.into_inner());
    }
    if shared {
        bald_layout_version_checks::undeclared(
            version_script,
            resolution,
            files,
            &explicit_ver,
            (lld_exports, diagnostics),
        )?;
    }
    let hidden_base = bald_layout_version_checks::defaults::hidden_base_versions(&explicit_ver);
    explicit_ver.retain(|_, (version, _)| !version.is_empty());
    if let Some(script) = version_script {
        bald_layout_version_checks::check(
            par,
            script,
            resolution,
            files,
            no_undefined_version,
            &explicit_ver,
            diagnostics,
        )?;
    }
    bald_layout_version_checks::defaults::settle_defaults(
        resolution,
        version_script,
        &export_node,
        &mut explicit_ver,
        hidden_base,
    );
    if !shared
        && !export_dynamic
        && !lld_exports
        && let Some(script) = version_script
    {
        for (index, node) in script.nodes().iter().enumerate() {
            if let Some(id) = node.name().and_then(|name| resolution.lookup_idx(name.as_ref()))
                && matches!(resolution.globals[id.index()].def, Definition::Absolute { version_name: true, .. })
                // A dynamic list naming the node already exported it.
                && export_node.get(id.index()).is_none()
            {
                exports.push(id);
                export_node.insert(resolution.globals.len(), id.index(), index);
            }
        }
    }
    if !shared
        && !pie
        && !lld_exports
        && let Some(id) = resolution.lookup_idx(b"__global_pointer$")
        && files.iter().find(|file| file.e_machine != 0).is_some_and(|file| file.e_machine == bald_elf_types::EM_RISCV)
        && matches!(resolution.globals[id.index()].def, Definition::LinkerDefined)
        && !exports.contains(&id)
    {
        exports.push(id);
    }
    let library_exports = exports.len();
    if !shared && !dsos.is_empty() {
        // An executable exporting everything has a hundred thousand of these.
        let mut seen = vec![false; resolution.globals.len()];
        for id in &exports {
            seen[id.index()] = true;
        }
        let mut consider = |gidx: GlobalId| {
            let gidx = exported_spelling(files, resolution, gidx);
            if std::mem::replace(&mut seen[gidx.index()], true) {
                return;
            }
            let g = &resolution.globals[gidx.index()];
            let visible = matches!(g.visibility(), 0 | 3);
            let exported_vis = match g.def {
                Definition::Section(r) => {
                    let obj = &files[r.file.index()];
                    if discarded(r) {
                        return;
                    }
                    (lld_exports && resolution.is_defsym_alias(gidx)
                        || !archive_member_is_excluded(
                            obj.name,
                            obj.origin.archive_name_len(),
                            exclude_libs,
                            lld_exports,
                        ) && !(has_excluded_lto && excluded_lto_symbols.contains(g.name())))
                        && visible
                }
                Definition::Common { .. } | Definition::DiscardedCommon { .. } => visible,
                Definition::LinkerDefined => {
                    !lld_exports && resolution.start_stop_defined.contains(&gidx) && !resolution.is_defsym_alias(gidx)
                        || visible
                            && (g.name() == b"__global_pointer$"
                                || script_defined.contains(g.name())
                                || resolution.is_defsym_alias(gidx)
                                || resolution.start_stop_defined.contains(&gidx)
                                || ((bald_resolve_types::STANDARD_LINKER_SYMBOLS.contains(&g.name())
                                    || !lld_exports && bald_elf_reserved_symbols::gnu_export_bound(g.name()))
                                    || !lld_exports && !shared && g.name() == b"__executable_start"))
                }
                Definition::Absolute { .. } => visible,
                Definition::WeakUndef => {
                    gnu_weak_executable_tls && g.tls & bald_resolve_types::TLS_REFERENCE != 0 && g.visibility() == 0
                }
                Definition::DeferredUndef | Definition::Dynamic { .. } => false,
            };
            if !exported_vis {
                return;
            }
            if let Some(script) =
                version_script.filter(|_| !(!lld_exports && export_dynamic && split_symver(g.name()).1.is_some()))
            {
                let Some(version) = script.classify_global::<false>(&resolution.globals, gidx.index()) else {
                    return;
                };
                if let bald_version_script::ExportVersion::Node(node) = version {
                    export_node.insert(resolution.globals.len(), gidx.index(), node);
                }
            }
            if let Some((version, default)) = split_symver(g.name()).1 {
                explicit_ver.insert(gidx, (version.to_vec(), default));
            }
            exports.push(gidx);
        };
        let found: Vec<Option<GlobalId>> = if !resolution.dso_name_globals.is_empty() {
            resolution.dso_name_globals.clone()
        } else {
            let lookup = resolution.batch_lookup();
            let script = version_script.filter(|_| lld_exports);
            bald_dynamic::map_export_names(par, (dsos, &needed.libraries), |name| {
                lookup(name).or_else(|| library_names::lookup_declared_version(resolution, name, script?, dsos))
            })
        };
        for gidx in found.iter().copied().flatten() {
            consider(gidx);
        }
        dso_name_globals = found;
    }
    let preempt_exports = binding.may_preempt_any(files);
    let preemptible = if preempt_exports || gnu_executable_tls {
        let classify = |&gidx: &GlobalId| {
            preempt_exports && binding.preemptible_export::<true>(files, resolution, gidx)
                || gnu_executable_tls
                    && matches!(resolution.globals[gidx.index()].def,
                    Definition::Section(r) if files[r.file.index()].symbols[r.sym.index()].sym_type() == bald_elf_types::STT_TLS)
                || gnu_weak_executable_tls
                    && resolution.globals[gidx.index()].is_undefined_weak(resolution.values.get(gidx))
                    && resolution.globals[gidx.index()].tls & bald_resolve_types::TLS_REFERENCE != 0
        };
        let indices: Vec<GlobalId> =
            if bald_performance_policy::symbols::PRODUCTION.parallel_export_filter(exports.len()) {
                par.iter(&exports).copied().filter(classify).collect()
            } else {
                exports.iter().copied().filter(classify).collect()
            };
        GlobalSet::from_indices(indices, resolution.globals.len())
    } else {
        GlobalSet::default()
    };
    let loader_present = shared
        || !dsos.is_empty()
        || pie_loader && (!lld_exports || dynamic_undefined_weak == Some(true))
        || pie && lld_exports && dynamic_undefined_weak == Some(true);
    let loader_weak =
        if !loader_present || no_dynamic_linker && !lld_exports && !shared || dynamic_undefined_weak == Some(false) {
            0
        } else if notext_weak_words || bald_layout_gnu_got_exports::waived::readonly_weak(files, lld_exports, pie) {
            GF_INTERPOSABLE | GF_UNDEFINED_WEAK | GF_NOTEXT_WORD
        } else {
            GF_INTERPOSABLE | GF_UNDEFINED_WEAK
        };
    let machine = files.iter().find(|file| file.e_machine != 0).map(|file| file.e_machine);
    let x86 = matches!(machine, Some(bald_elf_types::EM_386 | bald_elf_types::EM_X86_64));
    let mut gflags = bald_reloc::build_global_flags(
        par,
        files,
        resolution,
        &preemptible,
        loader_weak,
        bald_reloc::imports_ignored_strong(shared, lld_exports, loader_present),
        (
            !lld_exports && !shared && dynamic_undefined_weak != Some(true) && x86,
            !lld_exports && !shared && !pie && machine == Some(bald_elf_types::EM_X86_64),
        ),
    );
    if memtag {
        for (fi, file) in files.iter().enumerate().filter(|(_, file)| file.name_flags.memtag()) {
            bald_aarch64_memtag::for_each_symbol(file, |si| {
                if let Some(local) = si.checked_sub(file.first_global) {
                    let id = resolution.file_globals[fi][local];
                    gflags[id.index()] &= !bald_reloc_scan::GF_RELAXABLE;
                }
            })?;
        }
    }
    bald_layout_gnu_got_exports::waived::mark(
        resolution,
        &mut gflags,
        (files, dsos),
        loader_present && !shared && !lld_exports,
        export_dynamic,
        dynamic_list,
    );
    let has_interposable = gflags.iter().any(|&f| {
        f & bald_reloc_scan::GF_INTERPOSABLE != 0 || !lld_exports && pie && f & bald_reloc_scan::GF_UNDEFINED_WEAK != 0
    });
    // In a position-independent output a weak undefined bound locally is
    // the absolute 0, as unreachable from PC-relative code as an absolute.
    let pic = pie || shared;
    let has_absolute = gflags.chunks(256).any(|chunk| {
        chunk.iter().fold(false, |found, &f| {
            found | bald_reloc_scan::absolute_global(f) | (pic && bald_reloc_scan::local_zero_weak(f))
        })
    });
    Ok(ScanPrepare {
        exports,
        dso_name_globals,
        library_exports,
        export_node,
        explicit_ver,
        preemptible,
        gflags,
        has_interposable,
        has_absolute,
        has_ifuncs,
        ifunc_exports: ifunc_exports.into_inner(),
    })
}
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn scan_pre(
    par: &bald_par::Par,
    files: &[FileRef],
    dsos: &[bald_dynamic::SharedObject],
    resolution: &Resolution,
    placements: &[bald_layout_placement::ScanTargets<'_>],
    sec_flags: &[u64],
    opts: ScanOptions<'_>,
    prepared: Option<ScanPrepare>,
) -> Result<ScanPre> {
    let binding = opts.prepare.binding;
    let (pic, lld) = (opts.pie || binding.shared, binding.lld);
    let ScanPrepare {
        mut exports,
        dso_name_globals,
        mut library_exports,
        mut export_node,
        mut explicit_ver,
        preemptible,
        mut gflags,
        has_interposable,
        has_absolute,
        has_ifuncs,
        ifunc_exports,
    } = match prepared {
        Some(p) => p,
        None => scan_prepare(par, files, dsos, resolution, opts.prepare)?,
    };
    if opts.arch.is_ppc64() {
        bald_reloc_scan_ppc64::record_attributes(par, files, dsos, resolution, &mut gflags, !pic && !lld, !lld);
    }
    if opts.arch == Arch::Ppc32 && !pic && !lld {
        bald_reloc_scan_ppc32::protected::mark(par, dsos, resolution, &mut gflags);
    }
    let eh = bald_reloc_scan::EhInputs::new(files, placements);
    let symbolic_ifuncs = (has_ifuncs && binding.shared && !lld && opts.arch == Arch::X86_64)
        .then(|| ifunc_binding::local_ifuncs(files, resolution, binding, &preemptible, &[]));
    let tls_ie = (opts.tls_ie_layout && !binding.shared && (opts.arch.is_aarch64() || opts.arch.is_loongarch()))
        .then(|| {
            bald_tls_ie_bounds::prepare(files, resolution, opts.arch, |id| gflags[id.index()] & GF_INTERPOSABLE == 0)
        })
        .flatten();
    let gnu_got_exports =
        bald_layout_gnu_got_exports::objects::candidates(files, resolution, &exports, opts.arch, !pic && !lld);
    let scan_context = ScanContext {
        tls_ie: tls_ie.as_ref().map(|(targets, limit)| (targets, *limit)),
        memtag: opts.prepare.memtag,
        diagnostics: opts.prepare.diagnostics,
        arch: opts.arch,
        lld,
        no_dynamic_linker: opts.prepare.no_dynamic_linker,
        inputs: ScanInputs {
            files,
            ifunc_dsos: ((opts.arch.is_riscv() || opts.arch == Arch::Ppc32 && !pic && lld)
                && dsos.iter().any(|dso| dso.has_ifunc_definitions))
            .then_some(dsos),
            common: ScanCommonInputs {
                gnu_hidden_calls: opts.emit_symtab && !lld && opts.pie && !binding.shared,
                defer_global_got: true,
                scripted: opts.prepare.script.is_some(),
                eh: Some(&eh),
                report_errors: opts.prepare.diagnostics.filter(|_| opts.noinhibit_exec),
                all_errors: false,
                resolution,
                section_flags: sec_flags,
                global_flags: &gflags,
                gnu_got_exports: gnu_got_exports.as_ref(),
                preemptible: &preemptible,
                shared: binding.shared,
                pic,
                has_ifuncs,
                has_interposable,
                lld,
                no_copy_reloc: opts.no_copy_reloc,
                notext_words: opts.notext_words,
                notext_protected: opts.notext_protected,
            },
        },
        x86: X86ScanOptions {
            symbolic_ifuncs: symbolic_ifuncs.as_ref(),
            files,
            has_interposable,
            publish_weak: opts.prepare.dynamic_undefined_weak == Some(true),
            has_absolute,
            pie: pic,
            no_reloc_overflow: opts.x86_no_reloc_overflow,
            relax: opts.x86_relax,
            far_got: opts.x86_far_got,
            initial_exec: None,
            keep_slots: !opts.x86_relax || !pic || opts.x86_far_got.is_some(),
        },
        arm: opts.arm,
    };
    let noload = opts.prepare.script.filter(|script| bald_layout_script_flags::has_noload(script));
    let warnings = refused::Warnings::default();
    let scanned = par_collect_ok(
        par,
        par.iter(files).enumerate().map_par(|par, (file_idx, obj)| {
            let mut result = warnings.scan(par, &scan_context, file_idx, obj, placements[file_idx])?;
            if !result.absolute_sites.is_empty()
                && (noload.is_some()
                    || obj
                        .sections
                        .iter()
                        .enumerate()
                        .any(|(index, section)| section.sh_type == SHT_NOBITS && !obj.relas.get(index).is_empty()))
            {
                bald_layout_dyn_scan_noload::filter_sites(
                    &mut result,
                    noload,
                    files,
                    resolution,
                    (&gflags, &ifunc_exports),
                    FileId::from_usize_unchecked(file_idx),
                    (opts.arch, opts.pack_relative_relocs),
                )?;
            }
            Ok(result)
        }),
    );
    warnings.report(scan_context.diagnostics);
    let mut per_file_got: Vec<ScanResult> =
        scanned.map_err(|error| refused::all(par, &scan_context, placements, opts.gold, error))?;
    if !lld && opts.arch == Arch::X86 {
        bald_reloc_scan_i386::tls_models::merge(par, &scan_context, placements, &mut per_file_got)?;
    } else if !lld && opts.arch.is_aarch64() && binding.shared {
        bald_reloc_scan_aarch64::tls_models::merge(par, &scan_context, placements, &mut per_file_got)?;
    } else if !lld && opts.arch == Arch::X86_64 && binding.shared {
        bald_reloc_scan_x86_64::tls_models::merge(par, &scan_context, placements, &mut per_file_got)?;
    } else if !lld && opts.arch.is_loongarch() && binding.shared {
        bald_reloc_scan_loongarch64::tls_models::merge(&scan_context, placements, &mut per_file_got)?;
    }
    if has_ifuncs && binding.shared && !lld {
        let local = ifunc_binding::local_ifuncs(files, resolution, binding, &preemptible, &per_file_got);
        if !local.is_empty() {
            let indices = preemptible.iter().filter(|id| !local.contains(id)).collect();
            for &id in &local {
                gflags[id.index()] = (gflags[id.index()] & !GF_INTERPOSABLE)
                    | if matches!(opts.arch, Arch::X86 | Arch::X86_64 | Arch::X32 | Arch::Ppc64 | Arch::Ppc64Be)
                        || opts.arch.is_riscv()
                    {
                        GF_INTERPOSABLE
                    } else {
                        0
                    }
                    | bald_reloc_scan::GF_IFUNC
                    | bald_reloc_scan::GF_RELAXABLE;
            }
            let mut rescanned = scan_pre(
                par,
                files,
                dsos,
                resolution,
                placements,
                sec_flags,
                opts,
                Some(ScanPrepare {
                    exports,
                    dso_name_globals,
                    library_exports,
                    export_node,
                    explicit_ver,
                    preemptible: GlobalSet::from_indices(indices, resolution.globals.len()),
                    gflags,
                    has_interposable,
                    has_absolute,
                    has_ifuncs,
                    ifunc_exports,
                }),
            )?;
            if opts.arch == Arch::Ppc64V1 {
                ifunc_binding::retain_calls(&per_file_got, &mut rescanned.per_file_got, &local);
            }
            return Ok(rescanned);
        }
    }
    if bald_layout_gnu_got_exports::enabled(
        opts.arch,
        binding.shared || opts.prepare.export_dynamic || lld,
        opts.prepare.pie_loader || !dsos.is_empty(),
    ) {
        bald_layout_gnu_got_exports::append(
            (opts.arch, files),
            resolution,
            &per_file_got,
            binding.version_script,
            binding.exclude_libs,
            binding.excluded_lto_symbols,
            (&mut exports, &mut library_exports, &mut export_node, &mut explicit_ver),
        );
    }
    let direct_sites = (opts.noinhibit_exec && lld)
        .then(|| bald_reloc_recovery::capture(par, &scan_context, dsos, &per_file_got, placements, scan_file))
        .transpose()?
        .flatten();
    Ok(ScanPre {
        direct_sites,
        exports,
        dso_name_globals,
        library_exports,
        export_node,
        explicit_ver,
        preemptible,
        global_flags: gflags,
        per_file_got,
        ifunc_exports,
    })
}
