use anyhow::Result;
use bald_got_types::GotTable;
use bald_input_types::{FileId, FileRef, GlobalId, SectionFold, SectionRelocationId};
use bald_iplt_table::IpltTable;
use bald_layout_dyn_scan::{ScanOptions, ScanPre, scan_pre};
use bald_layout_dyn_select::{ImportFlags, RefFlags};
use bald_layout_import_flags::{dense_imports, sparse_imports};
use bald_layout_placement::{Placement, ScanTargets};
use bald_layout_script_types::OutSecs;
use bald_layout_types::GlobalSet;
use bald_resolve_types::{Definition, Resolution};
use rustc_hash::FxHashMap;
pub struct DynamicInputs {
    pub gnu_hidden_calls: Option<bald_layout_types::HiddenCalls>,
    pub direct_sites: Option<Box<bald_reloc_recovery_records::DirectSites>>,
    pub exports: Vec<GlobalId>,
    pub dso_name_globals: Vec<Option<GlobalId>>,
    pub library_exports: usize,
    pub export_node: bald_version_script::ExportNodes,
    pub explicit_ver: FxHashMap<GlobalId, (Vec<u8>, bool)>,
    pub preemptible: GlobalSet,
    pub global_flags: Vec<u8>,
    pub got: GotTable,
    pub gnu_relaxed_got: Option<Box<Vec<GlobalId>>>,
    pub iplt: IpltTable,
    pub import_flags: ImportFlags,
    pub import_order: Vec<GlobalId>,
    pub naked_dynamic_imports: Vec<GlobalId>,
    pub abs64_sites: Vec<Vec<SectionRelocationId>>,
    pub auth_data_sites: Option<Box<bald_layout_types::AuthDataSites>>,
    pub has_pc_relative_imports: bool,
    pub notoc_plt: bool,
    pub toc_base: bool,
}
#[expect(clippy::too_many_arguments, reason = "collect's arguments and the Par it runs with")]
pub fn collect(
    par: &bald_par::Par,
    files: &[FileRef],
    dsos: &[bald_dynamic::SharedObject],
    resolution: &Resolution,
    outsecs: &OutSecs,
    (placements, folds): (&[&mut [Placement]], &[SectionFold]),
    scan_options: ScanOptions<'_>,
    pre: Option<ScanPre>,
) -> Result<DynamicInputs> {
    let pre = match pre {
        Some(pre) => pre,
        None => {
            let views: Vec<_> = placements.iter().map(|p| ScanTargets::new(p)).collect();
            let flags: Vec<u64> = outsecs.secs.iter().map(|section| section.flags).collect();
            scan_pre(par, files, dsos, resolution, &views, &flags, scan_options, None)?
        }
    };
    let ScanPre {
        direct_sites,
        exports,
        dso_name_globals,
        library_exports,
        export_node,
        explicit_ver,
        preemptible,
        mut global_flags,
        mut per_file_got,
        ifunc_exports,
    } = pre;
    let mut got = GotTable::new(scan_options.arch);
    got.no_relaxable_addresses = true;
    let (lld, shared) = (scan_options.prepare.binding.lld, scan_options.prepare.binding.shared);
    let arch = scan_options.arch;
    let reserved = match () {
        _ if !lld && arch.is_arm() => 3,
        _ if !lld && arch.is_loongarch() => 1,
        _ if lld && arch.is_aarch64() => 0,
        // `_DYNAMIC`, which uClibc-ng's loader reads to find itself.
        _ if arch == bald_elf_types::Arch::M68k => 1,
        _ => arch.got_reserved(),
    };
    got.size = reserved * got.word;
    let mut iplt = IpltTable::default();
    let mut ifunc_places = FxHashMap::default();
    let mut direct_ifuncs = rustc_hash::FxHashSet::default();
    let pic = scan_options.pie || shared;
    // In PIC output a PC-relative address makes the `.iplt` stub the IFUNC's
    // only address: GOT slots and data words share it (GNU ld gives them the
    // resolver's answer, so `&f` compared unequal).
    let gnu_canonical = !lld
        && (arch == bald_elf_types::Arch::Ppc64V1
            || arch.is_riscv()
            || arch.is_aarch64()
            || pic
                && (arch.is_x86_64()
                    || arch.is_arm()
                    || arch.is_ppc64()
                    || matches!(arch, bald_elf_types::Arch::Ppc32 | bald_elf_types::Arch::Sparc64)));
    // ELFv1 direct references keep descriptors; data-only words retain resolver values.
    let descriptor_direct = !pic && scan_options.arch == bald_elf_types::Arch::Ppc64V1;
    let separate_direct = !pic && (!lld && scan_options.arch.is_x86_64() || descriptor_direct);
    let has_ifuncs = files.iter().any(|file| file.symbol_features.has_ifunc());
    let origins = bald_layout_ifunc_aliases::origins::Origins::new(resolution, has_ifuncs);
    let mut largest_got: &[bald_got_key::GotEntry] = &[];
    let mut largest_deferred = false;
    for scan in &per_file_got {
        if scan.got.len() > largest_got.len() {
            largest_got = &scan.got;
            largest_deferred = scan.deferred_global_addresses;
        }
        if let Some(targets) = &scan.canonical_ifuncs {
            if gnu_canonical && iplt.canonical.is_empty() {
                iplt.canonical.reserve(targets.len());
            }
            if separate_direct && direct_ifuncs.is_empty() {
                direct_ifuncs.reserve(targets.len());
            }
            for &target in targets.iter() {
                if separate_direct {
                    direct_ifuncs.insert(target);
                }
                if descriptor_direct {
                    continue;
                }
                if !lld {
                    if gnu_canonical {
                        iplt.canonical.insert(target);
                    }
                    continue;
                }
                iplt.canonical.insert(target);
                if let bald_got_key::GotTarget::Global(global) = target {
                    global_flags[global.index()] &= !bald_reloc_scan::GF_IFUNC;
                }
            }
        }
        if !scan.ifunc_targets.is_empty()
            && !origins.add_targets(&mut iplt, &mut ifunc_places, files, &scan.ifunc_targets, lld)
        {
            return Err(bald_error::unsupported("too many IPLT slots"));
        }
    }
    bald_layout_ifunc_aliases::exported::mark_words(files, &origins, &ifunc_exports, &mut iplt);
    if largest_got.len() >= 64 {
        if largest_deferred {
            got.reserve_deferred_global_addresses(largest_got, resolution.globals.len());
        } else {
            let total = per_file_got.iter().map(|scan| scan.got.len()).sum();
            got.reserve_total(largest_got, resolution.globals.len(), total);
        }
    }
    let (mut import_flags, mut import_order) =
        dense_imports(par, &per_file_got, resolution.globals.len()).unwrap_or_else(|| sparse_imports(&per_file_got));
    // For dense imports, sort by a flat table instead of probing a hash
    // map on every comparison. File ranks compact the first appearances
    // used by the sparse path, preserving their order and absent sentinel.
    // Explicit lld insertion ranks still take precedence.
    let file_ranks;
    let symbol_order = if lld
        && resolution.lld_symbol_ranks.is_empty()
        && import_order.len() >= 16_384
        && import_order.len() >= resolution.globals.len().div_ceil(4)
    {
        file_ranks = bald_layout_import_flags::order::file_ranks(par, resolution);
        Some(bald_layout_import_flags::order::Ranks::Full(&file_ranks))
    } else {
        bald_layout_import_flags::order::ranks(
            par,
            resolution,
            lld,
            import_order.len(),
            &per_file_got,
            import_order.iter().copied().chain(iplt.keys.iter().filter_map(|target| match target {
                bald_got_key::GotTarget::Global(id) => Some(*id),
                bald_got_key::GotTarget::Local(..) => None,
            })),
        )
    };
    if let Some(ranks) = &symbol_order {
        par.sort_by_key(&mut import_order[..], |id| ranks.get(*id)); // stable
    } else if shared && (scan_options.arch.is_aarch64() || scan_options.arch.is_riscv()) {
        bald_layout_import_flags::order::gnu_ifuncs_last(files, resolution, &mut import_order);
    }
    if lld && resolution.lld_symbol_ranks.is_empty() {
        bald_layout_import_flags::order::imported_ifuncs_last(par, dsos, resolution, &mut import_order);
    }
    let mut abs64_sites = Vec::with_capacity(files.len());
    let mut auth_data_sites: Option<Box<bald_layout_types::AuthDataSites>> = None;
    let mut has_pc_relative_imports = false;
    let mut notoc_plt = false;
    let mut toc_base = false;
    let (mut relaxed_imports, mut gnu_hidden_calls) = (Vec::new(), None::<bald_layout_types::HiddenCalls>);
    let folded = bald_folded_sections::FoldedSections::new(folds, files.iter().map(|object| object.sections.len()));
    let excluded = files.iter().any(|file| file.section_features.has_excluded(lld));
    if let Some(ranks) = &symbol_order {
        bald_layout_import_flags::order::iplt(&mut iplt, ranks);
    }
    if lld {
        bald_layout_ifunc_aliases::lld::unify(resolution, &origins, &mut iplt);
    }
    if arch.is_x86_64() && (lld || !shared) && !iplt.canonical.is_empty() {
        // LLD gives each name a stub of its own, so that `&f != &alias`.
        let mut canonical = std::mem::take(&mut iplt.canonical);
        let mut places = Vec::new();
        if lld || !dsos.is_empty() {
            places = bald_layout_ifunc_aliases::sorted_places(&iplt, (files, &origins), &canonical);
        }
        if lld && bald_layout_ifunc_aliases::lld::share_places(files, &origins, &mut iplt, &places) {
            places = bald_layout_ifunc_aliases::sorted_places(&iplt, (files, &origins), &canonical);
        }
        if !shared {
            // The loader resolves the names that a shared library exports.
            if !dsos.is_empty() {
                bald_layout_ifunc_aliases::add_unused_names(
                    &mut iplt,
                    (files, resolution, &origins),
                    &places,
                    &mut canonical,
                );
            }
            share_marked_stubs(&iplt, &per_file_got, &mut canonical);
            bald_layout_ifunc_aliases::make_ordinary(&canonical, &mut global_flags);
        }
        iplt.canonical = canonical;
    }
    if !iplt.canonical.is_empty() {
        bald_layout_ifunc_aliases::canonicalize(files, resolution, &mut iplt, &mut global_flags, lld);
        if !lld && arch != bald_elf_types::Arch::Ppc64V1 {
            // The export and the words follow a stub that code names.
            let IpltTable { canonical, resolver_words, .. } = &mut iplt;
            resolver_words.retain(|target| !canonical.contains(target));
        }
    }
    if separate_direct {
        if !descriptor_direct && !direct_ifuncs.is_empty() {
            let places = bald_layout_ifunc_aliases::sorted_places(&iplt, (files, &origins), &direct_ifuncs);
            bald_layout_ifunc_aliases::add_unused_names(
                &mut iplt,
                (files, resolution, &origins),
                &places,
                &mut direct_ifuncs,
            );
            share_marked_stubs(&iplt, &per_file_got, &mut direct_ifuncs);
        }
        bald_layout_ifunc_aliases::retain_direct(&mut iplt, direct_ifuncs);
    }
    let tls_offset_words = lld && outsecs.secs.iter().any(|section| section.flags & bald_elf_types::SHF_TLS != 0);
    // Most files name no TLS target: they skip rereading their words.
    let tls_globals =
        tls_offset_words.then(|| bald_reloc_recovery::tls::tls_globals(par, files, resolution, &global_flags));
    let filtered: Vec<Result<()>> = {
        use rayon::prelude::*;
        (par.iter_mut(&mut per_file_got).enumerate())
            .map(|(file, scan)| {
                crate::eligibility::retain_local_targets(
                    files[file],
                    placements[file],
                    FileId::from_usize_unchecked(file),
                    &folded,
                    &mut scan.absolute_sites,
                )?;
                if excluded && !scan.absolute_sites.is_empty() {
                    bald_reloc_recovery::excluded::retain(
                        files,
                        placements,
                        FileId::from_usize_unchecked(file),
                        resolution,
                        lld,
                        &mut scan.absolute_sites,
                    )?;
                }
                if let Some(tls_globals) = &tls_globals
                    && !scan.has_auth_data
                    && !scan.absolute_sites.is_empty()
                    && !bald_reloc_recovery::tls::keeps_all(files, resolution, tls_globals, file)
                {
                    bald_reloc_recovery::tls::retain(files, resolution, &global_flags, file, &mut scan.absolute_sites);
                }
                Ok(())
            })
            .collect()
    };
    // Plain global-address demands from every file merge on all workers.
    let merged_got = !per_file_got.iter().any(|scan| scan.deferred_global_addresses) && {
        let tables: Vec<&[bald_got_key::GotEntry]> = per_file_got.iter().map(|scan| scan.got.as_slice()).collect();
        bald_layout_ifunc_aliases::got::merge_all_global_addresses(par, &mut got, &tables, &global_flags)
    };
    let mut gnu_relaxed_got: Option<Box<Vec<GlobalId>>> = None;
    let mut narrow_got = false;
    for ((file, mut scan), filtered) in per_file_got.into_iter().enumerate().zip(filtered) {
        narrow_got |= scan.narrow_got;
        got.no_relaxable_addresses &= !scan.relaxable_got;
        filtered?;
        if scan.has_auth_data {
            let mut authenticated = Vec::new();
            let obj = &files[file];
            scan.absolute_sites.retain(|site| {
                let auth = obj.relas_for(site.section().index()).unwrap().at(site.relocation().index()).rtype()
                    == bald_aarch64_pauth::R_AARCH64_AUTH_ABS64;
                if auth {
                    authenticated.push(*site);
                }
                !auth
            });
            auth_data_sites
                .get_or_insert_with(Default::default)
                .push((bald_input_types::FileId::from_usize_unchecked(file), authenticated));
        }
        relaxed_imports.extend(scan.relaxed_imports);
        if let Some(targets) = scan.gnu_relaxed_got {
            gnu_relaxed_got.get_or_insert_with(Default::default).extend(*targets);
        }
        if let Some(calls) = scan.gnu_hidden_calls {
            gnu_hidden_calls.get_or_insert_default().push(*calls);
        }
        if tls_offset_words && scan.has_auth_data && !scan.absolute_sites.is_empty() {
            bald_reloc_recovery::tls::retain(files, resolution, &global_flags, file, &mut scan.absolute_sites);
        }
        abs64_sites.push(scan.absolute_sites);
        has_pc_relative_imports |= scan.has_pc_relative_imports;
        notoc_plt |= scan.notoc_plt;
        toc_base |= scan.toc_base;
        if merged_got {
            continue;
        }
        bald_layout_ifunc_aliases::got::merge(
            &mut got,
            &scan.got,
            scan.deferred_global_addresses,
            (files, resolution, &global_flags, &iplt),
            (scan_options.arch, lld, pic, gnu_canonical || separate_direct || lld, has_ifuncs),
            |id| import_flags.contains_key(&id) && import_flags[&id].got(),
        )?;
    }
    got.short_reach = narrow_got;
    if scan_options.arch == bald_elf_types::Arch::M68k && narrow_got {
        bald_reloc_scan_m68k::arrange_got(files, resolution, &mut got, |file, section| {
            placements[file][section]
                .out_sec
                .output_section()
                .is_some_and(|output| outsecs.secs[output].flags & bald_elf_types::SHF_ALLOC != 0)
        })?;
    }
    let mut naked_dynamic_imports: Vec<GlobalId> = match scan_options.prepare.gc_sections {
        true => {
            let mut seen = rustc_hash::FxHashSet::default();
            (relaxed_imports.iter().copied())
                .filter(|gidx| !import_flags.contains_key(gidx) && seen.insert(*gidx))
                .collect()
        }
        false => (resolution.strong_dynamic_references.iter())
            .copied()
            .filter(|gidx| !import_flags.contains_key(gidx))
            .collect(),
    };
    if lld && !scan_options.prepare.gc_sections && (shared || !dsos.is_empty()) {
        let mut weak = resolution
            .undefined
            .iter()
            .copied()
            .filter(|id| {
                let global = &resolution.globals[id.index()];
                !global.version_alias
                    && global.visibility() == 0
                    && !resolution.rejected_symbols.get(id).is_some_and(|original| original.original.is_none())
                    && matches!(
                        global.def,
                        Definition::WeakUndef | Definition::DeferredUndef | Definition::Dynamic { weak: true, .. }
                    )
            })
            .peekable();
        if weak.peek().is_some() {
            let mut seen: rustc_hash::FxHashSet<_> = naked_dynamic_imports.iter().copied().collect();
            naked_dynamic_imports.extend(weak.filter(|id| !import_flags.contains_key(id) && seen.insert(*id)));
        }
    }
    if scan_options.prepare.gc_sections && !lld {
        let mut seen: rustc_hash::FxHashSet<_> = naked_dynamic_imports.iter().copied().collect();
        naked_dynamic_imports.extend(resolution.strong_dynamic_references.iter().copied().filter(|id| {
            let global = &resolution.globals[id.index()];
            global.strong_ref() == Some(bald_resolve_types::StrongReference::Forced)
                && matches!(global.def, Definition::Dynamic { source, .. } if source.dso().is_some())
                && !import_flags.contains_key(id)
                && seen.insert(*id)
        }));
    }
    if scan_options.prepare.gc_sections {
        // A kept non-allocated section's relocation is a use too (GNU ld
        // marks every symbol its kept sections name): the import stays.
        let mut seen: rustc_hash::FxHashSet<_> = naked_dynamic_imports.iter().copied().collect();
        let candidates: Vec<GlobalId> = (resolution.strong_dynamic_references.iter().copied())
            .filter(|id| !import_flags.contains_key(id) && seen.insert(*id))
            .collect();
        // Only a link with non-allocated inputs (debug information or
        // retained metadata) can name them there.
        let nonalloc = (outsecs.secs.iter()).any(|section| {
            section.flags & bald_elf_types::SHF_ALLOC == 0
                && !matches!(section.name.as_ref(), b".comment" | b".symtab" | b".strtab" | b".shstrtab")
        });
        if nonalloc && !candidates.is_empty() {
            let kept = crate::nonalloc::referenced(par, files, resolution, placements, &candidates, !lld);
            naked_dynamic_imports.extend(kept);
        }
    }
    if !resolution.defsym_aliases.is_empty() {
        naked_dynamic_imports.retain(|id| {
            matches!(resolution.globals[id.index()].def, Definition::Dynamic { .. } | Definition::WeakUndef)
        });
    }
    let x86 = scan_options.arch.is_x86_family();
    if x86 && !lld && scan_options.prepare.dynamic_undefined_weak == Some(true) {
        for id in relaxed_imports {
            if global_flags[id.index()] & bald_reloc_scan::GF_UNDEFINED_WEAK != 0
                && resolution.globals[id.index()].strong_reference().is_none()
                && !import_flags.contains_key(&id)
            {
                let flags = RefFlags(RefFlags::ABS_REF);
                match &mut import_flags {
                    bald_layout_dyn_select::ImportFlags::Sparse(table) => {
                        table.insert(id, flags);
                    }
                    bald_layout_dyn_select::ImportFlags::Dense(table) => table[id.index()] = flags,
                }
                import_order.push(id);
            }
        }
    }
    let ppc32 = scan_options.arch == bald_elf_types::Arch::Ppc32;
    let data_zero = !scan_options.pie || scan_options.arch == bald_elf_types::Arch::Sparc64;
    if !shared && !lld && (x86 || data_zero && !scan_options.arch.is_ppc64()) {
        bald_layout_dyn_weak::direct_zero(
            &mut import_order,
            &import_flags,
            &mut global_flags,
            scan_options.pie || !x86,
            x86 && scan_options.prepare.dynamic_undefined_weak == Some(true),
            !ppc32,
        );
    }
    if scan_options.arch == bald_elf_types::Arch::Ppc32 && !lld {
        got.arrange_ppc32();
    }
    Ok(DynamicInputs {
        gnu_hidden_calls,
        direct_sites,
        exports,
        dso_name_globals,
        library_exports,
        export_node,
        explicit_ver,
        preemptible,
        global_flags,
        got,
        gnu_relaxed_got,
        iplt,
        import_flags,
        import_order,
        naked_dynamic_imports,
        abs64_sites,
        auth_data_sites,
        has_pc_relative_imports,
        notoc_plt,
        toc_base,
    })
}

/// If a stub is the address of one name of an IFUNC, it is the address of all names that the files use.
fn share_marked_stubs(
    iplt: &IpltTable,
    per_file: &[bald_reloc_scan::ScanResult],
    canonical: &mut rustc_hash::FxHashSet<bald_got_key::GotTarget>,
) {
    if iplt.slots.len() == iplt.keys.len() {
        return;
    }
    let mut stubs = vec![false; iplt.keys.len()];
    for scan in per_file {
        if let Some(targets) = &scan.canonical_ifuncs {
            bald_layout_ifunc_aliases::mark_stubs(iplt, targets, &mut stubs);
        }
    }
    for scan in per_file {
        bald_layout_ifunc_aliases::share_stubs(iplt, &scan.ifunc_targets, &stubs, canonical);
    }
}
