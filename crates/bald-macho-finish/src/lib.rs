use anyhow::Result;
use bald_macho_core::Imports;
use bald_macho_dylib::MachoDylib;
use bald_macho_exports::{ExportInputs, Exports, collect as collect_exports};
use bald_macho_finish_dyld::{DyldContext, DyldFixups, DyldImage, DyldInput, DyldMode, plan as plan_dyld};
use bald_macho_finish_emit::{EmitConfig, EmitContext, EmitImage, EmitInput, EmitOutput, EmitSymbols, emit};
use bald_macho_finish_relocate::{RelocateInput, UnwindInput, relocate, write_unwind};
use bald_macho_ids::{DylibOrdinal, OutputSectionId, PersonalityId, TlvpSlotId};
use bald_macho_link_synthetics::common::Symbol as CommonSymbol;
use bald_macho_names::{NameId, NameTable, SymbolKey};
use rustc_hash::{FxHashMap, FxHashSet};

pub struct FinishInput<'a> {
    pub context: FinishContext<'a>,
    pub config: EmitConfig,
    pub fixups: FinishFixups,
    pub image: EmitImage,
}

pub struct FinishContext<'a> {
    pub replan: Option<&'a bald_relink_reuse::Session>,
    pub early_output: Option<&'a std::fs::File>,
    pub phase: &'a mut dyn FnMut(&str),
    pub link: EmitContext<'a>,
    pub dynamic: FinishDynamic<'a>,
    pub folds: &'a bald_macho_atoms::Folds,
    pub optimize_hints: bool,
    pub demangle: bool,
}

pub struct FinishDynamic<'a> {
    pub native_weak_overrides: &'a FxHashSet<&'a [u8]>,
    pub loader_weak_exports: &'a [Vec<u8>],
    pub import_ordinal: &'a FxHashMap<NameId, DylibOrdinal>,
    pub imported_weak_defs: &'a FxHashSet<NameId>,
    pub weak_imports: &'a FxHashSet<NameId>,
    pub local_got_names: &'a [NameId],
    pub tlvp_names: &'a [NameId],
    pub pers_idx: &'a FxHashMap<SymbolKey, PersonalityId>,
    pub stub_names: &'a [NameId],
    pub got_names: &'a [NameId],
    /// Exported weak definitions dyld may coalesce; see
    /// `bald_macho_exports::weak_definitions`.
    pub weak_defs: &'a FxHashSet<NameId>,
    /// Those of `weak_defs` that are a flat-namespace dylib's strong
    /// exports, bound by flat lookup rather than weak-bound.
    pub interposable: &'a FxHashSet<NameId>,
    /// Imports the export trie re-exports from their dylibs.
    pub reexports: &'a [(NameId, NameId)],
    /// Positive load-command ordinals preserved when imports use flat lookup.
    pub reexport_ordinals: Option<&'a FxHashMap<NameId, DylibOrdinal>>,
}

pub struct FinishFixups {
    pub arm64e: bool,
    pub data_fileoff: u64,
    pub imports: Imports,
    pub common_syms: Vec<CommonSymbol>,
    pub local_got_rebases: Vec<u64>,
    pub tlvp_rebases: Vec<(u64, u64)>,
    pub tlvp_imports: Vec<(TlvpSlotId, NameId)>,
    pub tlvp_sec: Option<OutputSectionId>,
    pub unwind_sec: Option<OutputSectionId>,
    pub stubs_sec: Option<OutputSectionId>,
    pub got_sec: Option<OutputSectionId>,
    pub got_addr: u64,
    pub tlvp_addr: u64,
    pub thunks: bald_macho_thunks::BranchThunks,
}

/// Resolve weakness before flat lookup replaces the chosen provider's ordinal.
pub fn imported_weak_definitions(
    dylibs: &[MachoDylib],
    names: &NameTable<'_>,
    import_ordinal: &FxHashMap<NameId, DylibOrdinal>,
    loader_weak_exports: &[Vec<u8>],
) -> FxHashSet<NameId> {
    let mut imported_weak_defs: FxHashSet<NameId> = dylibs
        .iter()
        .enumerate()
        .flat_map(|(index, dylib)| {
            dylib.weak_exports.iter().filter_map(move |symbol| {
                let name = names.find(symbol)?;
                let ordinal = import_ordinal.get(&name)?;
                (ordinal.raw() == index as i64 + 1).then_some(name)
            })
        })
        .collect();
    imported_weak_defs.extend(loader_weak_exports.iter().filter_map(|symbol| {
        let name = names.find(symbol)?;
        (import_ordinal
            .get(&name)
            .is_some_and(|ordinal| ordinal.raw() == i64::from(bald_macho_types::BIND_SPECIAL_DYLIB_MAIN_EXECUTABLE)))
        .then_some(name)
    }));
    imported_weak_defs
}

pub fn finish(par: &bald_par::Par, input: FinishInput<'_>) -> Result<EmitOutput> {
    let FinishInput { context, config, fixups, mut image } = input;
    let FinishContext { link, dynamic, replan, early_output, phase, folds, optimize_hints, demangle } = context;
    let base = link.options.commands.header.base_for(config.mode, config.arch);

    let dylib_weak_exports: FxHashSet<&[u8]> = link
        .dylibs
        .iter()
        .flat_map(|dylib| dylib.weak_exports.iter().map(Vec::as_slice))
        .chain(dynamic.loader_weak_exports.iter().map(Vec::as_slice))
        .chain(dynamic.native_weak_overrides.iter().copied())
        .collect();
    let imported_weak_defs = dynamic.imported_weak_defs;
    // Addresses are final, so the exports are known now. Their trie is
    // mostly serial work, so it is encoded on its own thread while the
    // image is relocated and the other dyld blobs are built.
    let Exports { strong_overrides, mut exports, mut weak_exports } = collect_exports(
        par,
        &ExportInputs {
            objects: link.objects,
            placements: link.placements,
            sections: &image.sections,
            globals: link.globals,
            hidden_weak: link.hidden_weak,
            object_names: link.object_names,
            common_symbols: &fixups.common_syms,
            names: link.names,
            aliases: link.options.symbols.aliases,
            exported: link.options.symbols.exported,
            unexported: link.options.symbols.unexported,
            dylib_weak_exports: &dylib_weak_exports,
            mode: config.mode,
            base,
        },
    );
    // A re-export names its dylib by ordinal, and is weak if the dylib's
    // definition is, which makes the image MH_WEAK_DEFINES, as in ld64.
    let reexport_tlv: FxHashSet<&[u8]> = if dynamic.reexports.is_empty() {
        FxHashSet::default()
    } else {
        link.dylibs.iter().flat_map(|d| d.thread_local_exports.iter().map(Vec::as_slice)).collect()
    };
    let reexport_ordinals = dynamic.reexport_ordinals.unwrap_or(dynamic.import_ordinal);
    for &(name, target) in dynamic.reexports {
        let Some(ordinal) = reexport_ordinals.get(&target) else {
            continue;
        };
        let bytes = &link.names[name];
        let weak = imported_weak_defs.contains(&target);
        weak_exports |= weak;
        exports.push(bald_macho_dyld::Export {
            name: bytes,
            addr: ordinal.raw() as u64,
            weak,
            kind: if reexport_tlv.contains(&link.names[target]) {
                bald_macho_dyld::ExportKind::ThreadLocal
            } else {
                bald_macho_dyld::ExportKind::Regular
            },
            reexport: Some(if name == target { b"" } else { &link.names[target] }),
        });
    }
    // A pool job, not a stage thread: the encoder's parallel calls would
    // otherwise start Rayon's global pool, a thread per CPU.
    let mut export = None;
    let dyld = par.in_place_scope(|par, scope| {
        let export = &mut export;
        scope.spawn(move |par, _| *export = Some(bald_macho_dyld::encode_exports_reusing(par, exports, replan)));
        (|| -> Result<_> {
            // Planning the dyld blobs reads only the layout, so it runs while
            // the image is relocated and its unwind info written; only the
            // chained fixups wait for the relocated image.
            let (written, plan) = par.join(
                |par| -> Result<()> {
                    relocate(
                        par,
                        RelocateInput {
                            output: &mut image.output,
                            sections: &image.sections,
                            placements: link.placements,
                            objects: link.objects,
                            folds,
                            object_names: link.object_names,
                            globals: link.globals,
                            imports: &fixups.imports,
                            arch: config.arch,
                            optimize_hints,
                            demangle,
                            weak_defs: dynamic.weak_defs,
                            rebased_got: &fixups.local_got_rebases,
                            thunks: &fixups.thunks,
                        },
                    )?;
                    write_unwind(
                        par,
                        UnwindInput {
                            arch: config.arch,
                            output: &mut image.output,
                            sections: &image.sections,
                            placements: link.placements,
                            objects: link.objects,
                            imports: &fixups.imports,
                            object_names: link.object_names,
                            personality_indices: dynamic.pers_idx,
                            unwind_section: fixups.unwind_sec,
                            base,
                        },
                    )
                },
                |par| {
                    plan_dyld(
                        par,
                        DyldInput {
                            context: DyldContext {
                                objects: link.objects,
                                placements: link.placements,
                                names: link.names,
                                object_names: link.object_names,
                                globals: link.globals,
                                import_ordinals: dynamic.import_ordinal,
                                weak_imports: dynamic.weak_imports,
                                imported_weak_defs,
                                weak_defs: dynamic.weak_defs,
                                strong_overrides: &strong_overrides,
                                interposable: dynamic.interposable,
                            },
                            image: DyldImage {
                                sections: &image.sections,
                                data_segments: &image.data_segments,
                                base,
                                page: config.page,
                                text_vmsize: image.text_vmsize,
                                data_fileoff: fixups.data_fileoff,
                                data_vmaddr: image.data_vmaddr,
                                data_vmsize: image.data_vmsize,
                            },
                            fixups: DyldFixups {
                                imports: &fixups.imports,
                                local_got_rebases: &fixups.local_got_rebases,
                                tlvp_rebases: &fixups.tlvp_rebases,
                                tlvp_imports: &fixups.tlvp_imports,
                                got_names: dynamic.got_names,
                                got_addr: fixups.got_addr,
                                tlvp_addr: fixups.tlvp_addr,
                            },
                            mode: DyldMode {
                                output: config.mode,
                                arch: config.arch,
                                encoding: if config.chained {
                                    bald_macho_finish_dyld::Encoding::Chained {
                                        arm64e: fixups.arm64e,
                                        legacy_chained: !bald_macho_core::offset_chained_pointers(
                                            link.options.commands.platform_version,
                                        ),
                                    }
                                } else {
                                    bald_macho_finish_dyld::Encoding::Classic
                                },
                                no_pie: link.options.commands.header.no_pie,
                            },
                        },
                    )
                },
            );
            written?;
            phase("macho-relocate");
            let dyld = plan?.apply(&mut image.output)?;
            phase("macho-blobs");
            Ok(dyld)
        })()
    });
    let export = export.expect("the scope ran the export trie encoding");
    let mut dyld = dyld?;
    // An import nothing binds, which the command line asked for (`-u`, a
    // re-export), is still an undefined symbol, as in ld64 and ld64.lld.
    // Each bound import is listed once, so most links have none unbound.
    if dyld.import_symbols.len() < fixups.imports.names.len() {
        let bound: FxHashSet<NameId> = dyld.import_symbols.iter().copied().collect();
        let mut unbound: Vec<NameId> =
            (fixups.imports.names.iter().copied()).filter(|name| !bound.contains(name)).collect();
        let names = link.names;
        unbound.sort_unstable_by(|&left, &right| names[left].cmp(&names[right]));
        dyld.import_symbols.extend(unbound);
    }

    emit(
        par,
        EmitInput {
            context: link,
            symbols: EmitSymbols {
                dyld,
                export,
                weak_defines: weak_exports || !strong_overrides.is_empty(),
                weak_exports,
                common: &fixups.common_syms,
                local_got_names: dynamic.local_got_names,
                tlvp_names: dynamic.tlvp_names,
                tlvp_imports: &fixups.tlvp_imports,
                stub_names: dynamic.stub_names,
                got_names: dynamic.got_names,
                weak_imports: dynamic.weak_imports,
                weak_def_imports: imported_weak_defs,
                objc_stubs: &fixups.imports.objc_stub,
                tlvp_section: fixups.tlvp_sec,
                stubs_section: fixups.stubs_sec,
                got_section: fixups.got_sec,
            },
            image,
            config,
        },
        early_output,
        phase,
    )
}
