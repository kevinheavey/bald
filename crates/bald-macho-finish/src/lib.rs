use anyhow::Result;
use bald_macho_core::OutSec;
use bald_macho_dylib::MachoDylib;
use bald_macho_exports::{ExportInputs, Exports, collect as collect_exports};
use bald_macho_finish_dyld::{DyldContext, DyldFixups, DyldImage, DyldInput, DyldMode, plan as plan_dyld};
use bald_macho_finish_emit::{EmitConfig, EmitContext, EmitInput, EmitOutput, EmitSymbols, IndirectTables, emit};
use bald_macho_finish_relocate::{RelocateInput, UnwindInput, relocate, write_code, write_unwind};
use bald_macho_ids::{DylibOrdinal, OutputSectionId, PersonalityId};
use bald_macho_layout::ImageLayout;
use bald_macho_link_image::{addresses::section_addr, image::BuiltImage};
use bald_macho_name_map::{NameMap, NameSet};
use bald_macho_names::{NameId, NameTable, SymbolKey};
use bald_macho_write::build_defined;
use bald_macho_write_inputs::SymtabInputs;
use rustc_hash::{FxHashMap, FxHashSet};

pub struct FinishInput<'a> {
    pub context: FinishContext<'a>,
    pub config: EmitConfig,
    pub layout: ImageLayout,
    pub image: BuiltImage,
    pub thunks: bald_macho_thunks::BranchThunks,
}

pub struct FinishContext<'a> {
    pub replan: Option<&'a bald_relink_reuse::Session>,
    pub early_output: Option<&'a bald_macho_output_early::EarlyOutput<'a>>,
    pub phase: &'a mut dyn FnMut(&str),
    pub link: EmitContext<'a>,
    pub dynamic: FinishDynamic<'a>,
    pub folds: &'a bald_macho_atoms::Folds,
    pub optimize_hints: bool,
    pub demangle: bool,
    pub error_limit: usize,
}

pub struct FinishDynamic<'a> {
    pub native_weak_overrides: &'a FxHashSet<&'a [u8]>,
    pub loader_weak_exports: &'a [Vec<u8>],
    pub import_ordinal: &'a NameMap<DylibOrdinal>,
    pub imported_weak_defs: &'a NameSet,
    pub weak_imports: &'a NameSet,
    pub indirect: IndirectTables<'a>,
    pub pers_idx: &'a FxHashMap<SymbolKey, PersonalityId>,
    /// Exported weak definitions dyld may coalesce; see
    /// `bald_macho_exports::weak_definitions`.
    pub weak_defs: &'a NameSet,
    /// Those of `weak_defs` that are a flat-namespace dylib's strong
    /// exports, bound by flat lookup rather than weak-bound.
    pub interposable: &'a NameSet,
    /// Imports the export trie re-exports from their dylibs.
    pub reexports: &'a [(NameId, NameId)],
    /// Positive load-command ordinals preserved when imports use flat lookup.
    pub reexport_ordinals: Option<&'a NameMap<DylibOrdinal>>,
}

/// Resolve weakness before flat lookup replaces the chosen provider's ordinal.
pub fn imported_weak_definitions(
    dylibs: &[MachoDylib],
    names: &NameTable<'_>,
    import_ordinal: &NameMap<DylibOrdinal>,
    loader_weak_exports: &[Vec<u8>],
) -> NameSet {
    let mut imported_weak_defs: NameSet = dylibs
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

/// Whether the sections of unwind records end before the file offset `data`.
fn unwind_precedes(sections: &[OutSec], unwind: Option<OutputSectionId>, data: usize) -> bool {
    let eh_frame = |section: &OutSec| section.is_section(bald_macho_types::SectionKind::EhFrame) && !section.zerofill;
    (sections.iter().enumerate())
        .filter(|&(index, section)| unwind.is_some_and(|unwind| unwind.index() == index) || eh_frame(section))
        .all(|(_, section)| section.offset as u64 + section.extent.allocated() <= data as u64)
}

pub fn finish(par: &bald_par::Par, input: FinishInput<'_>) -> Result<EmitOutput> {
    let FinishInput { context, config, layout, mut image, thunks } = input;
    let FinishContext { link, dynamic, replan, early_output, phase, folds, optimize_hints, demangle, error_limit } =
        context;
    let base = link.options.commands.header.base_for(config.mode, config.arch);

    let dylib_weak_exports: FxHashSet<&[u8]> = link
        .dylibs
        .iter()
        .flat_map(|dylib| dylib.weak_exports.iter().map(Vec::as_slice))
        .chain(dynamic.loader_weak_exports.iter().map(Vec::as_slice))
        .chain(dynamic.native_weak_overrides.iter().copied())
        .collect();
    let imported_weak_defs = dynamic.imported_weak_defs;
    let synthetic = dynamic.indirect.synthetic;
    // Addresses are final, so the exports are known now. Their trie is
    // mostly serial work, so it is encoded on its own thread while the
    // image is relocated and the other dyld blobs are built.
    let Exports { strong_overrides, mut exports, mut weak_exports } = collect_exports(
        par,
        &ExportInputs {
            objects: link.objects,
            placements: link.placements,
            sections: &image.out_secs,
            globals: link.globals,
            hidden_weak: link.hidden_weak,
            object_names: link.object_names,
            common_symbols: &image.common_symbols,
            names: link.names,
            aliases: link.options.symbols.aliases,
            exported: link.options.symbols.exported,
            unexported: link.options.symbols.unexported,
            dylib_weak_exports: &dylib_weak_exports,
            mode: config.mode,
            export_dynamic: link.options.commands.header.export_dynamic,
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
    // A patch splices an incremental output's trie (bald-macho-trie-splice).
    let slotted = link.options.commands.header.incremental;
    let options = &link.options;
    let symtab_inputs = SymtabInputs {
        folded: options.symbols.folded,
        out_secs: &image.out_secs,
        sec_order: &image.section_order,
        placements: link.placements,
        objects: link.objects,
        names: link.names,
        object_names: link.object_names,
        common_syms: &image.common_symbols,
        objc_stubs: &image.imports.objc_stub,
        globals: link.globals,
        hidden_weak: link.hidden_weak,
        header_symbol: config.mode.header_symbol(),
        base,
        discard_locals: options.symbols.discard_locals,
        debug_map: options.symbols.debug_map,
        ast_paths: options.symbols.ast_paths,
        exported: options.symbols.exported,
        unexported: options.symbols.unexported,
        aliases: options.symbols.aliases,
        oso_prefix: options.symbols.oso_prefix,
        local_symbols: options.commands.header.local_symbols,
    };
    #[cfg(unix)]
    let early = early_output
        .filter(|_| !image.output.in_file())
        .map(|early| (early.file(), bald_macho_finish_emit::end_of_headers(config.arch, &layout, image.output.len())));
    #[cfg(not(unix))]
    let early = None;
    let relocation = RelocateInput {
        sections: &image.out_secs,
        placements: link.placements,
        objects: link.objects,
        folds,
        object_names: link.object_names,
        globals: link.globals,
        imports: &image.imports,
        arch: config.arch,
        optimize_hints,
        demangle,
        error_limit,
        weak_defs: dynamic.weak_defs,
        rebased_got: &image.local_got_rebases,
        thunks: &thunks,
        unwind: synthetic.unwind.map(|section| UnwindInput {
            section,
            personality_indices: dynamic.pers_idx,
            base,
            compressed: !slotted,
        }),
    };
    let dyld = par.in_place_scope(|par, scope| {
        let export = &mut export;
        scope.spawn(move |par, _| {
            *export = Some(bald_macho_dyld::encode_exports_reusing(par, exports, replan, slotted))
        });
        (|| -> Result<_> {
            // Planning the dyld blobs reads only the layout, so it runs while
            // the image is relocated and its unwind info written; only the
            // chained fixups wait for the relocated image.
            let (written, (plan, symtab)) = par.join(
                |par| relocate(par, &mut image.output, early, &relocation),
                |par| {
                    par.join(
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
                                        sections: &image.out_secs,
                                        layout: &layout,
                                        base,
                                        page: config.page,
                                    },
                                    fixups: DyldFixups {
                                        imports: &image.imports,
                                        local_got_rebases: &image.local_got_rebases,
                                        tlvp_rebases: &image.tlvp_rebases,
                                        tlvp_imports: &image.tlvp_imports,
                                        got_names: dynamic.indirect.got_names,
                                        got_addr: section_addr(&image.out_secs, synthetic.got),
                                        tlvp_addr: section_addr(&image.out_secs, synthetic.tlvp),
                                        personalities: dynamic.pers_idx,
                                    },
                                    mode: DyldMode {
                                        output: config.mode,
                                        platform_version: link.options.commands.platform_version,
                                        arch: config.arch,
                                        no_pie: link.options.commands.header.no_pie,
                                    },
                                },
                            )
                        },
                        |par| build_defined(par, &symtab_inputs, &image.imports.names),
                    )
                },
            );
            let written = written?;
            phase("macho-relocate");
            // A pointer among the code, which is rare, may change what was
            // written.
            let changes_text = plan.as_ref().is_ok_and(|plan| plan.changes_text());
            let written = written.filter(|_| !changes_text);
            // The unwind records and what they read precede the data, which
            // holds the pointers.
            let data = (layout.data_segs.first())
                .map(|segment| segment.fileoff as usize)
                .filter(|&data| !changes_text && unwind_precedes(&image.out_secs, synthetic.unwind, data));
            let (written, dyld) =
                write_code(par, &mut image.output, early, written, &relocation, |par, output, start| {
                    let Some(data) = data.filter(|data| (start..=start + output.len()).contains(data)) else {
                        write_unwind(par, output, start, &relocation)?;
                        return plan?.apply(par, output, start);
                    };
                    let (text, pointers) = output.split_at_mut(data - start);
                    let (unwind, dyld) = par.join(
                        |par| write_unwind(par, text, start, &relocation),
                        |par| plan?.apply(par, pointers, data),
                    );
                    unwind.and(dyld)
                });
            let dyld = dyld?;
            phase("macho-blobs");
            Ok((dyld, symtab?, written))
        })()
    });
    let export = export.expect("the scope ran the export trie encoding");
    let (mut dyld, symtab, written) = dyld?;
    // An import nothing binds, which the command line asked for (`-u`, a
    // re-export), is still an undefined symbol, as in ld64 and ld64.lld.
    // Each bound import is listed once, so most links have none unbound.
    if dyld.import_symbols.len() < image.imports.names.len() {
        let bound: NameSet = dyld.import_symbols.iter().copied().collect();
        let mut unbound: Vec<NameId> = image.imports.names.iter().filter(|name| !bound.contains(name)).collect();
        let names = link.names;
        unbound.sort_unstable_by(|&left, &right| names[left].cmp(&names[right]));
        dyld.import_symbols.extend(unbound);
    }

    emit(
        par,
        EmitInput {
            written,
            context: link,
            symbols: EmitSymbols {
                dyld,
                export,
                symtab,
                weak_defines: weak_exports || !strong_overrides.is_empty(),
                weak_exports,
                indirect: dynamic.indirect,
                weak_imports: dynamic.weak_imports,
                weak_def_imports: imported_weak_defs,
            },
            layout,
            image,
            config,
        },
        early_output,
        phase,
    )
}
