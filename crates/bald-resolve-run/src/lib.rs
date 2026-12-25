//! Parallel final ELF symbol resolution.
use anyhow::Result;
use bald_args_diagnostics::ResolveErrorKind;
use bald_args_elf::{UndefAction, Unresolved};
use bald_input_storage::LinkStorage;
use bald_input_types::{FileId, FileRef};
use bald_resolve_assign::order::{Plan, settle};
use bald_resolve_defsym::explicit::{self, Installer};
use bald_resolve_shard_state::{JustSymbols, MergedResolution, ShardLists, UndefinedClassification};
use bald_resolve_shards::ResolveMid;
use bald_resolve_types::Resolution;
use bald_script_gc_roots::ScriptReads;
mod orphans;
mod steps;

/// Link options shared by ELF resolution and its merge and classification step.
#[derive(Clone, Copy)]
pub struct ResolveOptions<'a> {
    pub explicit_undefined: &'a [bald_script_name::Name],
    pub lto_ir: Option<&'a bald_lto_abi::IrFacts>,
    pub has_lto: bool,
    pub lazy_definitions: &'a [&'a [u8]],
    pub lazy_default_versions: &'a [&'a [u8]],
    pub shared: bool,
    /// `-N`/`-n`: GNU ld lays a shared library out with the executable's
    /// script, whose `_edata`, `__bss_start` and `_end` are not PROVIDEd.
    pub magic: bool,
    pub pic: bool,
    pub relocatable: bool,
    /// Commons get their slots in this link (`-d` under `-r`).
    pub allocate_common: bool,
    pub allow_multiple_definitions: bool,
    pub noinhibit_exec: bool,
    pub lld_duplicates: bool,
    pub defsyms: &'a [(String, u64)],
    pub defsym_aliases: &'a [(String, String)],
    pub no_undefined: bool,
    pub unresolved: Unresolved,
    pub symbols: bald_args_elf::SymbolPolicy,
    pub undef_action: UndefAction,
    pub wrap: &'a [String],
    pub script: Option<bald_script_sections::Frozen<&'a bald_script_sections::Sections>>,
}

/// Inputs consumed by the merge-and-classify tail of symbol resolution.
#[derive(Clone, Copy)]
pub struct ResolveInputs<'a, 'link> {
    pub options: &'a ResolveOptions<'a>,
    /// Plain-name version bindings, for folding `foo` into `foo@V`.
    pub version_script: Option<&'a bald_version_script::VersionScript>,
    pub storage: &'link LinkStorage,
    pub excluded_libraries: &'a [String],
    pub excluded_lto: Option<&'a rustc_hash::FxHashSet<Vec<u8>>>,
    pub files: &'a [FileRef<'link>],
    pub discarded: &'a [Option<Vec<bool>>],
    /// Global symbols whose section left with the one it follows (SHF_LINK_ORDER).
    pub orphans: &'a [(bald_input_types::FileId, u32)],
    pub needed: &'a [bald_dynamic::SharedObject<'a>],
    pub dsos: &'a [bald_dynamic::SharedObject<'link>],
    pub dynamic: bool,
    pub undefined: &'a [bald_script_name::Name],
    /// Borrowed `--just-symbols` addresses and GNU collision policy.
    pub just_symbols: JustSymbols<'a>,
    pub script_symbols: &'a [(&'a [u8], bool, bool)],
    pub script_reads: &'a ScriptReads<'a>,
    /// `--physical-image-base` defines `__phys_start_X`/`__phys_stop_X`.
    pub phys_start_stop: bool,
}

/// Globals few enough that `merge_mid` copies them.
const SMALL_GLOBALS: usize = 1 << 16;
/// Concatenate the shard-local tables and rebase every encoded global index.
fn merge_mid<'link>(mid: ResolveMid<'link>, spare: usize) -> MergedResolution<'link> {
    let ResolveMid { name_hash_keys, mut globals, shard_out, file_globals, mut errors, keyed, def_sections: _ } = mid;
    globals.reserve(spare);
    // Small links: later stages read the records faster from a fresh copy
    // than from the shards' parallel writes (rust-release layout -0.9 ms);
    // the copy costs more than it saves past a few megabytes.
    if globals.len() <= SMALL_GLOBALS {
        let mut fresh = Vec::with_capacity(globals.capacity());
        fresh.append(&mut globals);
        globals = fresh;
    }
    let ShardLists { positional_history, undefined, tls_candidates, has_common } = ShardLists::gather(&shard_out);
    let shards = shard_out
        .into_iter()
        .map(|out| {
            errors.extend(out.errors);
            out.map
        })
        .collect();
    let shards = bald_resolve_types::NameIndex::new(shards, keyed);
    MergedResolution {
        name_hash_keys,
        globals,
        file_globals,
        shards,
        errors,
        positional_history,
        has_common,
        undefined,
        tls_candidates,
    }
}
/// Merge shards, rebase file indices, install explicit definitions and classify imports.
pub fn resolve_finish<'link>(
    par: &bald_par::Par,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    mid: ResolveMid<'link>,
    inputs: ResolveInputs<'_, 'link>,
) -> Result<Resolution<'link>> {
    let ResolveInputs {
        options,
        storage,
        files,
        dsos,
        needed,
        dynamic,
        undefined: undefined_names,
        just_symbols,
        script_symbols,
        script_reads,
        phys_start_stop,
        version_script,
        ..
    } = inputs;
    let ResolveOptions {
        lto_ir,
        has_lto,
        lazy_definitions,
        lazy_default_versions,
        shared,
        magic,
        pic,
        relocatable,
        allow_multiple_definitions,
        noinhibit_exec,
        lld_duplicates,
        defsyms,
        defsym_aliases,
        symbols,
        wrap,
        script: script_layout,
        ..
    } = *options;
    if !relocatable {
        bald_elf_reserved_symbols::check_table_bases(&mid, files, symbols.ld_lld, pic && !allow_multiple_definitions)?;
    }
    let script_layout = script_layout.as_deref();
    // With no replacing SECTIONS script, define the standard image bounds.
    let standard_symbols = script_layout.is_none_or(|script| script.insert().is_some() || script.default_precedes);
    let version_nodes =
        version_script.filter(|_| dynamic && !relocatable && !symbols.ld_lld).map_or(&[][..], |script| script.nodes());
    let gnu_bounds = !relocatable
        && (!shared || magic)
        && !symbols.ld_lld
        && (standard_symbols || script_layout.is_some_and(|script| script.default_overrides(b"_end")));
    let executable_start = standard_symbols
        && !relocatable
        && !shared
        && !symbols.ld_lld
        && dsos.iter().any(|dso| dso.refs.iter().any(|r| r.name == b"__executable_start"));
    let dynamic_spare = if standard_symbols && !relocatable && !dsos.is_empty() {
        bald_resolve_types::STANDARD_LINKER_SYMBOLS
            .iter()
            .filter(|&&name| mid.lookup_def(name).is_none() && dsos.iter().any(|dso| dso.defs.contains_key(name)))
            .count()
    } else {
        0
    };
    // Bound pending insertions before filling the final global table.
    let spare = [
        usize::from(executable_start),
        defsyms.len(),
        just_symbols.0.len(),
        script_symbols.len(),
        script_reads.provides.len(),
        undefined_names.len(),
        defsym_aliases.len(),
        if gnu_bounds { 3 } else { 0 },
        version_nodes.iter().filter(|node| node.name.is_some()).count(),
    ]
    .into_iter()
    .fold(dynamic_spare, usize::saturating_add);
    let MergedResolution {
        name_hash_keys,
        mut globals,
        file_globals,
        mut shards,
        errors,
        positional_history,
        has_common,
        undefined,
        tls_candidates,
    } = merge_mid(mid, spare);
    let mut values = bald_resolve_types::GlobalValues::default();
    let first = globals.len();
    if lld_duplicates && !wrap.is_empty() {
        bald_resolve_wrap_metadata::apply(par, files, wrap, &file_globals, &mut shards, name_hash_keys, &mut globals);
    }
    if symbols.ld_lld {
        bald_resolve_wrappers::intern(
            storage,
            name_hash_keys,
            &mut shards,
            &mut globals,
            wrap,
            lto_ir.map_or(&[], |ir| ir.strong_wrapped_definitions.as_slice()),
            |global| {
                (files.iter().zip(&file_globals))
                    .position(|(file, slots)| {
                        (file.symbols[file.first_global.min(file.symbols.len())..].iter().zip(slots.iter())).any(
                            |(symbol, slot)| {
                                *slot == global && symbol.is_common() && symbol.binding() != bald_elf_types::STB_WEAK
                            },
                        )
                    })
                    .map(FileId::from_usize_unchecked)
            },
        );
    }
    let real_roots = symbols
        .ld_lld
        .then(|| {
            bald_resolve_wrappers::roots::real(&shards, name_hash_keys, &mut globals, files, undefined_names, wrap)
        })
        .flatten();
    let undefined_names = real_roots.as_deref().unwrap_or(undefined_names);
    // Explicit definitions and versioned input names need version folding.
    let may_version = !defsyms.is_empty()
        || !just_symbols.0.is_empty()
        || script_symbols.iter().any(|(name, ..)| name.contains(&b'@'))
        || files.iter().any(|file| file.versioned_globals)
        || symbols.ld_lld && !lazy_default_versions.is_empty();
    // Sparse guard probes are sufficient only after ordinary input selection.
    // Keep DSO demand and later command/linker definitions conservative.
    let assigned_symbols = std::cell::OnceCell::<rustc_hash::FxHashSet<&[u8]>>::new();
    let refined_reads = script_layout
        .filter(|_| {
            !symbols.ld_lld
                && !script_reads.provides.is_empty()
                && !may_version
                && !has_lto
                && lto_ir.is_none()
                && lazy_definitions.is_empty()
                && lazy_default_versions.is_empty()
                && dsos.is_empty()
                && needed.is_empty()
                && defsyms.is_empty()
                && defsym_aliases.is_empty()
                && just_symbols.0.is_empty()
                && version_nodes.is_empty()
                && wrap.is_empty()
                && !standard_symbols
                && !phys_start_stop
        })
        .and_then(|script| {
            script_reads.without_absent(&|name| {
                // Reserved families can be synthesized after this table probe.
                !name.starts_with(b"_")
                    && !bald_resolve_types::STANDARD_LINKER_SYMBOLS.contains(&name)
                    && bald_resolve_types::lookup_gidx(&shards, name_hash_keys, name).is_none()
                    && !assigned_symbols
                        .get_or_init(|| {
                            let numeric_cli = bald_script_gc_roots::cli::numeric_names(script);
                            let mut remaining = rustc_hash::FxHashMap::<&[u8], usize>::default();
                            for assignment in script.symbol_assignments() {
                                let name = assignment.name.as_bytes();
                                if numeric_cli.contains(name) {
                                    *remaining.entry(name).or_default() += 1;
                                }
                            }
                            script_symbols
                                .iter()
                                .filter_map(|(name, ..)| {
                                    if let Some(count) = remaining.get_mut(*name)
                                        && *count != 0
                                    {
                                        *count -= 1;
                                        None
                                    } else {
                                        Some(*name)
                                    }
                                })
                                .collect()
                        })
                        .contains(name)
            })
        });
    let script_reads = refined_reads.as_ref().unwrap_or(script_reads);
    let installer = Installer::new(explicit::Inputs {
        duplicate_warnings: noinhibit_exec.then_some(diagnostics),
        lld: symbols.ld_lld,
        aliases: defsym_aliases,
        dsos,
        needed,
        storage,
        defsyms,
        just_symbols,
        files,
        script_symbols,
        script: (!symbols.ld_lld).then_some(script_layout).flatten(),
        script_reads,
        lazy_definitions,
        undefined: undefined_names,
        version_nodes,
    });
    let mut rest = steps::Rest {
        par,
        diagnostics,
        inputs,
        script_layout,
        facts: steps::Facts { may_version, executable_start, standard_symbols },
        keys: name_hash_keys,
        installer,
        first,
        undefined,
        file_globals,
        errors,
        positional_history,
        tls_candidates,
        injected: Default::default(),
        dynamic_defaults: Default::default(),
        classified: Default::default(),
        linker_aliases: Vec::new(),
        alias_globals: Vec::new(),
    };
    let plan = Plan { bounds: gnu_bounds, numbers: defsyms, forced: undefined_names };
    storage.with_arena(|arena| {
        settle(arena, &mut shards, &mut globals, &mut values, name_hash_keys, &plan, &mut rest);
    });
    let steps::Rest {
        undefined,
        mut file_globals,
        mut errors,
        positional_history,
        mut tls_candidates,
        injected,
        dynamic_defaults,
        classified,
        linker_aliases,
        alias_globals,
        ..
    } = rest;
    let UndefinedClassification {
        start_stop_defined,
        mut strong_dynamic_references,
        start_stop_renamed,
        tls_candidates: dynamic_tls_candidates,
        mut absolute_defined,
    } = classified;
    tls_candidates.extend(dynamic_tls_candidates);
    if !inputs.orphans.is_empty() {
        let policy = (allow_multiple_definitions, symbols.ld_lld);
        orphans::check(diagnostics, files, inputs.orphans, &file_globals, &mut globals, &mut errors, policy);
    }
    dynamic_defaults.apply(
        par,
        bald_resolve_symver::dynamic_defaults::BoundInputs {
            globals: (&mut globals, &mut values),
            file_globals: &mut file_globals,
            files,
            dsos,
            shards: &mut shards,
            name_hash_keys,
            tls_candidates: &mut tls_candidates,
            dynamic_references: &mut strong_dynamic_references,
        },
    );
    let mixed_tls = !tls_candidates.is_empty();
    if mixed_tls {
        bald_resolve_tls::diagnose_tls_mismatches(
            (files, dsos),
            &globals,
            &file_globals,
            &tls_candidates,
            (symbols.ld_lld, lto_ir.map_or(&[], |ir| ir.plugin_definitions.as_slice())),
            diagnostics,
            &mut errors,
        );
    }
    if !errors.is_empty() {
        // Shards resolve in parallel, so duplicate-symbol diagnostics can be
        // produced in any order; sort for a stable, reproducible message.
        errors.sort();
        if noinhibit_exec {
            errors.retain(|error| {
                if error.kind == ResolveErrorKind::Duplicate
                    || symbols.ld_lld && error.kind == ResolveErrorKind::TlsMismatch
                {
                    let _ = bald_elf_error_policy::report(
                        Some(diagnostics),
                        symbols.ld_lld,
                        anyhow::anyhow!("{}", error.message),
                    );
                    false
                } else {
                    true
                }
            });
        }
        if !errors.is_empty() {
            return Err(bald_error::resolution(diagnostics.definition_errors(errors, symbols.ld_lld)));
        }
    }

    Ok(Resolution {
        lld_symbol_ranks: Vec::new(),
        original_script_defs: injected.originals,
        discarded_dynamic_sizes: Default::default(),
        excluded_visibility: None,
        gc_parents: None,
        gc_dead_globals: Vec::new(),
        active_script_provides: injected.provides,
        script_locals: injected.locals,
        inherited_version_nodes: None,
        rejected_symbols: bald_resolve_types::RejectedSymbols::default(),
        undefined_assigned: Vec::new(),
        script_sections: None,
        cross_ref_sections: None,
        debug_unwraps: Vec::new(),
        lazy_definitions: Vec::new(),
        lazy_default_versions: Vec::new(),
        name_hash_keys,
        file_globals,
        shards,
        start_stop_defined,
        start_stop_renamed,
        linker_aliases,
        defsym_aliases: alias_globals,
        has_common,
        mixed_tls,
        undefined_tail: globals.len(),
        undefined,
        positional_history,
        strong_dynamic_references,
        absolute_assigned: {
            absolute_defined.sort_unstable();
            absolute_defined.clone()
        },
        fixed_assigned: absolute_defined,
        moving_absolute_assigned: Vec::new(),
        script_symbols: Vec::new(),
        dso_name_globals: Vec::new(),
        globals,
        values,
    })
}

#[cfg(test)]
mod tests;
