use bald_args_elf::{UndefAction, Unresolved};
use bald_elf_types::{Arch, STT_TLS};
use bald_input_types::{DsoId, FileRef, GlobalId};
use bald_resolve_section_names as section_names;
use bald_resolve_section_names::alloc_output_names;
use bald_resolve_shard_state::UndefinedClassification;
use bald_resolve_side::{start_stop_suffix, start_stop_target};
use bald_resolve_types::{Definition, DynamicSource, GlobalTable, RANK_UNDEF, StrongReference, tls_mismatch};
use rustc_hash::FxHashSet;
#[derive(Clone, Copy)]
pub struct Inputs<'a, 'link> {
    pub script_layout: Option<&'a bald_script_sections::Sections>,
    pub explicit_undefined: &'a dyn Fn(&[u8]) -> bool,
    pub script_symbols: &'a [(&'a [u8], bool, bool)],
    pub files: &'a [FileRef<'link>],
    pub discarded: &'a [Option<Vec<bool>>],
    pub dsos: &'a [bald_dynamic::SharedObject<'link>],
    pub shared: bool,
    pub dynamic: bool,
    pub pic: bool,
    pub relocatable: bool,
    pub no_undefined: bool,
    pub unresolved: Unresolved,
    pub undef_action: UndefAction,
    pub symbols: bald_args_elf::SymbolPolicy,
    pub phys_start_stop: bool,
    pub standard_symbols: bool,
}
/// Bind names left undefined after object resolution to DSOs, synthetic
/// linker definitions, deferred TLS, or the diagnostics pass.
pub fn classify<'link, const HEADER_START: bool>(
    globals: &mut GlobalTable<'link>,
    candidates: &[GlobalId],
    inputs: Inputs<'_, 'link>,
) -> UndefinedClassification<'link> {
    let mut regular_strong: Option<FxHashSet<&[u8]>> = None;
    // `found` is the first library (on the line, in order) defining `name`,
    // looked up for every candidate in parallel before the ordered pass.
    let mut dso_lookup = |name: &[u8],
                          found: Option<(usize, &bald_dso_definitions::DsoSym<'_>)>,
                          weak: bool,
                          forced: bool|
     -> Option<Definition> {
        {
            if let Some((index, definition)) = found {
                // LLD glob roots mark shared symbols used without strengthening
                // a weak provider's binding. Explicit -u and a real strong
                // declaration still strengthen it, even when forcing replaced its
                // reference origin. Build this cold set only when needed.
                let weak = weak
                    || inputs.symbols.ld_lld
                        && forced
                        && definition.weak
                        && !(inputs.explicit_undefined)(name)
                        && !regular_strong
                            .get_or_insert_with(|| {
                                inputs
                                    .files
                                    .iter()
                                    .flat_map(|file| {
                                        file.symbols[file.first_global..]
                                            .iter()
                                            .filter(|symbol| {
                                                symbol.is_undef() && symbol.binding() != bald_elf_types::STB_WEAK
                                            })
                                            .map(|symbol| file.sym_name(symbol))
                                    })
                                    .collect()
                            })
                            .contains(name);
                return Some(Definition::Dynamic {
                    source: DynamicSource::provider(DsoId::from_usize_unchecked(index)),
                    sym_type: definition.import_type(),
                    size: definition.size,
                    weak,
                });
            }
        }
        None
    };
    // Collect sparse undefineds and possible marker targets together. Search
    // lazily, only if classification actually asks about a section marker.
    let mut marker_names = Vec::new();
    let undefined: Vec<usize> = candidates
        .iter()
        .map(|global| global.index())
        .filter(|&index| globals.at(index).rank() == RANK_UNDEF && !globals.at(index).version_alias())
        .inspect(|&index| {
            let name = globals.at(index).name();
            let physical = inputs.phys_start_stop.then(|| phys_start_stop_target(name)).flatten();
            for section in [start_stop_target(name), physical, startof_sizeof_target(name)].into_iter().flatten() {
                marker_names.push(section);
            }
        })
        .collect();
    let mut alloc_section_names: Option<FxHashSet<&'link [u8]>> = None;
    let mut have_section = |name: &[u8]| {
        if inputs.symbols.ld_lld && section_names::script_present(inputs.script_layout, name) {
            return true;
        }
        alloc_section_names
            .get_or_insert_with(|| section_names::present_in(inputs.files, &marker_names, inputs.script_layout))
            .contains(name)
    };
    let mut start_stop_defined = Vec::new();
    let mut start_stop_renamed = Vec::new();
    let mut absolute_defined = Vec::new();
    let mut output_names: Option<Vec<&'link [u8]>> = None;
    // `-z start-stop-visibility`: protected unless asked otherwise. The more constraining of
    // it and a reference's own (internal 1 < hidden 2 < protected 3; default 0 none) wins.
    let marker = inputs.symbols.start_stop_visibility.unwrap_or(3);
    let marker_visibility = |reference| section_names::marker_visibility(reference, marker);
    let mut strong_dynamic_references = Vec::new();
    let mut tls_candidates = Vec::new();
    // The form of the target's relocation records, which names the bounds of its IRELATIVE table (`__rel_iplt_*` or `__rela_iplt_*`).
    let arch = (inputs.files.iter()).find_map(|file| Arch::from_machine(file.e_machine));
    let reserved = bald_elf_reserved_symbols::Policy {
        arch,
        lld: inputs.symbols.ld_lld,
        standard: inputs.standard_symbols,
        tls: undefined.iter().any(|&i| globals.at(i).name() == b"_TLS_MODULE_BASE_")
            && inputs.files.iter().any(|f| f.sections.iter().any(|s| s.sh_flags & bald_elf_types::SHF_TLS != 0)),
    };
    if !inputs.symbols.ld_lld {
        reference_lost_strong(globals, &undefined, inputs.files, inputs.discarded, inputs.relocatable);
    }
    let provider = |name: &&'link [u8]| {
        (inputs.dsos.iter().enumerate()).find_map(|(index, dso)| dso.definition(name).map(|symbol| (index, *symbol)))
    };
    let names: Vec<&'link [u8]> = undefined.iter().map(|&index| globals.at(index).name()).collect();
    // A probe walks the libraries in order, so its cost is names times
    // libraries: Blender's 3k names in 41 libraries repay a parallel pass,
    // a small link's few dozen in a handful do not.
    let providers: Vec<Option<(usize, &bald_dso_definitions::DsoSym<'link>)>> = if inputs.dsos.is_empty() {
        vec![None; names.len()]
    } else if names.len().saturating_mul(inputs.dsos.len()) >= 32 << 10 {
        use rayon::prelude::*;
        names.par_iter().with_min_len(256).map(provider).collect()
    } else {
        names.iter().map(provider).collect()
    };
    for (index, found) in undefined.into_iter().zip(providers) {
        let mut global = globals.at_mut(index);
        if inputs.symbols.ld_lld
            && global.lost_copy() == bald_resolve_side::LostCopy::Weak
            && !matches!(global.strong_ref(), Some(StrongReference::Forced | StrongReference::Expression))
        {
            global.set_strong_ref(None);
        }
        let index = GlobalId::from_usize_unchecked(index);
        let weak_unresolved = inputs.symbols.weak_unresolved;
        let weak_ref = global.strong_ref().is_none();
        if (reserved.defines_image(global.name(), inputs.dynamic, inputs.shared, inputs.pic)
            // LLD has no `__etext`, but an executable still provides it to a
            // shared library that needs it, as GNU ld does (gold PR 20963).
            || inputs.symbols.ld_lld
                && global.name() == b"__etext"
                && inputs.standard_symbols
                && !inputs.shared
                && !inputs.relocatable
                && inputs.dsos.iter().any(|dso| dso.refs.iter().any(|r| r.name == b"__etext")))
            && (HEADER_START || global.name() != b"__ehdr_start")
        {
            let def = if inputs.symbols.ld_lld && global.name() == b"_SDA_BASE_" {
                global.set_visibility(2);
                Definition::Absolute { value: 0, size: 0, sym_type: bald_elf_types::STT_NOTYPE, version_name: false }
            } else {
                Definition::LinkerDefined
            };
            global.set_def(def);
            if global.name() == b"_DYNAMIC"
                || !inputs.symbols.ld_lld
                    && matches!(
                        global.name(),
                        b"__ehdr_start"
                            | b"_DYNAMIC"
                            | b"__init_array_start"
                            | b"__init_array_end"
                            | b"__fini_array_start"
                            | b"__fini_array_end"
                            | b"__preinit_array_start"
                            | b"__preinit_array_end"
                            | b"__rel_iplt_start"
                            | b"__rel_iplt_end"
                            | b"__rela_iplt_start"
                            | b"__rela_iplt_end"
                    )
                || global.name() == b"__tdata_start" && global.visibility() == 0
                || inputs.symbols.ld_lld && global.name() == b"__ehdr_start" && matches!(global.visibility(), 0 | 3)
            {
                global.set_visibility(2);
            }
        } else if start_stop_target(global.name()).is_some_and(|name| {
            let found = have_section(name);
            if !found
                && !inputs.symbols.ld_lld
                && inputs.script_layout.is_some()
                && section_names::present(inputs.files, &[name]).contains(name)
            {
                global.set_visibility(marker_visibility(global.visibility()));
            }
            found
        }) && !(inputs.symbols.ld_lld
            && inputs.script_symbols.iter().any(|&(name, _, _)| name == global.name()))
        {
            global.set_def(Definition::LinkerDefined);
            if !inputs.relocatable {
                global.set_visibility(marker_visibility(global.visibility()));
            }
            start_stop_defined.push(index);
        } else if inputs.symbols.start_stop_all
            && !(inputs.symbols.ld_lld && inputs.script_symbols.iter().any(|&(name, _, _)| name == global.name()))
            && let Some(suffix) = start_stop_suffix(global.name())
            && let Some(&section) = output_names
                .get_or_insert_with(|| alloc_output_names(inputs.files))
                .iter()
                .find(|&&section| start_stop_spells(section, suffix))
        {
            // Diagnose collected markers too; only identifier sections are GC roots.
            global.set_def(Definition::LinkerDefined);
            if !inputs.relocatable {
                global.set_visibility(marker_visibility(global.visibility()));
            }
            start_stop_defined.push(index);
            if section != suffix {
                start_stop_renamed.push((suffix, section));
            }
        } else if inputs.phys_start_stop && phys_start_stop_target(global.name()).is_some_and(&mut have_section) {
            // Bounds like `__start_`, but of the load image; nothing for the
            // collector to keep alive through them.
            global.set_def(Definition::LinkerDefined);
            if global.visibility() == 0 {
                global.set_visibility(3);
            }
        } else if !inputs.relocatable
            && let Some(section) = startof_sizeof_target(global.name())
            && (have_section(section)
                || section_names::script_present(inputs.script_layout, section)
                || (output_names.get_or_insert_with(|| alloc_output_names(inputs.files)))
                    .binary_search(&section)
                    .is_ok())
        {
            // Linker-made and private to this module: hidden, never
            // exported or preempted (GNU ld PR 21593).
            global.set_def(Definition::LinkerDefined);
            global.set_visibility(2);
            if global.name().starts_with(b".sizeof.") {
                absolute_defined.push(index);
            }
        } else if (global.visibility() == 0 || inputs.relocatable)
            && let Some(dynamic) =
                dso_lookup(global.name(), found, weak_ref, global.strong_ref() == Some(StrongReference::Forced))
        {
            if let Definition::Dynamic { sym_type, .. } = dynamic
                && tls_mismatch(global.tls(), sym_type == STT_TLS)
            {
                tls_candidates.push(index);
            }
            global.set_def(dynamic);
            if global.strong_ref().is_some() {
                strong_dynamic_references.push(index);
            }
        } else if (global.visibility() == 0 || inputs.relocatable)
            // i386 spells it with three underscores; s390x calls `__tls_get_offset`.
            && (matches!(global.name(), b"__tls_get_addr" | b"___tls_get_addr")
                || (global.name() == b"__tls_get_offset" && arch == Some(Arch::S390x)))
            && !inputs.shared
            && !weak_ref
            // LLD settles it to zero, as any other, when undefined symbols are waived.
            && !(inputs.symbols.ld_lld && (inputs.undef_action != UndefAction::Fail
                || matches!(inputs.unresolved, Unresolved::IgnoreAll | Unresolved::IgnoreInObjectFiles)))
        {
            global.set_def(Definition::DeferredUndef);
        } else if (global.visibility() == 0 || inputs.relocatable)
            && inputs.shared
            && (inputs.script_layout.is_none() || inputs.symbols.ld_lld || weak_ref || start_stop_target(global.name()).is_none_or(|name| !section_names::renamed(inputs.files, inputs.script_layout, name)))
            && (inputs.symbols.ld_lld || global.lost_copy() != bald_resolve_side::LostCopy::Strong || global.strong_ref().is_some())
            // A versioned reference names a version no provider defined,
            // so it cannot become an import (its verneed has no file). A
            // relocatable output keeps it undefined, versioned, as ld does.
            && (inputs.relocatable || bald_byte_search::find(b'@', global.name()).is_none())
            // `-z defs` (sparing weak references) and report-all refuse undefined symbols
            // unless waived or only warned about; the rest are the loader's, as in ld and lld.
            && (inputs.relocatable || inputs.undef_action != UndefAction::Fail
                || ((!inputs.no_undefined || weak_ref || weak_unresolved
                    || matches!(inputs.unresolved, Unresolved::IgnoreAll | Unresolved::IgnoreInObjectFiles))
                    && (weak_ref || !matches!(inputs.unresolved, Unresolved::ReportAll | Unresolved::IgnoreInSharedLibs))))
            // `-z nodynamic-undefined-weak`: a weak reference nothing
            // defines is settled to zero here, not left for the loader.
            && !(weak_ref && inputs.symbols.dynamic_undefined_weak == Some(false))
        {
            global.set_def(Definition::Dynamic {
                source: DynamicSource::UNRESOLVED,
                sym_type: global.unresolved_type(),
                size: 0,
                weak: weak_ref || weak_unresolved,
            });
            if weak_unresolved {
                global.set_strong_ref(None);
            } else if global.strong_ref().is_some() || global.lost_copy() == bald_resolve_side::LostCopy::Weak {
                strong_dynamic_references.push(index);
            }
        } else if weak_unresolved {
            // gold: what nothing defines is a weak reference.
            global.set_strong_ref(None);
        }
    }
    UndefinedClassification {
        start_stop_defined,
        strong_dynamic_references,
        start_stop_renamed,
        tls_candidates,
        absolute_defined,
    }
}

/// Only unmatched lost strong definitions need this scan. Batch their uses
/// so an ODR violation with many missing members remains linear in input size.
fn reference_lost_strong<'link>(
    globals: &mut GlobalTable<'link>,
    undefined: &[usize],
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    relocatable: bool,
) {
    let wanted: rustc_hash::FxHashMap<&'link [u8], usize> = undefined
        .iter()
        .copied()
        .filter(|&i| {
            globals.at(i).lost_copy() == bald_resolve_side::LostCopy::Strong && globals.at(i).strong_ref().is_none()
        })
        .map(|i| (globals.at(i).name(), i))
        .collect();
    if wanted.is_empty() {
        return;
    }
    for (file, obj) in files.iter().enumerate() {
        let symbols: rustc_hash::FxHashMap<usize, usize> = obj
            .symbols
            .iter()
            .enumerate()
            .skip(obj.first_global)
            .filter(|(_, sym)| sym.binding() != bald_elf_types::STB_WEAK)
            .filter_map(|(i, sym)| wanted.get(obj.sym_name(sym)).map(|&global| (i, global)))
            .collect();
        if symbols.is_empty() {
            continue;
        }
        for (section, header) in obj.sections.iter().enumerate() {
            if header.sh_flags & bald_elf_types::SHF_ALLOC == 0
                || !relocatable && header.sh_flags & bald_elf_types::SHF_EXCLUDE != 0
                || discarded.get(file).and_then(Option::as_ref).is_some_and(|mask| mask[section])
            {
                continue;
            }
            let Ok(relas) = obj.relas_for(section) else {
                continue;
            };
            for rela in relas {
                if let Some(&global) = symbols.get(&(rela.sym() as usize))
                    && globals.at(global).strong_ref().is_none()
                {
                    globals.at_mut(global).set_strong_ref(Some(StrongReference::File(
                        bald_input_types::FileId::from_usize_unchecked(file),
                    )));
                }
            }
        }
    }
}

/// `__phys_start_SECNAME` / `__phys_stop_SECNAME`: under
/// `--physical-image-base`, the bounds of that section's load image.
fn phys_start_stop_target(name: &[u8]) -> Option<&[u8]> {
    let sec = name.strip_prefix(b"__phys_start_").or_else(|| name.strip_prefix(b"__phys_stop_"))?;
    bald_elf_types::is_c_identifier(sec).then_some(sec)
}

/// `.startof.SECNAME` / `.sizeof.SECNAME` (GNU ld's `lang_init_startof_sizeof`):
/// the address and size of the output section of any name, defined hidden.
fn startof_sizeof_target(name: &[u8]) -> Option<&[u8]> {
    let sec = name.strip_prefix(b".startof.").or_else(|| name.strip_prefix(b".sizeof."))?;
    (!sec.is_empty()).then_some(sec)
}

/// Does mold's `--start-stop` spell `section` as `suffix`? It drops one
/// leading dot and writes every byte that is not ASCII alphanumeric as `_`.
fn start_stop_spells(section: &[u8], suffix: &[u8]) -> bool {
    let section = section.strip_prefix(b".").unwrap_or(section);
    section.len() == suffix.len()
        && section
            .iter()
            .zip(suffix)
            .all(|(&byte, &spelled)| spelled == if byte.is_ascii_alphanumeric() { byte } else { b'_' })
}
