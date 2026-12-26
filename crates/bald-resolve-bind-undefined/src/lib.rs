use bald_args_elf::{UndefAction, Unresolved};
use bald_elf_types::Arch;
use bald_input_types::{FileRef, GlobalId};
use bald_resolve_shard_state::UndefinedClassification;
use bald_resolve_types::{Global, StrongReference, phys_start_stop_target, start_stop_target, startof_sizeof_target};

mod around;
pub mod bind;

#[derive(Clone, Copy)]
pub struct Inputs<'a, 'link> {
    pub script_layout: Option<&'a bald_script_sections::Sections>,
    pub explicit_undefined: &'a dyn Fn(&[u8]) -> bool,
    pub script_symbols: &'a [(&'a [u8], bool, bool)],
    pub files: &'a [FileRef<'link>],
    pub discarded: &'a [Option<Vec<bool>>],
    pub dsos: &'a [bald_dynamic::SharedObject<'link>],
    pub shared: bool,
    /// `-n`/`-N`, whose built-in GNU script is the executables' one.
    pub magic: bool,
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
    par: &bald_par::Par,
    globals: &mut [Global<'link>],
    candidates: &[GlobalId],
    inputs: Inputs<'_, 'link>,
) -> UndefinedClassification<'link> {
    let undefined = bind::pending(globals, candidates);
    let names: Vec<&'link [u8]> = undefined.iter().map(|&index| globals[index].name()).collect();
    // Search the inputs lazily, only if classification actually asks about a section marker.
    let mut marker_names = Vec::new();
    for &name in &names {
        let physical = inputs.phys_start_stop.then(|| phys_start_stop_target(name)).flatten();
        marker_names.extend([start_stop_target(name), physical, startof_sizeof_target(name)].into_iter().flatten());
    }
    let rules = bind::Rules {
        reserved: bald_elf_reserved_symbols::Policy {
            // The form of the target's relocation records names the bounds of its IRELATIVE table (`__rel_iplt_*` or `__rela_iplt_*`).
            arch: (inputs.files.iter()).find_map(|file| Arch::from_machine(file.e_machine)),
            lld: inputs.symbols.ld_lld,
            standard: inputs.standard_symbols,
            tls: names.contains(&&b"_TLS_MODULE_BASE_"[..])
                && inputs.files.iter().any(|f| f.sections.iter().any(|s| s.sh_flags & bald_elf_types::SHF_TLS != 0)),
        },
        header_start: HEADER_START,
        scripted: inputs.script_layout.is_some(),
        shared: inputs.shared,
        magic: inputs.magic,
        dynamic: inputs.dynamic,
        pic: inputs.pic,
        relocatable: inputs.relocatable,
        no_undefined: inputs.no_undefined,
        unresolved: inputs.unresolved,
        undef_action: inputs.undef_action,
        symbols: inputs.symbols,
        phys_start_stop: inputs.phys_start_stop,
        standard_symbols: inputs.standard_symbols,
    };
    if !inputs.symbols.ld_lld {
        reference_lost_strong(globals, &undefined, inputs.files, inputs.discarded, inputs.relocatable);
    }
    let mut around = around::Around::new(par, inputs, &names, &marker_names);
    let mut out = UndefinedClassification {
        start_stop_defined: Vec::new(),
        strong_dynamic_references: Vec::new(),
        start_stop_renamed: Vec::new(),
        tls_candidates: Vec::new(),
        absolute_defined: Vec::new(),
    };
    bind::bind_all(&rules, &mut around, globals, &undefined, &mut out);
    out
}

/// Only unmatched lost strong definitions need this scan. Batch their uses
/// so an ODR violation with many missing members remains linear in input size.
/// A weak use counts, too: GNU ld and LLD refuse any use of a definition that
/// was dropped.
fn reference_lost_strong<'link>(
    globals: &mut [Global<'link>],
    undefined: &[usize],
    files: &[FileRef<'link>],
    discarded: &[Option<Vec<bool>>],
    relocatable: bool,
) {
    let wanted: rustc_hash::FxHashMap<&'link [u8], usize> = undefined
        .iter()
        .copied()
        .filter(|&i| globals[i].lost_copy == bald_resolve_types::LostCopy::Strong && globals[i].strong_ref().is_none())
        .map(|i| (globals[i].name(), i))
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
                    && globals[global].strong_ref().is_none()
                {
                    globals[global].set_strong_ref(Some(StrongReference::File(
                        bald_input_types::FileId::from_usize_unchecked(file),
                    )));
                }
            }
        }
    }
}
