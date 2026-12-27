//! What a name without a definition in any object is bound to.
use bald_args_elf::{SymbolPolicy, UndefAction, Unresolved};
use bald_elf_types::{Arch, STT_NOTYPE, STT_TLS};
use bald_input_types::GlobalId;
use bald_resolve_shard_state::UndefinedClassification;
use bald_resolve_types::{
    Definition, DynamicSource, Global, LostCopy, RANK_UNDEF, StrongReference, phys_start_stop_target,
    start_stop_suffix, start_stop_target, startof_sizeof_target, tls_mismatch,
};

/// The options that decide it.
#[derive(Clone, Copy)]
pub struct Rules {
    pub reserved: bald_elf_reserved_symbols::Policy,
    /// The linker may define `__ehdr_start`.
    pub header_start: bool,
    /// The link has a script.
    pub scripted: bool,
    pub shared: bool,
    pub magic: bool,
    pub dynamic: bool,
    pub pic: bool,
    pub relocatable: bool,
    pub no_undefined: bool,
    pub unresolved: Unresolved,
    pub undef_action: UndefAction,
    pub symbols: SymbolPolicy,
    pub phys_start_stop: bool,
    pub standard_symbols: bool,
}

/// What it asks about the script, the sections and the libraries of the link.
pub trait Surroundings<'link> {
    /// Some section of this name keeps it in the output.
    fn has_section(&mut self, name: &'link [u8]) -> bool;
    /// Some input section has this name, wherever the script puts it.
    fn has_input_section(&mut self, name: &'link [u8]) -> bool;
    /// The script or the default layout makes an output section of this name.
    fn has_output_section(&mut self, name: &'link [u8]) -> bool;
    /// The script gives every section of this name another one.
    fn renamed(&mut self, name: &'link [u8]) -> bool;
    /// The output section that mold's `--start-stop` spells like this.
    fn spelled(&mut self, suffix: &'link [u8]) -> Option<&'link [u8]>;
    /// The script assigns this name.
    fn assigned(&mut self, name: &'link [u8]) -> bool;
    /// Some library refers to this name.
    fn library_needs(&mut self, name: &'link [u8]) -> bool;
    /// The first library that defines the name at this position of the list.
    fn provided(&mut self, at: usize, global: &Global<'link>) -> Option<Definition>;
}

/// The candidates that nothing has defined yet, in order.
#[expect(clippy::needless_range_loop, reason = "Aeneas rejects a loop over elements here")]
pub fn pending(globals: &[Global<'_>], candidates: &[GlobalId]) -> Vec<usize> {
    let mut undefined = Vec::new();
    for at in 0..candidates.len() {
        let index = candidates[at].index();
        if is_pending(globals, index) {
            undefined.push(index);
        }
    }
    undefined
}

#[inline(always)]
fn is_pending(globals: &[Global<'_>], index: usize) -> bool {
    globals[index].rank == RANK_UNDEF && !globals[index].version_alias
}

/// Bind the globals with these numbers, in order.
#[expect(clippy::needless_range_loop, reason = "Aeneas rejects a loop over elements here")]
pub fn bind_all<'link, S: Surroundings<'link>>(
    rules: &Rules,
    around: &mut S,
    globals: &mut [Global<'link>],
    undefined: &[usize],
    out: &mut UndefinedClassification<'link>,
) {
    for at in 0..undefined.len() {
        bind_at(rules, around, at, undefined[at], globals, out);
    }
}

#[inline(always)]
fn bind_at<'link, S: Surroundings<'link>>(
    rules: &Rules,
    around: &mut S,
    at: usize,
    index: usize,
    globals: &mut [Global<'link>],
    out: &mut UndefinedClassification<'link>,
) {
    bind(rules, around, at, GlobalId::from_usize_unchecked(index), &mut globals[index], out);
}

fn bind<'link, S: Surroundings<'link>>(
    rules: &Rules,
    around: &mut S,
    at: usize,
    index: GlobalId,
    global: &mut Global<'link>,
    out: &mut UndefinedClassification<'link>,
) {
    if rules.symbols.ld_lld
        && global.lost_copy == LostCopy::Weak
        && !matches!(global.strong_ref(), Some(StrongReference::Forced | StrongReference::Expression))
    {
        global.set_strong_ref(None);
    }
    if is_image_symbol(rules, around, global.name()) {
        define_image_symbol(rules, global);
    } else if bounds_section(rules, around, global) {
        define_bound(rules, global);
        out.start_stop_defined.push(index);
    } else if let Some((suffix, section)) = bounds_spelled(rules, around, global.name()) {
        // Diagnose collected markers too; only identifier sections are GC roots.
        define_bound(rules, global);
        out.start_stop_defined.push(index);
        if section != suffix {
            out.start_stop_renamed.push((suffix, section));
        }
    } else if bounds_load_image(rules, around, global.name()) {
        // Bounds like `__start_`, but of the load image; nothing for the
        // collector to keep alive through them.
        global.def = Definition::LinkerDefined;
        if global.visibility == 0 {
            global.visibility = 3;
        }
    } else if measures_section(rules, around, global.name()) {
        // Linker-made and private to this module: hidden, never
        // exported or preempted (GNU ld PR 21593).
        global.def = Definition::LinkerDefined;
        global.visibility = 2;
        if global.name().starts_with(b".sizeof.") {
            out.absolute_defined.push(index);
        }
    } else {
        import(rules, around, at, index, global, out);
    }
}

/// Is this one of the names, such as `_end`, that the linker gives an address in the image?
fn is_image_symbol<'link, S: Surroundings<'link>>(rules: &Rules, around: &mut S, name: &'link [u8]) -> bool {
    let shared = rules.shared && (!rules.magic || rules.symbols.ld_lld);
    if !rules.header_start && name == b"__ehdr_start" {
        return false;
    }
    if rules.reserved.lld
        && !rules.reserved.standard
        && (name == b"__exidx_start" || name == b"__exidx_end")
        && around.renamed(b".ARM.exidx")
    {
        return false;
    }
    if rules.reserved.defines_image(name, rules.dynamic, shared, rules.pic) {
        return true;
    }
    // LLD has no `__etext`, but an executable still provides it to a
    // shared library that needs it, as GNU ld does (gold PR 20963).
    rules.symbols.ld_lld
        && name == b"__etext"
        && rules.standard_symbols
        && !rules.shared
        && !rules.relocatable
        && around.library_needs(name)
}

fn define_image_symbol(rules: &Rules, global: &mut Global<'_>) {
    let lld = rules.symbols.ld_lld;
    if lld && global.name() == b"_SDA_BASE_" {
        global.visibility = 2;
        global.def = Definition::Absolute { value: 0, size: 0, sym_type: STT_NOTYPE, version_name: false };
        return;
    }
    global.def = Definition::LinkerDefined;
    if is_hidden(lld, global.name(), global.visibility) {
        global.visibility = 2;
    }
}

/// Does the linker hide this name of its own?
fn is_hidden(lld: bool, name: &[u8], visibility: u8) -> bool {
    if name == b"_DYNAMIC" {
        return true;
    }
    if name == b"__tdata_start" {
        return visibility == 0;
    }
    if name == b"__ehdr_start" {
        return !lld || visibility == 0 || visibility == 3;
    }
    !lld && (name == b"__init_array_start"
        || name == b"__init_array_end"
        || name == b"__fini_array_start"
        || name == b"__fini_array_end"
        || name == b"__preinit_array_start"
        || name == b"__preinit_array_end"
        || name == b"__rel_iplt_start"
        || name == b"__rel_iplt_end"
        || name == b"__rela_iplt_start"
        || name == b"__rela_iplt_end")
}

/// `-z start-stop-visibility`: protected unless asked otherwise. The more constraining of
/// it and a reference's own (internal 1 < hidden 2 < protected 3; default 0 none) wins.
fn marker_visibility(rules: &Rules, reference: u8) -> u8 {
    let marker = rules.symbols.start_stop_visibility.unwrap_or(3);
    bald_resolve_section_names::marker_visibility(reference, marker)
}

fn define_bound(rules: &Rules, global: &mut Global<'_>) {
    global.def = Definition::LinkerDefined;
    if !rules.relocatable {
        global.visibility = marker_visibility(rules, global.visibility);
    }
}

/// Is this `__start_X` or `__stop_X` of a section in the output?
fn bounds_section<'link, S: Surroundings<'link>>(rules: &Rules, around: &mut S, global: &mut Global<'link>) -> bool {
    let Some(section) = start_stop_target(global.name()) else {
        return false;
    };
    if around.has_section(section) {
        if rules.symbols.ld_lld {
            return !around.assigned(global.name());
        }
        return true;
    }
    // ld -r leaves the bounds of a moved section undefined, as any other.
    if !rules.symbols.ld_lld && !rules.relocatable && rules.scripted && around.has_input_section(section) {
        global.visibility = marker_visibility(rules, global.visibility);
    }
    false
}

/// The suffix and section of a name that only mold's `--start-stop` defines.
fn bounds_spelled<'link, S: Surroundings<'link>>(
    rules: &Rules,
    around: &mut S,
    name: &'link [u8],
) -> Option<(&'link [u8], &'link [u8])> {
    if !rules.symbols.start_stop_all || rules.symbols.ld_lld && around.assigned(name) {
        return None;
    }
    let suffix = start_stop_suffix(name)?;
    let section = around.spelled(suffix)?;
    Some((suffix, section))
}

/// Is this `__phys_start_X` or `__phys_stop_X` of a section in the output?
fn bounds_load_image<'link, S: Surroundings<'link>>(rules: &Rules, around: &mut S, name: &'link [u8]) -> bool {
    if !rules.phys_start_stop {
        return false;
    }
    match phys_start_stop_target(name) {
        Some(section) => around.has_section(section),
        None => false,
    }
}

/// Is this `.startof.X` or `.sizeof.X` of a section in the output?
fn measures_section<'link, S: Surroundings<'link>>(rules: &Rules, around: &mut S, name: &'link [u8]) -> bool {
    if rules.relocatable {
        return false;
    }
    match startof_sizeof_target(name) {
        Some(section) => around.has_section(section) || around.has_output_section(section),
        None => false,
    }
}

/// Bind a name that the linker does not define to a library, or leave it to
/// the loader, to relaxation or to the diagnostics pass.
fn import<'link, S: Surroundings<'link>>(
    rules: &Rules,
    around: &mut S,
    at: usize,
    index: GlobalId,
    global: &mut Global<'link>,
    out: &mut UndefinedClassification<'link>,
) {
    let weak_unresolved = rules.symbols.weak_unresolved;
    let weak_ref = global.strong_ref().is_none();
    if global.visibility == 0 || rules.relocatable {
        if let Some(dynamic) = around.provided(at, global) {
            if let Definition::Dynamic { sym_type, .. } = dynamic
                && tls_mismatch(global.tls, sym_type == STT_TLS)
            {
                out.tls_candidates.push(index);
            }
            global.def = dynamic;
            if !weak_ref {
                out.strong_dynamic_references.push(index);
            }
            return;
        }
        if !weak_ref && relaxes_away(rules, global.name()) {
            global.def = Definition::DeferredUndef;
            return;
        }
        if rules.shared && left_to_loader(rules, around, global, weak_ref) {
            global.def = Definition::Dynamic {
                source: DynamicSource::UNRESOLVED,
                sym_type: global.unresolved_type(),
                size: 0,
                weak: weak_ref || weak_unresolved,
            };
            if weak_unresolved {
                global.set_strong_ref(None);
            } else if !weak_ref || global.lost_copy == LostCopy::Weak {
                out.strong_dynamic_references.push(index);
            }
            return;
        }
    }
    if weak_unresolved {
        // gold: what nothing defines is a weak reference.
        global.set_strong_ref(None);
    }
}

/// Is this the resolver of a TLS sequence, whose calls relaxation should remove?
fn relaxes_away(rules: &Rules, name: &[u8]) -> bool {
    !rules.shared && !waives_undefined(rules) && is_tls_resolver(rules, name)
}

/// LLD settles it to zero, as any other, when undefined symbols are
/// waived. Only warned about, it stays deferred: relaxation that
/// consumes every reference leaves nothing to warn about.
fn waives_undefined(rules: &Rules) -> bool {
    rules.symbols.ld_lld
        && (matches!(rules.undef_action, UndefAction::ReportOnly)
            || matches!(rules.unresolved, Unresolved::IgnoreAll | Unresolved::IgnoreInObjectFiles))
}

/// i386 spells it with three underscores; s390x calls `__tls_get_offset`.
fn is_tls_resolver(rules: &Rules, name: &[u8]) -> bool {
    if name == b"__tls_get_offset" {
        return matches!(rules.reserved.arch, Some(Arch::S390x));
    }
    name == b"__tls_get_addr" || name == b"___tls_get_addr"
}

/// Does a shared library leave this name for the loader to find?
fn left_to_loader<'link, S: Surroundings<'link>>(
    rules: &Rules,
    around: &mut S,
    global: &Global<'link>,
    weak_ref: bool,
) -> bool {
    let lld = rules.symbols.ld_lld;
    if !lld && global.lost_copy == LostCopy::Strong && weak_ref {
        return false;
    }
    // `-z nodynamic-undefined-weak`: a weak reference nothing
    // defines is settled to zero here, not left for the loader.
    if weak_ref && matches!(rules.symbols.dynamic_undefined_weak, Some(false)) {
        return false;
    }
    if rules.relocatable {
        return true;
    }
    // A versioned reference names a version no provider defined,
    // so it cannot become an import (its verneed has no file). A
    // relocatable output keeps it undefined, versioned, as ld does.
    if bald_byte_search::find(b'@', global.name()).is_some() {
        return false;
    }
    if !weak_ref && refuses_undefined(rules) {
        return false;
    }
    if !rules.scripted || lld || weak_ref {
        return true;
    }
    !bounds_renamed(around, global.name())
}

/// `-z defs` (sparing weak references) and report-all refuse undefined symbols
/// unless waived or only warned about; the rest are the loader's, as in ld and lld.
fn refuses_undefined(rules: &Rules) -> bool {
    if !matches!(rules.undef_action, UndefAction::Fail) {
        return false;
    }
    match rules.unresolved {
        Unresolved::ReportAll | Unresolved::IgnoreInSharedLibs => true,
        Unresolved::IgnoreAll | Unresolved::IgnoreInObjectFiles => false,
        Unresolved::Default => rules.no_undefined && !rules.symbols.weak_unresolved,
    }
}

/// Is this `__start_X` or `__stop_X` of a section that the script renames?
fn bounds_renamed<'link, S: Surroundings<'link>>(around: &mut S, name: &'link [u8]) -> bool {
    match start_stop_target(name) {
        Some(section) => around.renamed(section),
        None => false,
    }
}
