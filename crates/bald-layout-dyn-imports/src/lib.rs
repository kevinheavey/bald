pub mod protected;

use anyhow::{Result, bail};
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

use bald_elf_types::{Arch, STT_FUNC, STT_GNU_IFUNC, STT_NOTYPE, STT_OBJECT, STT_TLS};
use bald_input_types::{DsoId, FileRef, GlobalId};
use bald_layout_dyn_select::{EffectiveDynamic, RefFlags};
use bald_layout_types::{CopyRelocation, GlobalSet, PltSlotId};
use bald_resolve_types::{Definition, Resolution};

use bald_layout_dyn_strings::base::dynamic_metadata;

struct ImportCandidate<'a> {
    name: &'a [u8],
    symbol_type: u8,
    size: u64,
    flags: RefFlags,
    /// A shared library defines it (not a preemptible export of ours).
    is_import: bool,
}

#[derive(Clone, Copy)]
pub struct ImportPolicy<'a> {
    pub retained_dsos: &'a [DsoId],
    pub ignore_data_address_equality: bool,
    pub ignore_function_address_equality: bool,
    pub arch: Arch,
    pub shared: bool,
    pub pie: bool,
    pub lld: bool,
    pub noinhibit_exec: bool,
    pub diagnostics: Option<&'a bald_args_diagnostics::Diagnostics>,
}

pub struct ClassifiedImports {
    pub recovered_direct: Vec<GlobalId>,
    pub plt_syms: Vec<GlobalId>,
    pub canonical_plts: GlobalSet,
    pub glob_dat: Vec<GlobalId>,
    pub copies: Vec<CopyRelocation>,
    pub abs_imports: Vec<GlobalId>,
}

/// How one import is classified; decided per import in parallel, then
/// assembled in import order.
enum Outcome {
    Skip,
    Got,
    Import { got: bool, slot: Slot },
    Untyped { got: bool, slot: Slot },
}

enum Slot {
    RecoveredDirect { plt_call: bool },
    None,
    Plt { canonical: bool },
    Copy,
    AbsImport,
}

/// What every import's classification reads.
#[derive(Clone, Copy)]
struct Inputs<'a, 'link> {
    files: &'a [FileRef<'a>],
    dsos: &'a [bald_dynamic::SharedObject<'link>],
    resolution: &'a Resolution<'link>,
    policy: ImportPolicy<'a>,
    import_flags: &'a bald_layout_dyn_select::ImportFlags,
    effective: &'a FxHashMap<GlobalId, EffectiveDynamic>,
    weak_aliases: &'a bald_dso_aliases::StrongAliases<'link>,
    canonical_ifunc_word: bool,
    canonical_function_word: bool,
}

/// Only weak references need the name, and the library that defines it was left out.
fn unbound_weak(def: &Definition, effective: &FxHashMap<GlobalId, EffectiveDynamic>, global: GlobalId) -> bool {
    matches!(def, Definition::Dynamic { weak: true, .. })
        && effective.get(&global).is_some_and(|metadata| metadata.source.dso().is_none())
}

/// `ImportKind::NotextDirect`: a copy or canonical PLT entry but for a
/// protected symbol, whose word stays symbolic.
#[inline(always)]
fn notext_flags(par: &bald_par::Par, inputs: &Inputs<'_, '_>, global: GlobalId, mut flags: RefFlags) -> RefFlags {
    if flags.0 & RefFlags::NOTEXT_DIRECT != 0
        && !is_protected(
            par,
            inputs.dsos,
            inputs.resolution,
            inputs.effective,
            global,
            inputs.policy,
            inputs.weak_aliases,
        )
    {
        flags.set(RefFlags::DIRECT);
    }
    flags
}

/// GNU ld's RISC-V and SPARC executables point a writable word at a
/// library's IFUNC through a canonical PLT entry: glibc's loader would call
/// the resolver plus the word's addend.
#[inline(always)]
fn ifunc_word_flags(inputs: &Inputs<'_, '_>, global: GlobalId, mut flags: RefFlags) -> RefFlags {
    if inputs.canonical_ifunc_word
        && flags.0 & (RefFlags::ABS_REF | RefFlags::DIRECT) == RefFlags::ABS_REF
        && dso_ifunc(inputs.dsos, inputs.resolution, inputs.effective, global)
    {
        flags.set(RefFlags::DIRECT);
    }
    flags
}

/// How one import is reached, from all uses of it.
#[inline(always)]
fn outcome(par: &bald_par::Par, inputs: &Inputs<'_, '_>, global: GlobalId) -> Result<Outcome> {
    let flags = notext_flags(par, inputs, global, inputs.import_flags[&global]);
    let flags = ifunc_word_flags(inputs, global, flags);
    provided_outcome(par, inputs, global, flags)
}

#[inline(always)]
fn provided_outcome(
    par: &bald_par::Par,
    inputs: &Inputs<'_, '_>,
    global_index: GlobalId,
    flags: RefFlags,
) -> Result<Outcome> {
    let resolution = inputs.resolution;
    let global = &resolution.globals[global_index.index()];
    // A weak reference that no retained library answers (the
    // --as-needed one defining it was left out) is unbound. A
    // version requirement needs a library to record it against, so
    // an unbound `name@VER` is an error even when weak, as in lld
    // and GNU ld; otherwise an executable treats it as if nothing
    // defined it.
    let weak_undef = matches!(global.def, Definition::WeakUndef);
    let unbound_weak = unbound_weak(&global.def, inputs.effective, global_index);
    let versioned = (unbound_weak || weak_undef) && global.name().contains(&b'@');
    if versioned {
        return Err(no_provider(global.name()));
    }
    let missing = !inputs.policy.lld && !inputs.policy.shared && weak_undef && global.strong_ref().is_some();
    if missing {
        return Ok(Outcome::Import {
            got: flags.got(),
            slot: if flags.plt_call() { Slot::Plt { canonical: false } } else { Slot::None },
        });
    }
    let undefined = weak_undef
        && (global.strong_ref().is_none() || inputs.policy.lld || !inputs.policy.arch.is_x86_family())
        || (unbound_weak && !inputs.policy.shared);
    if undefined {
        // An executable calling a weak name the loader may still
        // bind gets a PLT entry for the call, as with ld and lld. It
        // is not canonical: the symbol's link-time value stays 0, so
        // `if (&hook)` still reads the loader's answer.
        let word = inputs.policy.pie
            && inputs.policy.arch == Arch::X86
            && flags.direct()
            && flags.abs_ref()
            && !flags.plt_call();
        if word {
            return Ok(Outcome::Import { got: flags.got(), slot: Slot::AbsImport });
        }
        let call = !inputs.policy.shared && (flags.direct() || flags.plt_call());
        if call {
            return Ok(Outcome::Import { got: flags.got(), slot: Slot::Plt { canonical: false } });
        }
        return Ok(if flags.got() { Outcome::Got } else { Outcome::Skip });
    }
    match import_kind(inputs, global_index, flags) {
        Some(kind) => typed_outcome(par, inputs, global_index, flags, kind),
        None => Ok(Outcome::Skip),
    }
}

#[cold]
fn no_provider(name: &[u8]) -> anyhow::Error {
    let name = String::from_utf8_lossy(name);
    bald_error::resolution(format!("undefined symbol: {name} (no needed library provides it)"))
}

/// What the definition of an import says of it.
#[derive(Clone, Copy)]
struct Kind {
    symbol_type: u8,
    size: u64,
    is_import: bool,
    untyped: bool,
}

#[inline(always)]
fn import_kind(inputs: &Inputs<'_, '_>, global: GlobalId, flags: RefFlags) -> Option<Kind> {
    let resolution = inputs.resolution;
    if let Some(metadata) = dynamic_metadata(global, resolution, inputs.effective) {
        // GNU warns only for a provided untyped definition with no PLT call.
        let untyped = !inputs.policy.lld
            && metadata.source.dso().is_some()
            && !flags.plt_call()
            && metadata.sym_type == STT_NOTYPE
            && metadata.size == 0;
        return Some(Kind { symbol_type: metadata.sym_type, size: metadata.size, is_import: true, untyped });
    }
    let (symbol_type, size) = match resolution.globals[global.index()].def {
        Definition::Section(reference) => {
            let symbol = &inputs.files[reference.file.index()].symbols[reference.sym.index()];
            (symbol.sym_type(), symbol.st_size)
        }
        Definition::Common { size, .. } => (STT_OBJECT, size),
        // A script or --defsym symbol a shared library
        // exports is as interposable as an object's: its GOT slot is the
        // loader's to fill.
        Definition::LinkerDefined | Definition::Absolute { .. } => (STT_NOTYPE, 0),
        Definition::WeakUndef
        | Definition::DeferredUndef
        | Definition::Dynamic { .. }
        | Definition::DiscardedCommon { .. } => return None,
    };
    Some(Kind { symbol_type, size, is_import: false, untyped: false })
}

#[inline(always)]
fn typed_outcome(
    par: &bald_par::Par,
    inputs: &Inputs<'_, '_>,
    global_index: GlobalId,
    mut flags: RefFlags,
    kind: Kind,
) -> Result<Outcome> {
    let Kind { symbol_type, is_import, untyped, .. } = kind;
    let word_only = inputs.canonical_function_word && flags.abs_ref() && !flags.direct();
    if inputs.canonical_function_word && is_import && symbol_type == STT_FUNC && flags.abs_ref() {
        flags.set(RefFlags::DIRECT);
    }
    if inputs.policy.shared {
        flags = library_flags(inputs, global_index, kind, flags);
    }
    if flags.tls() {
        return Ok(Outcome::Skip);
    }
    let slot = import_slot(par, inputs, global_index, kind, flags, word_only)?;
    Ok(if untyped { Outcome::Untyped { got: flags.got(), slot } } else { Outcome::Import { got: flags.got(), slot } })
}

/// The uses that a shared library leaves to the loader. GNU ld binds the library's own protected
/// symbols in the library itself.
fn library_flags(inputs: &Inputs<'_, '_>, global: GlobalId, kind: Kind, mut flags: RefFlags) -> RefFlags {
    let resolution = inputs.resolution;
    let own = !inputs.policy.lld && !kind.is_import && resolution.globals[global.index()].visibility() == 3;
    if !own {
        return flags;
    }
    if kind.symbol_type == STT_OBJECT || kind.symbol_type == STT_FUNC && inputs.policy.arch.is_x86_family() {
        flags.0 &= !RefFlags::GOT;
    }
    if kind.symbol_type == STT_FUNC {
        flags.0 &= !RefFlags::PLT_CALL;
    }
    flags
}

/// The slot that these uses of an import need, apart from its word in the GOT.
#[inline(always)]
fn import_slot(
    par: &bald_par::Par,
    inputs: &Inputs<'_, '_>,
    global: GlobalId,
    kind: Kind,
    flags: RefFlags,
    word_only: bool,
) -> Result<Slot> {
    let resolution = inputs.resolution;
    let Kind { symbol_type, is_import, .. } = kind;
    let needs_copy = flags.0 & RefFlags::TEXT_WORD != 0
        && !(!inputs.policy.lld && protected::gnu(inputs.policy.arch).copy_with_warning)
        && is_import
        && !(inputs.policy.lld && inputs.policy.ignore_data_address_equality && symbol_type == STT_OBJECT);
    if needs_copy {
        refuse_protected_text_word(
            par,
            inputs.dsos,
            resolution,
            inputs.effective,
            global,
            inputs.policy,
            inputs.weak_aliases,
        )?;
    }
    if inputs.policy.shared {
        classify_shared(resolution.globals[global.index()].name(), symbol_type, is_import, flags)
    } else {
        executable_slot(par, inputs, global, kind, flags, word_only)
    }
}

#[inline(always)]
fn executable_slot(
    par: &bald_par::Par,
    inputs: &Inputs<'_, '_>,
    global: GlobalId,
    Kind { symbol_type, size, is_import, .. }: Kind,
    flags: RefFlags,
    word_only: bool,
) -> Result<Slot> {
    let resolution = inputs.resolution;
    let r12_plt = inputs.policy.pie && inputs.policy.arch.is_sh4() && !flags.direct();
    if r12_plt {
        // An SH-4 PIE's PLT reaches its slots through r12, which only
        // PIC callers set up, so no address may lead into it: an
        // address is a symbolic dynamic relocation instead (mold's
        // DYNREL), and a call gets an ordinary PLT entry.
        let word = (flags.abs_ref() || flags.size()) && is_import;
        return Ok(if flags.plt_call() {
            Slot::Plt { canonical: false }
        } else if word {
            Slot::AbsImport
        } else {
            Slot::None
        });
    }
    let used = flags.direct() || flags.plt_call() || flags.abs_ref();
    if !used {
        // A SIZE relocation alone names it: the loader reads the
        // definition's size, wherever that lives.
        let size_only = flags.size() && is_import;
        return Ok(if size_only { Slot::AbsImport } else { Slot::None });
    }
    let ebx_plt = inputs.policy.pie && inputs.policy.arch == Arch::X86 && flags.direct();
    let warns = inputs.policy.lld && inputs.policy.noinhibit_exec && !inputs.policy.ignore_data_address_equality;
    let name = resolution.globals[global.index()].name();
    match classify_executable(ImportCandidate { name, symbol_type, size, flags, is_import }, &inputs.policy)? {
        // An i386 PIE's PLT entries require %ebx. The scanner
        // leaves PC32 imports to the loader; remaining direct
        // demands (PC16/PC8/GOTOFF) cannot use that path or PLT.
        Slot::Plt { .. } if ebx_plt => Err(needs_pie_code(name)),
        Slot::Copy if warns => copy_unless_protected(par, inputs, global, flags),
        Slot::Plt { canonical: true } => canonical_unless_protected(par, inputs, (global, flags, word_only)),
        slot @ (Slot::RecoveredDirect { .. } | Slot::None | Slot::Plt { .. } | Slot::Copy | Slot::AbsImport) => {
            Ok(slot)
        }
    }
}

#[cold]
fn needs_pie_code(name: &[u8]) -> anyhow::Error {
    let name = String::from_utf8_lossy(name);
    anyhow::anyhow!("symbol '{name}' cannot be preempted; recompile with -fPIE")
}

/// Under `--noinhibit-exec`, LLD warns of protected data and leaves its address to the loader.
fn copy_unless_protected(
    par: &bald_par::Par,
    inputs: &Inputs<'_, '_>,
    global: GlobalId,
    flags: RefFlags,
) -> Result<Slot> {
    let resolution = inputs.resolution;
    if !is_protected(par, inputs.dsos, resolution, inputs.effective, global, inputs.policy, inputs.weak_aliases) {
        return Ok(Slot::Copy);
    }
    recover_direct(inputs.policy, flags, protected_data(resolution.globals[global.index()].name()))
}

#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn classify<'link>(
    par: &bald_par::Par,
    files: &[FileRef],
    dsos: &[bald_dynamic::SharedObject<'link>],
    resolution: &Resolution<'link>,
    policy: ImportPolicy<'_>,
    import_flags: &bald_layout_dyn_select::ImportFlags,
    import_order: &[GlobalId],
    effective: &FxHashMap<GlobalId, EffectiveDynamic>,
) -> Result<ClassifiedImports> {
    let weak_aliases = bald_dso_aliases::StrongAliases::default();
    // The target and output policy is constant across all imports.
    let canonical_ifunc_word = !policy.shared
        && !policy.pie
        && (!policy.lld && (policy.arch.is_riscv() || policy.arch.is_arm()) || policy.arch == Arch::Sparc64);
    let canonical_function_word = !policy.shared
        && !policy.pie
        && !policy.lld
        && (policy.arch.is_aarch64()
            || policy.arch.is_arm()
            || policy.arch.is_riscv()
            || matches!(policy.arch, Arch::S390x | Arch::Sparc64 | Arch::M68k)
            || policy.arch.is_sh4());
    let inputs = Inputs {
        files,
        dsos,
        resolution,
        policy,
        import_flags,
        effective,
        weak_aliases: &weak_aliases,
        canonical_ifunc_word,
        canonical_function_word,
    };
    // Each import needs two hash lookups: classify in parallel, assemble serially.
    let outcomes: Vec<Result<Outcome>> =
        par.iter(import_order).map_par(|par, &global_index| outcome(par, &inputs, global_index)).collect();
    assemble(files, resolution, policy.diagnostics, import_order, outcomes)
}

/// How many imports get a PLT entry, for one allocation.
fn plt_count(outcomes: &[Result<Outcome>]) -> usize {
    outcomes
        .iter()
        .filter(|outcome| {
            matches!(
                outcome,
                Ok(Outcome::Import { slot: Slot::Plt { .. } | Slot::RecoveredDirect { plt_call: true }, .. }
                    | Outcome::Untyped { slot: Slot::Plt { .. } | Slot::RecoveredDirect { plt_call: true }, .. })
            )
        })
        .count()
}

/// The tables of all imports, in import order.
fn assemble(
    files: &[FileRef],
    resolution: &Resolution<'_>,
    diagnostics: Option<&bald_args_diagnostics::Diagnostics>,
    import_order: &[GlobalId],
    outcomes: Vec<Result<Outcome>>,
) -> Result<ClassifiedImports> {
    let mut imports = ClassifiedImports {
        recovered_direct: Vec::new(),
        plt_syms: Vec::new(),
        canonical_plts: GlobalSet::default(),
        glob_dat: Vec::new(),
        copies: Vec::new(),
        abs_imports: Vec::new(),
    };
    let mut canonical = Vec::new();
    imports.plt_syms.reserve(plt_count(&outcomes));
    let globals = resolution.globals.len();
    for (&global_index, outcome) in import_order.iter().zip(outcomes) {
        let outcome = match outcome {
            Ok(outcome) => outcome,
            Err(error) => return Err(referenced(files, resolution, global_index, error)),
        };
        if matches!(outcome, Outcome::Untyped { .. }) {
            warn_untyped(diagnostics, resolution, global_index);
        }
        let (got, slot) = match outcome {
            Outcome::Skip => continue,
            Outcome::Got => (true, Slot::None),
            Outcome::Import { got, slot } | Outcome::Untyped { got, slot } => (got, slot),
        };
        file_import(&mut imports, &mut canonical, global_index, got, slot)?;
    }
    imports.canonical_plts = GlobalSet::from_indices(canonical, globals);
    Ok(imports)
}

#[cold]
fn warn_untyped(
    diagnostics: Option<&bald_args_diagnostics::Diagnostics>,
    resolution: &Resolution<'_>,
    global: GlobalId,
) {
    if let Some(diagnostics) = diagnostics {
        let name = String::from_utf8_lossy(resolution.globals[global.index()].name());
        diagnostics.warn(format_args!("type and size of dynamic symbol `{name}' are not defined"));
    }
}

/// Enter one import in the tables that its uses ask for. `canonical` gets
/// those whose PLT entry is their address.
#[inline(always)]
fn file_import(
    imports: &mut ClassifiedImports,
    canonical: &mut Vec<GlobalId>,
    global: GlobalId,
    got: bool,
    slot: Slot,
) -> Result<()> {
    if got {
        imports.glob_dat.push(global);
    }
    // Recovery can also request a noncanonical PLT entry. Consume
    // the recovery here so only a PLT decision reaches slot allocation.
    let address = match slot {
        Slot::RecoveredDirect { plt_call } => {
            imports.recovered_direct.push(global);
            imports.abs_imports.push(global);
            if !plt_call {
                return Ok(());
            }
            false
        }
        Slot::None => return Ok(()),
        Slot::Plt { canonical } => canonical,
        Slot::Copy => {
            imports.copies.push(CopyRelocation { global, duplicate: false, readonly: false, weak: false, address: 0 });
            return Ok(());
        }
        Slot::AbsImport => {
            imports.abs_imports.push(global);
            return Ok(());
        }
    };
    if PltSlotId::try_from_usize(imports.plt_syms.len()).is_none() {
        return Err(bald_error::unsupported("too many PLT slots"));
    }
    imports.plt_syms.push(global);
    if address {
        canonical.push(global);
    }
    Ok(())
}

/// GNU ld refuses an executable's read-only absolute word naming a library's
/// protected symbol (`ImportKind::TextWord`) as it would the copy such a word
/// asks for without `-z notext`, also where the word is a text relocation:
/// under `-z nocopyreloc`, and in a PIE on AArch64. lld links it.
#[cold]
fn refuse_protected_text_word<'link>(
    par: &bald_par::Par,
    dsos: &[bald_dynamic::SharedObject<'link>],
    resolution: &Resolution<'link>,
    effective: &FxHashMap<GlobalId, EffectiveDynamic>,
    global_index: GlobalId,
    policy: ImportPolicy<'_>,
    weak_aliases: &bald_dso_aliases::StrongAliases<'link>,
) -> Result<()> {
    if let Some((dso, name)) =
        { protected_symbol(par, dsos, resolution, effective, global_index, policy, weak_aliases) }
    {
        bail!(
            "copy relocation against non-copyable protected symbol `{}' in {}",
            String::from_utf8_lossy(name),
            dso.name
        );
    }
    Ok(())
}

/// The shared library defining `global_index`, and its definition there.
#[cold]
fn dso_def<'d, 'link>(
    dsos: &'d [bald_dynamic::SharedObject<'link>],
    resolution: &Resolution,
    effective: &FxHashMap<GlobalId, EffectiveDynamic>,
    global_index: GlobalId,
) -> Option<(&'d bald_dynamic::SharedObject<'link>, &'link bald_dso_definitions::DsoSym<'link>)> {
    let name = resolution.globals[global_index.index()].name();
    let source = dynamic_metadata(global_index, resolution, effective)?.source;
    let dso = &dsos[source.dso()?.index()];
    Some((dso, *dso.definition(name)?))
}

/// The shared library defining `global_index` if it defines it protected.
#[cold]
fn protected_dso<'d, 'link>(
    par: &bald_par::Par,
    dsos: &'d [bald_dynamic::SharedObject<'link>],
    resolution: &Resolution<'link>,
    effective: &FxHashMap<GlobalId, EffectiveDynamic>,
    global_index: GlobalId,
    policy: ImportPolicy<'_>,
    weak_aliases: &bald_dso_aliases::StrongAliases<'link>,
) -> Option<&'d bald_dynamic::SharedObject<'link>> {
    protected_symbol(par, dsos, resolution, effective, global_index, policy, weak_aliases).map(|(dso, _)| dso)
}

#[cold]
fn is_protected<'link>(
    par: &bald_par::Par,
    dsos: &[bald_dynamic::SharedObject<'link>],
    resolution: &Resolution<'link>,
    effective: &FxHashMap<GlobalId, EffectiveDynamic>,
    global_index: GlobalId,
    policy: ImportPolicy<'_>,
    weak_aliases: &bald_dso_aliases::StrongAliases<'link>,
) -> bool {
    protected_symbol(par, dsos, resolution, effective, global_index, policy, weak_aliases).is_some()
}

#[cold]
fn protected_symbol<'d, 'link>(
    par: &bald_par::Par,
    dsos: &'d [bald_dynamic::SharedObject<'link>],
    resolution: &Resolution<'link>,
    effective: &FxHashMap<GlobalId, EffectiveDynamic>,
    global_index: GlobalId,
    policy: ImportPolicy<'_>,
    weak_aliases: &bald_dso_aliases::StrongAliases<'link>,
) -> Option<(&'d bald_dynamic::SharedObject<'link>, &'link [u8])> {
    let global = &resolution.globals[global_index.index()];
    let provider = dynamic_metadata(global_index, resolution, effective)?.source.dso()?;
    let dso = &dsos[provider.index()];
    let symbol = *dso.definition(global.name())?;
    let (name, symbol) = if symbol.protected {
        (global.name(), symbol)
    } else if !policy.lld && !policy.shared && symbol.weak && symbol.sym_type == STT_OBJECT {
        weak_aliases.find(par, dsos, provider, symbol)?
    } else {
        return None;
    };
    (symbol.protected
        && (policy.lld
            || policy
                .retained_dsos
                .iter()
                .rev()
                .filter_map(|id| dsos[id.index()].defs.get(name))
                .find(|symbol| symbol.version.is_some())
                .is_none_or(|symbol| symbol.protected)))
    .then_some((dso, name))
}

/// Whether a shared library defines `global_index` as an IFUNC it does
/// not bind locally.
#[cold]
fn dso_ifunc(
    dsos: &[bald_dynamic::SharedObject<'_>],
    resolution: &Resolution,
    effective: &FxHashMap<GlobalId, EffectiveDynamic>,
    global_index: GlobalId,
) -> bool {
    dso_def(dsos, resolution, effective, global_index)
        .is_some_and(|(_, symbol)| symbol.sym_type == STT_GNU_IFUNC && !symbol.protected)
}

#[cold]
fn protected_address(name: &[u8], library: &str) -> String {
    let name = String::from_utf8_lossy(name);
    format!(
        "cannot preempt symbol `{name}': non-PIC code takes the address of a protected function in {library} \
         (recompile with -fPIC)"
    )
}

#[cold]
fn protected_data(name: &[u8]) -> String {
    format!("cannot preempt protected data symbol `{}`", String::from_utf8_lossy(name))
}

/// A protected function binds locally in its library. Address-taking code
/// must not publish a different PLT address; call-only references can use an
/// ordinary entry. LLD's explicit address-equality waiver remains available.
fn canonical_unless_protected(
    par: &bald_par::Par,
    inputs: &Inputs<'_, '_>,
    (global_index, flags, word_only): (GlobalId, RefFlags, bool),
) -> Result<Slot> {
    let resolution = inputs.resolution;
    let name = resolution.globals[global_index.index()].name();
    let Some(dso) =
        protected_dso(par, inputs.dsos, resolution, inputs.effective, global_index, inputs.policy, inputs.weak_aliases)
    else {
        return Ok(Slot::Plt { canonical: true });
    };
    if inputs.policy.lld && inputs.policy.ignore_function_address_equality {
        return Ok(Slot::Plt { canonical: true });
    }
    if word_only && flags.0 & RefFlags::TEXT_WORD == 0 {
        return Ok(if flags.plt_call() { Slot::Plt { canonical: false } } else { Slot::AbsImport });
    }
    if !takes_address(flags, inputs.policy.arch) {
        return Ok(Slot::Plt { canonical: false });
    }
    recover_direct(inputs.policy, flags, protected_address(name, &dso.name))
}

fn classify_shared(name: &[u8], symbol_type: u8, is_import: bool, flags: RefFlags) -> Result<Slot> {
    if flags.plt_call() || flags.direct() {
        if symbol_type == STT_OBJECT && flags.direct() {
            bail!(
                "direct reference to interposable data symbol `{}` cannot be used when making a \
                 shared object (recompile with -fPIC, or bind it locally with -Bsymbolic or a \
                 version script)",
                String::from_utf8_lossy(name)
            );
        }
        Ok(Slot::Plt { canonical: false })
    } else if (flags.abs_ref() || flags.size()) && is_import {
        Ok(Slot::AbsImport)
    } else {
        Ok(Slot::None)
    }
}

fn classify_executable(candidate: ImportCandidate<'_>, policy: &ImportPolicy<'_>) -> Result<Slot> {
    let arch = policy.arch;
    let thread_local = candidate.is_import && candidate.symbol_type == STT_TLS && candidate.flags.direct();
    if thread_local {
        return recover_direct(*policy, candidate.flags, direct_thread_local(candidate.name));
    }
    // ppc64 code reaches data through `.toc` pointers, and ppc32 `-fPIC`
    // code through `.got2` ones, which take symbolic relocations as a GOT
    // would; only a direct access needs a copy (GNU ld and mold agree).
    // Elsewhere a scanner that marks read-only words Direct leaves AbsRef
    // alone for a word in writable data, which the loader fills by name as
    // lld and GNU ld have it: no copy, so a protected or size-less object
    // is no obstacle and the pointer is the library's own.
    let pointers = arch.is_ppc64() || arch == Arch::Ppc32;
    let symbolic_words = pointers || arch.is_x86_family() || symbolic_writable_words(arch);
    let copied = candidate.flags.direct() || (candidate.flags.abs_ref() && !symbolic_words);
    // GNU ld copies a sized symbol without a type too, unless code calls it.
    // lld refuses that.
    let untyped = candidate.is_import
        && candidate.symbol_type == STT_NOTYPE
        && candidate.size != 0
        && candidate.flags.direct()
        && !candidate.flags.plt_call()
        && !policy.lld;
    let copied = untyped || candidate.symbol_type == STT_OBJECT && copied;
    let descriptors = arch == Arch::Ppc64V1 || (pointers && !candidate.flags.direct());
    let writable = !candidate.flags.direct()
        && (arch.is_x86_family() || symbolic_writable_words(arch) && candidate.flags.abs_ref());
    if copied {
        let empty = candidate.size == 0 && policy.lld;
        if empty { Err(empty_copy(candidate.name)) } else { Ok(Slot::Copy) }
    } else if descriptors {
        // ELFv1 function pointers are descriptors, not call stubs. Other
        // PowerPC writable pointer words remain loader-bound; read-only
        // direct ELFv2 references use the TOC-independent canonical twin.
        Ok(if candidate.flags.plt_call() { Slot::Plt { canonical: false } } else { Slot::None })
    } else if writable {
        // GNU ld's x86 rule, and lld's on every target: a pointer in
        // writable data is no reason for a canonical stub (that would break
        // pointer equality with a DSO binding its protected functions
        // locally); it stays a symbolic dynamic relocation, and a call gets
        // an ordinary PLT entry. An i386 PIE's every absolute word is one of
        // these: its PLT entries jump through %ebx, which only its own PIC
        // callers set up. The other scanners record a read-only site as
        // Direct too, which keeps its canonical stub.
        Ok(if candidate.flags.plt_call() { Slot::Plt { canonical: false } } else { Slot::AbsImport })
    } else {
        let unknown = candidate.is_import
            && candidate.symbol_type == STT_NOTYPE
            && candidate.flags.direct()
            && !candidate.flags.plt_call()
            && !(arch == Arch::M68k || arch.is_sh4());
        if unknown {
            // Neither a function, whose canonical PLT entry would stand in
            // for it, nor an object to copy: a PLT entry would hand the code
            // its stub's bytes for the data. lld refuses it too (GNU ld
            // copies zero bytes). m68k and SH-4 non-PIC code calls through
            // absolute addresses, which GNU ld (and so bald) accepts.
            return recover_direct(*policy, candidate.flags, direct_untyped(candidate.name));
        }
        // Address-taking references need a process-wide canonical stub. GNU's
        // RISC-V, LoongArch, s390x, m68k and SH-4 backends publish one for
        // every reference from a non-PIE executable, a call or GOT load too,
        // which gives the function two addresses once its library compares
        // a hidden alias (GNU ld PR 34151); Bald does not.
        Ok(Slot::Plt { canonical: takes_address(candidate.flags, arch) })
    }
}

#[cold]
fn direct_thread_local(name: &[u8]) -> String {
    let name = String::from_utf8_lossy(name);
    format!("cannot refer directly to shared thread-local symbol `{name}' from an executable (recompile with -fPIC)")
}

#[cold]
fn direct_untyped(name: &[u8]) -> String {
    let name = String::from_utf8_lossy(name);
    format!(
        "cannot refer directly to `{name}', which its shared library defines without a type, from an executable \
         (recompile with -fPIC)"
    )
}

#[cold]
fn empty_copy(name: &[u8]) -> anyhow::Error {
    let name = String::from_utf8_lossy(name);
    anyhow::anyhow!("cannot copy-relocate zero-sized object {name} from a shared library")
}

/// Does an executable's reference take an import's address, so that only a
/// canonical PLT entry can stand for a function? An absolute one does, and
/// on x86-64 a PC-relative one that is not a call (`lea f(%rip)`): lld
/// makes that entry canonical, where GNU ld refuses a PIE.
fn takes_address(flags: RefFlags, arch: Arch) -> bool {
    flags.abs_ref() || arch.is_x86_64() && flags.direct()
}

/// Targets whose scanners mark an executable's word in read-only data as
/// Direct, so a reference that is only AbsRef sits in writable data
/// (bald_reloc::plain_plts names the same set, with ppc32).
fn symbolic_writable_words(arch: Arch) -> bool {
    matches!(arch, Arch::S390x | Arch::Sparc64 | Arch::M68k)
        || arch.is_aarch64()
        || arch.is_loongarch()
        || arch.is_riscv()
        || arch.is_arm()
        || arch.is_sh4()
}

#[cold]
fn recover_direct(policy: ImportPolicy<'_>, flags: RefFlags, message: String) -> Result<Slot> {
    if policy.lld && policy.noinhibit_exec {
        if let Some(diagnostics) = policy.diagnostics {
            diagnostics.warn(format_args!("{message}"));
        }
        Ok(Slot::RecoveredDirect { plt_call: flags.plt_call() })
    } else {
        Err(bald_error::implementation::message(message))
    }
}

/// `error` about the import `global`, saying where the inputs refer to it.
#[cold]
fn referenced(
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    global: GlobalId,
    error: anyhow::Error,
) -> anyhow::Error {
    let debug = |file: usize, section: usize| files[file].sections[section].sh_flags & bald_elf_types::SHF_ALLOC == 0;
    let wanted = std::iter::once(global).collect();
    let Ok(sites) = bald_undefined_references::references(files, &resolution.file_globals, &wanted, debug, 3) else {
        return error;
    };
    let Some(sites) = sites.get(&global) else { return error };
    let lines = bald_undefined_references::lines::LineCache::default();
    let symbol = |name: &[u8]| String::from_utf8_lossy(name).into_owned();
    let text = format!("{error:#}{}", bald_undefined_references::lld_references(files, (sites, &lines), symbol));
    match bald_error::category_in(&error) {
        Some(kind) => bald_error::message(kind, text).into(),
        None => anyhow::Error::msg(text),
    }
}

#[cfg(test)]
mod tests {
    use super::{ImportCandidate, ImportPolicy, Slot, classify_executable};
    use bald_elf_types::{Arch, STT_FUNC, STT_NOTYPE, STT_OBJECT, STT_TLS};
    use bald_layout_dyn_select::RefFlags;

    #[test]
    fn direct_tls_rejection_preserves_calls_and_data_copies() {
        let policy = ImportPolicy {
            retained_dsos: &[],
            ignore_data_address_equality: false,
            ignore_function_address_equality: false,
            arch: Arch::X86_64,
            shared: false,
            pie: false,
            lld: true,
            noinhibit_exec: false,
            diagnostics: None,
        };
        let candidate = |symbol_type, flags| ImportCandidate {
            name: b"import",
            symbol_type,
            size: 4,
            flags: RefFlags(flags),
            is_import: true,
        };
        assert!(classify_executable(candidate(STT_TLS, RefFlags::DIRECT), &policy).is_err());
        for kind in [STT_FUNC, STT_TLS] {
            assert!(matches!(
                classify_executable(candidate(kind, RefFlags::PLT_CALL), &policy),
                Ok(Slot::Plt { canonical: false })
            ));
        }
        assert!(matches!(classify_executable(candidate(STT_OBJECT, RefFlags::DIRECT), &policy), Ok(Slot::Copy)));
    }

    #[test]
    fn gnu_copies_sized_data_without_a_type() {
        let policy = |lld| ImportPolicy {
            retained_dsos: &[],
            ignore_data_address_equality: false,
            ignore_function_address_equality: false,
            arch: Arch::X86_64,
            shared: false,
            pie: true,
            lld,
            noinhibit_exec: false,
            diagnostics: None,
        };
        let candidate = |size, flags| ImportCandidate {
            name: b"import",
            symbol_type: STT_NOTYPE,
            size,
            flags: RefFlags(flags),
            is_import: true,
        };
        assert!(matches!(classify_executable(candidate(8, RefFlags::DIRECT), &policy(false)), Ok(Slot::Copy)));
        assert!(classify_executable(candidate(8, RefFlags::DIRECT), &policy(true)).is_err());
        assert!(classify_executable(candidate(0, RefFlags::DIRECT), &policy(false)).is_err());
        // A call says that it is a function.
        assert!(matches!(
            classify_executable(candidate(8, RefFlags::DIRECT | RefFlags::PLT_CALL), &policy(false)),
            Ok(Slot::Plt { canonical: true })
        ));
    }
}
