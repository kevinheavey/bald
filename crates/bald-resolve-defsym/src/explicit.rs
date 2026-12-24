//! Definitions supplied by scripts, --defsym and --just-symbols.
use bald_dso_first_definition::request::Requests;
use bald_elf_types::STT_TLS;
use bald_input_name::NameHashKeys;
use bald_input_storage::{LinkArena, LinkStorage};
use bald_input_types::{FileRef, GlobalId, split_default_version};
use bald_resolve_types::{
    Definition, Global, NameIndex, ProvideActivation, RANK_STRONG, RANK_UNDEF, intern_extra, lookup_gidx, tls_mismatch,
};
use bald_script_gc_roots::ScriptReads;
use bald_script_sections::Sections;
use rustc_hash::{FxHashMap, FxHashSet};

/// Conditional-definition activation is separate from a name's final value.
#[derive(Default)]
pub struct Injected<'link> {
    pub originals: FxHashMap<GlobalId, Definition>,
    pub provides: ProvideActivation<'link>,
    pub locals: FxHashSet<GlobalId>,
}

/// Preserve PROVIDE demand before unconditional assignments create names.
fn capture_provides<'a, 'link: 'a>(
    inputs: &Inputs<'a, 'link>,
    globals: &[Global<'link>],
    shards: &NameIndex<'_>,
    keys: &NameHashKeys,
) -> Option<FxHashSet<&'a [u8]>> {
    if !inputs.lld || inputs.script_reads.provides.is_empty() {
        return None;
    }
    let mut blocked = FxHashSet::default();
    let mut work = inputs.script_reads.always().to_vec();
    work.extend(inputs.undefined.iter().map(|name| name.as_bytes()));
    let provided_names: FxHashSet<_> = inputs.script_reads.provides.iter().map(|(name, _)| *name).collect();
    let lazy: FxHashSet<_> =
        inputs.lazy_definitions.iter().copied().filter(|name| provided_names.contains(name)).collect();
    // A default-version definition also defines its unversioned lookup name.
    // Read the names of files that have versions, not every global's.
    let base = |name: &'a [u8]| provided_names.get(split_default_version(name)?.0).copied();
    let just_symbols = inputs.just_symbols.0.iter().map(|symbol| symbol.name.as_slice());
    let mut defaults: FxHashSet<_> =
        just_symbols.flat_map(|name| [base(name), provided_names.get(name).copied()]).flatten().collect();
    for file in inputs.files.iter().filter(|file| file.versioned_globals) {
        defaults.extend(file.symbols[file.first_global..].iter().filter_map(|symbol| {
            let name = file.sym_name(symbol);
            base(name)
                .filter(|_| lookup_gidx(shards, keys, name).is_some_and(|id| globals[id.index()].rank != RANK_UNDEF))
        }));
    }
    let requests = Requests::new(inputs.dsos.iter(), provided_names.len());
    for &(name, _) in &inputs.script_reads.provides {
        let global = lookup_gidx(shards, keys, name).map(|index| &globals[index.index()]);
        if defaults.contains(name) || global.is_some_and(|global| global.rank != RANK_UNDEF) {
            blocked.insert(name);
        } else if lazy.contains(name)
            || global.is_some()
            || inputs.dsos.iter().any(|dso| dso.defs.contains_key(name))
            || requests.contains(name)
        {
            work.push(name);
        }
    }
    // The common unused-PROVIDE case needs no expression graph or name copies.
    if work.is_empty() {
        return None;
    }
    let mut expressions: FxHashMap<&[u8], &[&[u8]]> = FxHashMap::default();
    let mut duplicates: FxHashMap<&[u8], Vec<&[&[u8]]>> = FxHashMap::default();
    for (name, reads) in &inputs.script_reads.provides {
        match expressions.entry(name) {
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(reads);
            }
            std::collections::hash_map::Entry::Occupied(_) => {
                duplicates.entry(name).or_default().push(reads);
            }
        }
    }
    let mut active = FxHashSet::default();
    while let Some(name) = work.pop() {
        if !blocked.contains(name)
            && let Some(reads) = expressions.get(name)
            && active.insert(name)
        {
            work.extend(*reads);
            if let Some(duplicates) = duplicates.get(name) {
                for reads in duplicates {
                    work.extend(*reads);
                }
            }
        }
    }
    (!active.is_empty()).then_some(active)
}

#[derive(Clone, Copy)]
pub struct Inputs<'a, 'link> {
    pub duplicate_warnings: Option<&'a bald_args_diagnostics::Diagnostics>,
    pub needed: &'a [bald_dynamic::SharedObject<'a>],
    pub dsos: &'a [bald_dynamic::SharedObject<'link>],
    pub storage: &'link LinkStorage,
    pub lazy_definitions: &'a [&'a [u8]],
    pub defsyms: &'a [(String, u64)],
    pub aliases: &'a [(String, String)],
    pub just_symbols: (&'a [crate::JustSymbol], bool),
    pub files: &'a [FileRef<'link>],
    pub script_symbols: &'a [(&'a [u8], bool, bool)],
    pub script: Option<&'a bald_script_sections::Sections>,
    pub script_reads: &'a ScriptReads<'a>,
    pub undefined: &'a [bald_script_name::Name],
    pub version_nodes: &'a [bald_version_script::VersionNode],
    pub lld: bool,
}
/// GNU conditional defaults also see references pinned to a provider's default.
fn intern_default_provide_demand<'link>(
    inputs: &Inputs<'_, 'link>,
    shards: &mut NameIndex<'_>,
    globals: &mut Vec<Global<'link>>,
    keys: &NameHashKeys,
) {
    if inputs.lld || inputs.script_symbols.is_empty() || !inputs.files.iter().any(|file| file.versioned_globals) {
        return;
    }
    let providers = inputs.dsos.iter().chain(inputs.needed);
    let Some(_) = providers.clone().next() else { return };
    let queried: FxHashSet<_> = inputs
        .script_symbols
        .iter()
        .filter_map(|(name, provide, _)| provide.then_some(*name))
        .filter(|name| lookup_gidx(shards, keys, name).is_none())
        .collect();
    if queried.is_empty() {
        return;
    }
    let mut demanded = Vec::new();
    for global in globals.iter().filter(|global| global.rank == RANK_UNDEF) {
        let Some(at) = global.name().iter().position(|&byte| byte == b'@') else {
            continue;
        };
        let base = &global.name()[..at];
        if !queried.contains(base) {
            continue;
        }
        let default = providers
            .clone()
            .find_map(|dso| {
                let versioned = dso.definition(global.name())?;
                Some(
                    dso.definition(base)
                        .is_some_and(|plain| plain.version == versioned.version && plain.value == versioned.value),
                )
            })
            .unwrap_or(false);
        if default {
            demanded.push((base, global.strong_ref()));
        }
    }
    inputs.storage.with_arena(|arena| {
        for (name, reference) in demanded {
            let id = intern_extra(shards, globals, keys, arena.aligned_copy(name));
            if reference.is_some() {
                globals[id.index()].set_strong_ref(reference);
            }
        }
    });
}

/// Installs the definitions that no object makes, around `define_numbers`
/// and `force_names`, before undefined names are bound.
pub struct Installer<'a, 'link> {
    inputs: Inputs<'a, 'link>,
    idle: bool,
    originals: FxHashMap<GlobalId, Definition>,
    locals: FxHashSet<GlobalId>,
    provides: Option<FxHashSet<&'a [u8]>>,
}

impl<'a, 'link: 'a> Installer<'a, 'link> {
    pub fn new(inputs: Inputs<'a, 'link>) -> Self {
        let idle = inputs.defsyms.is_empty()
            && inputs.aliases.is_empty()
            && inputs.script_reads.always().is_empty()
            && inputs.just_symbols.0.is_empty()
            && inputs.script_symbols.is_empty()
            && inputs.script_reads.provides.is_empty()
            && inputs.undefined.is_empty()
            && inputs.version_nodes.is_empty();
        Self { inputs, idle, originals: FxHashMap::default(), locals: FxHashSet::default(), provides: None }
    }

    pub fn before_numbers(
        &mut self,
        arena: &mut LinkArena<'_, 'link>,
        shards: &mut NameIndex<'_>,
        globals: &mut Vec<Global<'link>>,
        name_hash_keys: &NameHashKeys,
    ) {
        if self.idle {
            return;
        }
        let Self { inputs, originals, .. } = self;
        intern_default_provide_demand(inputs, shards, globals, name_hash_keys);
        self.provides = capture_provides(inputs, globals, shards, name_hash_keys);
        // Capture displaced DSO metadata before installing assignments. Walk only
        // the sparse assignment names, never the full global table.
        for (name, conditional) in inputs
            .defsyms
            .iter()
            .map(|(name, _)| (name.as_bytes(), false))
            .chain(inputs.aliases.iter().map(|(name, _)| (name.as_bytes(), false)))
            .chain(inputs.script_symbols.iter().map(|(name, provide, _)| (*name, *provide)))
        {
            if conditional && !inputs.lld && lookup_gidx(shards, name_hash_keys, name).is_none() {
                continue;
            }
            if !conditional
                && let Some(index) = lookup_gidx(shards, name_hash_keys, name)
                && matches!(globals[index.index()].def, Definition::Common { .. })
            {
                originals.entry(index).or_insert(globals[index.index()].def);
            }
            if let Some((provider, symbol)) =
                inputs.dsos.iter().enumerate().find_map(|(i, dso)| dso.defs.get(name).map(|symbol| (i, symbol)))
            {
                let index = intern_extra(shards, globals, name_hash_keys, arena.aligned_copy(name));
                if globals[index.index()].rank != RANK_UNDEF {
                    continue;
                }
                originals.insert(
                    index,
                    Definition::Dynamic {
                        source: bald_resolve_types::DynamicSource::provider(
                            bald_input_types::DsoId::from_usize_unchecked(provider),
                        ),
                        sym_type: symbol.import_type(),
                        size: symbol.size,
                        weak: false,
                    },
                );
            }
        }
        // Version folding must classify synthetic plain names before their
        // alias bodies are assigned in the later value pass.
        for (name, _) in inputs.aliases {
            intern_extra(shards, globals, name_hash_keys, arena.aligned_copy(name.as_bytes()));
        }
    }

    pub fn before_forced(
        &mut self,
        arena: &mut LinkArena<'_, 'link>,
        shards: &mut NameIndex<'_>,
        (globals, values): (&mut Vec<Global<'link>>, &mut bald_resolve_types::GlobalValues),
        name_hash_keys: &NameHashKeys,
        errors: &mut Vec<bald_args_diagnostics::ResolveError>,
        tls_candidates: &mut Vec<GlobalId>,
    ) {
        if self.idle {
            return;
        }
        let inputs = &self.inputs;
        let (just_symbols, gnu) = inputs.just_symbols;
        for symbol in just_symbols {
            let name = arena.aligned_copy(&symbol.name);
            let index = intern_extra(shards, globals, name_hash_keys, name);
            let global = &mut globals[index.index()];
            let files = inputs.files;
            if let Some(message) = crate::bind_just_symbol((global, index, values), symbol, files, gnu) {
                bald_args_diagnostics::report_duplicate(inputs.duplicate_warnings, errors, message, inputs.lld);
            }
            if let Definition::Absolute { sym_type, .. } = global.def
                && tls_mismatch(global.tls, sym_type == STT_TLS)
            {
                tls_candidates.push(index);
            }
        }
        crate::version_nodes(
            arena,
            name_hash_keys,
            shards,
            (globals, values),
            inputs.version_nodes,
            (inputs.files, inputs.duplicate_warnings),
            errors,
        );
    }

    pub fn after_forced(
        &mut self,
        arena: &mut LinkArena<'_, 'link>,
        shards: &mut NameIndex<'_>,
        globals: &mut Vec<Global<'link>>,
        name_hash_keys: &NameHashKeys,
    ) -> Injected<'link> {
        let originals = &mut self.originals;
        let locals = &mut self.locals;
        if self.idle {
            return Injected {
                originals: std::mem::take(originals),
                provides: ProvideActivation::Resolved,
                locals: std::mem::take(locals),
            };
        }
        let (inputs, provides) = (&self.inputs, &self.provides);

        let mut taken = FxHashSet::default();
        let requests = Requests::new(inputs.dsos.iter().chain(inputs.needed), inputs.script_symbols.len());
        for &(name, provide, _hidden) in inputs.script_symbols {
            if provide {
                if inputs.lld && !provides.as_ref().is_some_and(|names| names.contains(name)) {
                    continue;
                }
                // ld defines a present output section's bounds itself, before PROVIDE.
                if !inputs.lld
                    && bald_resolve_types::start_stop_target(name).is_some_and(|section| {
                        bald_resolve_section_names::output_present(inputs.files, inputs.script, section)
                    })
                {
                    continue;
                }
                if lookup_gidx(shards, name_hash_keys, name).is_none()
                    && (inputs.lld && inputs.dsos.iter().chain(inputs.needed).any(|dso| dso.defs.contains_key(name))
                        || requests.contains(name))
                {
                    intern_extra(shards, globals, name_hash_keys, arena.aligned_copy(name));
                }
                let Some(index) = lookup_gidx(shards, name_hash_keys, name) else {
                    continue;
                };
                let global = &mut globals[index.index()];
                if global.rank == RANK_UNDEF {
                    global.def = Definition::LinkerDefined;
                    global.rank = RANK_STRONG;
                    // A script definition keeps its declaration's visibility;
                    // start/stop policy applies only to automatic markers.
                    taken.insert(name);
                }
            } else {
                let name = arena.aligned_copy(name);
                let index = intern_extra(shards, globals, name_hash_keys, name);
                let global = &mut globals[index.index()];
                if !matches!(global.def, Definition::LinkerDefined | Definition::WeakUndef | Definition::DeferredUndef)
                {
                    originals.entry(index).or_insert(global.def);
                }
                global.def = Definition::LinkerDefined;
                global.rank = RANK_STRONG;
            }
        }
        let mut assigned = FxHashSet::default();
        if inputs.lld {
            // The captured demand closure also reaches PROVIDEs behind a name
            // subsequently overwritten by an unconditional script assignment.
            for name in provides.as_ref().into_iter().flat_map(|names| names.iter()) {
                if lookup_gidx(shards, name_hash_keys, name)
                    .is_some_and(|index| globals[index.index()].rank != RANK_UNDEF)
                {
                    continue;
                }
                let index = intern_extra(shards, globals, name_hash_keys, arena.aligned_copy(name));
                let global = &mut globals[index.index()];
                global.def = Definition::LinkerDefined;
                global.rank = RANK_STRONG;
                taken.insert(name);
            }
        } else {
            // Take up PROVIDEs transitively read by the script.
            let (reads, mut provided, mut operands) = (inputs.script_reads, None, None);
            let mut work: Vec<&[u8]> = reads.always().to_vec();
            for (name, read) in &reads.provides {
                if taken.contains(name) {
                    work.extend(read);
                }
            }
            assigned.extend(inputs.script_symbols.iter().filter(|(_, provide, _)| !provide).map(|(name, ..)| *name));
            while let Some(name) = work.pop() {
                if taken.contains(name)
                    || assigned.contains(name)
                    || !provided.get_or_insert_with(|| reads.provided()).contains(name)
                    || lookup_gidx(shards, name_hash_keys, name)
                        .is_some_and(|index| globals[index.index()].rank != RANK_UNDEF)
                {
                    continue;
                }
                let interned = arena.aligned_copy(name);
                let index = intern_extra(shards, globals, name_hash_keys, interned);
                let global = &mut globals[index.index()];
                global.def = Definition::LinkerDefined;
                global.rank = RANK_STRONG;
                taken.insert(name);
                let operands = operands.get_or_insert_with(|| {
                    let mut operands: FxHashMap<&[u8], Vec<&[u8]>> = FxHashMap::default();
                    reads.provides.iter().for_each(|(name, read)| operands.entry(name).or_default().extend(read));
                    operands
                });
                work.extend(operands.get(name).into_iter().flatten());
            }
        }
        // LLD expression reads are regular uses for as-needed selection,
        // even when every object reference to the operand is weak.
        if inputs.lld && !inputs.dsos.is_empty() {
            let reads = inputs
                .script_reads
                .always()
                .iter()
                .copied()
                .chain(
                    inputs
                        .script_reads
                        .provides
                        .iter()
                        .filter(|(name, _)| taken.contains(name))
                        .flat_map(|(_, reads)| reads.iter().copied()),
                )
                .chain(inputs.aliases.iter().map(|(_, target)| target.as_bytes()));
            for name in reads {
                let existing = lookup_gidx(shards, name_hash_keys, name);
                if existing.is_some_and(|index| {
                    !matches!(
                        globals[index.index()].def,
                        Definition::WeakUndef | Definition::DeferredUndef | Definition::Dynamic { .. }
                    )
                }) || !inputs.dsos.iter().any(|dso| dso.defs.contains_key(name))
                {
                    continue;
                }
                let index =
                    existing.unwrap_or_else(|| intern_extra(shards, globals, name_hash_keys, arena.aligned_copy(name)));
                let global = &mut globals[index.index()];
                if !matches!(global.strong_ref(), Some(bald_resolve_types::StrongReference::File(_))) {
                    global.set_strong_ref(Some(bald_resolve_types::StrongReference::Expression));
                }
                if let Definition::Dynamic { weak, .. } = &mut global.def {
                    *weak = false;
                }
            }
        }

        // Check for hidden PROVIDEs once before growing the value-pass set.
        let script = inputs.script.filter(|script| hidden_provides(Some(*script)).next().is_some());
        if script.is_some() {
            assigned.extend(
                inputs
                    .script_symbols
                    .iter()
                    .filter(|(_, provide, hidden)| *provide && !*hidden)
                    .map(|(name, ..)| *name),
            );
        }
        let hidden_provides =
            hidden_provides(script.filter(|_| !assigned.is_empty())).filter(|&(name, _, _)| assigned.contains(name));
        for (name, provide, hidden) in inputs.script_symbols.iter().copied().chain(hidden_provides) {
            if hidden
                && let Some(index) = lookup_gidx(shards, name_hash_keys, name)
                && (!provide
                    || taken.contains(name)
                    || inputs.lld && provides.as_ref().is_some_and(|names| names.contains(name))
                    || !inputs.lld && globals[index.index()].rank != RANK_UNDEF)
            {
                if !inputs.lld {
                    locals.insert(index);
                }
                let visibility = &mut globals[index.index()].visibility;
                *visibility = if *visibility == 0 { 2 } else { (*visibility).min(2) };
            }
        }
        let (mut decisions, mut provided) = (FxHashMap::default(), None);
        if !inputs.lld {
            for (name, _) in &inputs.script_reads.provides {
                if let Some(index) = lookup_gidx(shards, name_hash_keys, name)
                    && originals.get(&index).is_some_and(|definition| {
                        matches!(
                            definition,
                            Definition::Section(_) | Definition::Common { .. } | Definition::Absolute { .. }
                        )
                    })
                {
                    decisions.insert(globals[index.index()].name(), false);
                }
            }
        }
        if inputs.lld && !inputs.script_reads.provides.is_empty() {
            let overwritten = inputs
                .script_symbols
                .iter()
                .filter(|(_, provide, _)| !provide)
                .map(|(name, ..)| *name)
                .chain(inputs.defsyms.iter().map(|(name, _)| name.as_bytes()))
                .chain(inputs.aliases.iter().map(|(name, _)| name.as_bytes()));
            for name in overwritten {
                if provided.get_or_insert_with(|| inputs.script_reads.provided()).contains(name)
                    && let Some(index) = lookup_gidx(shards, name_hash_keys, name)
                {
                    decisions.insert(
                        globals[index.index()].name(),
                        provides.as_ref().is_some_and(|names| names.contains(name)),
                    );
                }
            }
        }
        // GNU final passes see library demand too. Retain it separately from
        // expression-only demand without growing the hot global-symbol record.
        if !inputs.lld
            && !inputs.script_reads.provides.is_empty()
            && (!inputs.dsos.is_empty() || !inputs.needed.is_empty())
        {
            let queried: FxHashSet<_> = inputs
                .script_reads
                .provides
                .iter()
                .map(|(name, _)| *name)
                .filter(|name| {
                    lookup_gidx(shards, name_hash_keys, name).is_some_and(|index| {
                        let g = &globals[index.index()];
                        matches!(g.def, Definition::LinkerDefined)
                            && !matches!(
                                g.strong_ref(),
                                Some(
                                    bald_resolve_types::StrongReference::File(_)
                                        | bald_resolve_types::StrongReference::Forced
                                )
                            )
                    })
                })
                .collect();
            let mut remember = |name: &[u8]| {
                if let Some(index) = lookup_gidx(shards, name_hash_keys, name) {
                    decisions.insert(globals[index.index()].name(), true);
                }
            };
            for dso in inputs.dsos.iter().chain(inputs.needed).filter(|_| !queried.is_empty()) {
                for reference in &dso.refs {
                    if reference.kind != bald_dynamic::DsoRefKind::Needed && queried.contains(reference.name) {
                        remember(reference.name);
                    }
                }
            }
        }
        let provides = if !inputs.lld {
            if decisions.is_empty() {
                ProvideActivation::Resolved
            } else {
                ProvideActivation::Overrides(Box::new(decisions))
            }
        } else if inputs.script_reads.provides.is_empty() {
            ProvideActivation::Resolved
        } else if provides.is_none() {
            ProvideActivation::Inactive
        } else if decisions.is_empty() {
            ProvideActivation::Resolved
        } else {
            ProvideActivation::Overrides(Box::new(decisions))
        };
        Injected { originals: std::mem::take(originals), provides, locals: std::mem::take(locals) }
    }
}

/// Raw hidden nodes, including PROVIDEs ignored by effective value selection.
#[inline(always)]
fn hidden_provides(script: Option<&Sections>) -> impl Iterator<Item = (&[u8], bool, bool)> {
    script.into_iter().flat_map(|script| {
        script.symbol_assignments().filter(|a| a.provide && a.hidden).map(|a| (a.name.as_bytes(), true, true))
    })
}
