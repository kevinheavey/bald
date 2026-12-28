//! The steps of `resolve_finish` that have nothing to do in plain static links.
use crate::ResolveInputs;
use bald_args_diagnostics::{Diagnostics, ResolveError};
use bald_input_name::NameHashKeys;
use bald_input_storage::LinkArena;
use bald_input_types::GlobalId;
use bald_resolve_assign::order::Others;
use bald_resolve_defsym::explicit::{Injected, Installer};
use bald_resolve_section_names as section_names;
use bald_resolve_shard_state::UndefinedClassification;
use bald_resolve_symver::dynamic_defaults::Pending;
use bald_resolve_types::{Global, GlobalValues, NameIndex, PositionalHistory, intern_extra, lookup_gidx};

/// What the link is like.
#[derive(Clone, Copy)]
pub(crate) struct Facts {
    /// Explicit definitions or versioned input names need version folding.
    pub may_version: bool,
    /// A library needs `__executable_start`.
    pub executable_start: bool,
    /// No replacing SECTIONS script: define the standard image bounds.
    pub standard_symbols: bool,
}

pub(crate) struct Rest<'a, 'link> {
    pub par: &'a bald_par::Par,
    pub diagnostics: &'a Diagnostics,
    pub inputs: ResolveInputs<'a, 'link>,
    pub script_layout: Option<&'a bald_script_sections::Sections>,
    pub facts: Facts,
    pub keys: &'link NameHashKeys,
    pub installer: Installer<'a, 'link>,
    /// The number of the first global that the steps below can add.
    pub first: usize,
    pub undefined: Vec<GlobalId>,
    pub file_globals: Vec<&'link mut [GlobalId]>,
    pub errors: Vec<ResolveError>,
    pub positional_history: Vec<PositionalHistory>,
    pub tls_candidates: Vec<GlobalId>,
    pub injected: Injected<'link>,
    pub dynamic_defaults: Pending,
    pub classified: UndefinedClassification<'link>,
    pub linker_aliases: Vec<(&'link [u8], &'link [u8])>,
    pub alias_globals: Vec<GlobalId>,
}

impl<'link> Others<'link> for Rest<'_, 'link> {
    fn target_bounds(
        &mut self,
        shards: &mut NameIndex<'link>,
        globals: &mut Vec<Global<'link>>,
        ids: &mut Vec<GlobalId>,
    ) {
        let machine = self.inputs.files.first().map_or(0, |file| file.e_machine);
        bald_resolve_assign::assign_target_bounds(shards, globals, self.keys, machine, ids);
    }

    fn before_numbers(
        &mut self,
        arena: &mut LinkArena<'_, 'link>,
        shards: &mut NameIndex<'link>,
        globals: &mut Vec<Global<'link>>,
        _values: &mut GlobalValues,
    ) {
        if !self.inputs.options.symbols.ld_lld {
            self.first = globals.len();
        }
        self.installer.before_numbers(arena, shards, globals, self.keys);
    }

    fn before_forced(
        &mut self,
        arena: &mut LinkArena<'_, 'link>,
        shards: &mut NameIndex<'link>,
        globals: &mut Vec<Global<'link>>,
        values: &mut GlobalValues,
    ) {
        let (errors, tls_candidates) = (&mut self.errors, &mut self.tls_candidates);
        self.installer.before_forced(arena, shards, (globals, values), self.keys, errors, tls_candidates);
    }

    fn after_forced(
        &mut self,
        arena: &mut LinkArena<'_, 'link>,
        shards: &mut NameIndex<'link>,
        globals: &mut Vec<Global<'link>>,
        _values: &mut GlobalValues,
    ) {
        self.injected = self.installer.after_forced(arena, shards, globals, self.keys);
        let Self { par, facts, keys, .. } = *self;
        let ResolveInputs { options, files, dsos, needed, dynamic, .. } = self.inputs;
        let crate::ResolveOptions { shared, relocatable, symbols, defsym_aliases, .. } = *options;
        // Aliases demand their targets, including linker-created bounds.
        let script = self.script_layout.filter(|_| !relocatable);
        for target in bald_resolve_defsym::demanded(defsym_aliases, script, files, (symbols.ld_lld, dynamic)) {
            intern_extra(shards, globals, keys, arena.aligned_copy(target));
        }
        // GNU's default script PROVIDEs this even when only a DSO references it.
        if facts.executable_start {
            intern_extra(shards, globals, keys, b"__executable_start");
        }
        // Define DSO-provided standard bounds and DSO-referenced section markers.
        if !relocatable {
            let standard = (bald_resolve_types::STANDARD_LINKER_SYMBOLS.iter()).filter(|&&name| {
                facts.standard_symbols
                    && lookup_gidx(shards, keys, name).is_none()
                    && dsos.iter().any(|dso| dso.defs.contains_key(name))
            });
            // An executable defines the standard bounds a shared library merely
            // references, as GNU ld's default script PROVIDEs them (gold PR
            // 20963).
            let referenced = facts.standard_symbols && !shared;
            let lengths = if referenced {
                bald_resolve_types::STANDARD_LINKER_SYMBOLS
                    .iter()
                    .fold(0u64, |mask, s| mask | (1u64 << s.len().min(63)))
            } else {
                0
            };
            let is_standard = |name: &[u8]| {
                lengths & (1u64 << name.len().min(63)) != 0
                    && bald_resolve_types::STANDARD_LINKER_SYMBOLS.contains(&name)
            };
            // A library's __start_ / __stop_ names need a matching input
            // section. Unknown section summaries keep the full search.
            let markers = !(dsos.is_empty() && needed.is_empty())
                && files.iter().any(|file| file.section_features.may_have_identifiers());
            let dso_names: Vec<&[u8]> = if markers {
                bald_dynamic::export_bounds_where(par, (dsos, needed), |name| {
                    (name.starts_with(b"__st") && bald_resolve_types::start_stop_target(name).is_some())
                        || is_standard(name)
                })
            } else if referenced || dsos.iter().chain(needed).any(|dso| !dso.defs.in_symbol_order()) {
                // Preserve the eager map walk for non-exact libraries even
                // when the script doesn't provide any standard symbols.
                bald_dynamic::export_bounds_where(par, (dsos, needed), is_standard)
            } else {
                Vec::new()
            };
            let mut referenced_standard: Vec<&[u8]> = Vec::new();
            for &name in dso_names.iter().filter(|name| is_standard(name)) {
                if !referenced_standard.contains(&name) {
                    referenced_standard.push(name);
                }
            }
            let markers = section_names::dso_markers(par, files, &dso_names);
            for name in standard.copied().chain(referenced_standard).chain(markers).collect::<Vec<_>>() {
                intern_extra(shards, globals, keys, arena.aligned_copy(name));
            }
        }
        for dso in dsos.iter().filter(|dso| dso.has_variant_cc) {
            let definitions = dso.defs.iter(par).filter_map(|(&name, symbol)| symbol.variant_cc().then_some(name));
            let references = dso.refs.iter().filter_map(|symbol| symbol.variant_cc.then_some(symbol.name));
            for name in definitions.chain(references) {
                if let Some(global) = lookup_gidx(shards, keys, name) {
                    globals[global.index()].variant_cc = true;
                }
            }
        }
    }

    fn bind(&mut self, shards: &mut NameIndex<'link>, globals: &mut Vec<Global<'link>>, values: &mut GlobalValues) {
        let Self { par, diagnostics, keys, .. } = *self;
        let ResolveInputs {
            options,
            storage,
            excluded_libraries,
            excluded_lto,
            files,
            discarded,
            dsos,
            needed,
            dynamic,
            undefined: undefined_names,
            script_symbols,
            phys_start_stop,
            version_script,
            ..
        } = self.inputs;
        let crate::ResolveOptions {
            explicit_undefined,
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
            no_undefined,
            unresolved,
            symbols,
            undef_action,
            wrap,
            ..
        } = *options;
        self.undefined.extend((self.first..globals.len()).map(GlobalId::from_usize_unchecked));
        // `-r` preserves spellings for the final link, as GNU ld does.
        self.dynamic_defaults = if self.facts.may_version && !relocatable {
            bald_resolve_symver::fold_versions(
                par,
                (&mut *globals, &mut *values),
                &mut self.file_globals,
                bald_resolve_symver::SymverInputs {
                    storage,
                    lazy_definitions: lazy_default_versions,
                    excluded: bald_input_types::ExcludedLibraries {
                        libraries: excluded_libraries,
                        lto: excluded_lto,
                        lld: lld_duplicates,
                    },
                    dsos,
                    needed,
                    duplicate_warnings: noinhibit_exec.then_some(diagnostics),
                    files,
                    shards: &mut *shards,
                    name_hash_keys: keys,
                    version_script,
                    shared,
                    allow_multiple_definitions,
                    lld_duplicates,
                    defsym_aliases,
                    defsyms,
                    tls_candidates: &mut self.tls_candidates,
                    positional_history: &mut self.positional_history,
                },
                &mut self.errors,
            )
        } else {
            bald_resolve_symver::dynamic_defaults::Pending::default()
        };
        // Elect definitions and diagnose versioned duplicates with their input
        // binding before transferring __real_ reference binding to the result.
        if symbols.ld_lld && !wrap.is_empty() {
            bald_resolve_wrap_metadata::transfer(
                par,
                files,
                dsos.iter().flat_map(|dso| &dso.refs).map(|r| (r.name, r.kind == bald_dynamic::DsoRefKind::Strong)),
                wrap,
                undefined_names.iter().map(|name| name.as_bytes()),
                shards,
                keys,
                globals,
            );
        }
        // Explicit LLD aliases retain input visibility, not the automatic anchor's
        // provisional hidden visibility assigned during undefined classification.
        let header_alias_visibility = (symbols.ld_lld
            && defsym_aliases.iter().any(|(name, _)| name.as_bytes() == b"__ehdr_start"))
        .then(|| lookup_gidx(shards, keys, b"__ehdr_start"))
        .flatten()
        .map(|index| (index, globals[index.index()].visibility));
        self.classified = bald_resolve_bind_undefined::classify::<true>(
            par,
            globals,
            &self.undefined,
            bald_resolve_bind_undefined::Inputs {
                script_layout: self.script_layout,
                script_symbols,
                explicit_undefined: &|name| explicit_undefined.iter().any(|root| root.as_bytes() == name),
                files,
                discarded,
                dsos,
                shared,
                magic,
                dynamic,
                pic,
                relocatable,
                no_undefined,
                unresolved,
                undef_action,
                symbols,
                phys_start_stop,
                standard_symbols: self.facts.standard_symbols,
            },
        );
        if let Some((index, visibility)) = header_alias_visibility {
            globals[index.index()].visibility = visibility;
        }
    }

    fn alias(
        &mut self,
        shards: &mut NameIndex<'link>,
        globals: &mut Vec<Global<'link>>,
        values: &mut GlobalValues,
        bounds: &[GlobalId],
    ) {
        let options = self.inputs.options;
        (self.linker_aliases, self.alias_globals) = bald_resolve_defsym::resolve_defsym_aliases(
            self.inputs.storage,
            self.keys,
            bald_resolve_defsym::DefsymAliases {
                aliases: options.defsym_aliases,
                relocatable: options.relocatable,
                allocate_common: options.allocate_common,
                inherit_visibility: !options.symbols.ld_lld,
            },
            shards,
            (&mut *globals, values),
            &mut self.classified.start_stop_defined,
            &mut self.errors,
        );
        // Aliases saw an explicit definition of a default bound. The bound
        // itself gets the linker's value.
        self.linker_aliases.retain(|(name, _)| !bounds.iter().any(|id| globals[id.index()].name() == *name));
    }
}
