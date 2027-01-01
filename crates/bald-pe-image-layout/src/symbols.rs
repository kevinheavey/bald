use anyhow::{Result, ensure};
use bald_coff::CoffObject;
use bald_coff_directive_option::DirectiveOption;
use bald_pe_local_rvas::{LocalRvas, Locals};
use bald_pe_locations::{Locations, Site, definition};
use bald_pe_names::names::{IdItem, NONE, NameMap};
use bald_pe_placements::Placements;
use bald_pe_resolve_target::RelocTargetContext;
use bald_pe_section_symbols as section_symbols;
use bald_pe_symbol_events::{Definition, Events};
use bald_pe_write_plan::{Def, NO_RVA};
use bald_pe_write_prepare::Prepared;
use bstr::BString;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

pub struct Symbols<'a> {
    pub absolutes: FxHashMap<&'a [u8], u64>,
    pub unresolved: FxHashSet<&'a [u8]>,
    /// GNU-style links: names whose only value is a weak reference's null.
    pub null_weak: FxHashSet<&'a [u8]>,
    pub definitions: NameMap<'a, Def>,
    pub local_rvas: LocalRvas,
    pub public_sources: Option<Vec<Vec<usize>>>,
    /// Synthesized local IAT names that need publics but have no input section.
    pub local_import_publics: Vec<&'a [u8]>,
    /// Referenced alternate names materialized at a native fallback definition.
    pub alias_publics: Vec<&'a [u8]>,
    /// `/FORCE` diagnostics: duplicates and unresolved roots the link kept.
    pub warnings: Vec<bald_pe_warning::Warning>,
    /// The alternate names and weak externals whose chains to an import
    /// `bald_pe_unresolved::report` shortened: each leads there at once.
    pub short_aliases: [Option<FxHashMap<&'a [u8], &'a [u8]>>; 2],
}

impl<'a> Symbols<'a> {
    /// Name-only resolution needs no object-specific symbol slots or placements.
    #[inline]
    pub fn name_context<'s>(
        &'s self,
        prepared: &'s Prepared<'a>,
        imports: &'s ImportAddresses,
    ) -> RelocTargetContext<'s, 'a> {
        RelocTargetContext {
            objects: &[],
            absolutes: &self.absolutes,
            unresolved: &self.unresolved,
            definitions: &self.definitions,
            alternate_names: self.short_aliases[0].as_ref().unwrap_or(&prepared.symbols.alternate_by_source),
            coff_weak: self.short_aliases[1].as_ref().unwrap_or(&prepared.symbols.coff_weak_by_source),
            local_rvas: Locals::NONE,
            placements: Placements::NONE,
            comdats: &[],
            import_slot_rvas: &imports.slots,
            thunk_rvas: &imports.thunks,
            x64_import_slots: imports.x64_slots(),
            null_weak: &self.null_weak,
        }
    }

    /// Have an input that defines `name` refer to what the link makes of it
    /// instead, as the others do.
    pub fn override_input(&mut self, name: &[u8]) {
        if let Some((object, index)) = self.definitions.get(name).and_then(|own| own.source()) {
            self.local_rvas.clear(object, index);
            self.public_sources = None;
        }
    }

    pub fn replace_definition(&mut self, name: &'a [u8], definition: Def) {
        // A later synthetic override can invalidate an input winner. Keep the
        // original collector as the fallback instead of publishing stale publics.
        if self.definitions.get(name).is_some_and(|old| old.source_object().is_some()) {
            self.public_sources = None;
        }
        self.definitions.insert(name, definition);
    }
}

pub struct ImportAddresses {
    pub idata_rva: u64,
    pub slots: FxHashMap<BString, u64>,
    pub thunks: FxHashMap<BString, u64>,
    /// An ARM64EC image's slots for x64 code's `__imp_` names, where those
    /// differ from `slots`: a function's is its regular IAT entry.
    pub x64_slots: FxHashMap<BString, u64>,
    /// An ARM64EC image's linker-made import chunks, (RVA, size): its
    /// thunks, of three sizes, and its auxiliary tables' entries. Empty
    /// elsewhere, where each thunk's size is the machine's.
    pub chunks: Vec<(u64, u64)>,
}

impl ImportAddresses {
    pub fn x64_slots(&self) -> Option<&FxHashMap<BString, u64>> {
        (!self.x64_slots.is_empty()).then_some(&self.x64_slots)
    }

    /// The address `name` has in `object` where the image's other code has
    /// it at `rva`: x64 code's `__imp_` names have their own.
    pub fn seen_by<'n>(&self, object: &CoffObject<'_>, name: impl FnOnce() -> &'n [u8], rva: u64) -> u64 {
        let slot = || {
            let import = name().strip_prefix(b"__imp_")?;
            (self.slots.get(import) == Some(&rva)).then(|| self.x64_slots.get(import).copied())?
        };
        let x64 = !self.x64_slots.is_empty() && object.header.machine == bald_coff_types::IMAGE_FILE_MACHINE_AMD64;
        if x64 { slot().unwrap_or(rva) } else { rva }
    }
}

pub fn resolve<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    options: &bald_pe_write_plan::PeOptions,
    prepared: &Prepared<'a>,
) -> Result<Symbols<'a>> {
    resolve_with_synthetics(par, objects, options, prepared, |_| Ok(()))
}

pub fn resolve_with_synthetics<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    options: &bald_pe_write_plan::PeOptions,
    prepared: &Prepared<'a>,
    before_aliases: impl FnOnce(&mut Symbols<'a>) -> Result<()>,
) -> Result<Symbols<'a>> {
    // `/FORCE:MULTIPLE` keeps the first definition, as the multiple-definition
    // policy does, but reports each duplicate.
    let warn_multiple = options.force_multiple;
    let allow_multiple_definition = options.allow_multiple_definition || warn_multiple;
    let mut warnings = Vec::new();
    // Every object owns its local symbol slots; the ordered merge below
    // still resolves precedence and reproduces duplicate diagnostics.
    let collect_aliases = (options.coff_symbols || prepared.debug_plan.as_ref().is_some_and(|p| p.has_pdb()))
        && !prepared.symbols.directive_aliases.is_empty()
        && objects.iter().any(|object| {
            object.directive_values(bald_coff_directive_option::DirectiveOption::AlternateName).next().is_some()
        });
    // Where no name can have two definitions, only an object's symbols
    // outside its sections are left to merge in order.
    let gathered = Gathered::of(par, objects, options, prepared);
    let pending: Vec<_> = par
        .iter(objects)
        .enumerate()
        .map(|(index, object)| match &gathered {
            Some(gathered) if gathered.is_plain(index, object) => {
                Events { unnamed: gathered.unnamed(index), inputs: Vec::new(), others: Vec::new() }
            }
            _ => bald_pe_symbol_events::events(
                index,
                object,
                prepared,
                &options.command_absolute_values,
                collect_aliases && gathered.is_none(),
            ),
        })
        .collect();
    // Each name's first input definition.
    let mut definitions = match (prepared.names, &gathered) {
        (Some(table), Some(gathered)) => gathered.definitions(par, table),
        (Some(table), None) => {
            NameMap::from_groups_with_ids(par, par.iter(&pending).map(|events| events.inputs.clone()).collect(), table)
        }
        (None, _) => {
            let groups: Vec<&[_]> = pending.iter().map(|events| &events.inputs[..]).collect();
            NameMap::from_named(par, &groups)
        }
    };
    // from_named inserts exactly the pending input definitions. Equal
    // counts rule out any duplicate without probing the table again.
    // Collected definitions still need their own checks below.
    let distinct = prepared.names.is_none()
        && definitions.len() == pending.iter().map(|events| events.inputs.len()).sum::<usize>();
    let collect_publics =
        !allow_multiple_definition && prepared.debug_plan.as_ref().is_some_and(|debug| debug.has_pdb());
    let dead = if gathered.is_some() || allow_multiple_definition {
        FxHashMap::default()
    } else {
        first_collected(pending.iter().map(|events| &events.others))
    };
    // Before which of each object's other events its first duplicate
    // definition comes, if it has one, and its public symbols.
    let duplicates: Vec<(Option<usize>, Vec<usize>)> = par
        .iter(&pending)
        .enumerate()
        .map(|(index, Events { inputs, others, .. })| {
            if allow_multiple_definition {
                return (None, Vec::new());
            }
            if let Some(gathered) = &gathered {
                return (None, if collect_publics { gathered.publics(index) } else { Vec::new() });
            }
            let first = |input: &IdItem<'a, Def>| {
                let id = (input.id != NONE).then_some(input.id as usize);
                definitions.get_at(id, || input.name).and_then(|first| first.source())
            };
            let input =
                if distinct { None } else { inputs.iter().position(|input| first(input) != input.value.source()) }
                    .map(|at| others.partition_point(|&(before, _)| before <= at));
            let collected = others.iter().enumerate().position(|(at, (_, event))| match event {
                Definition::Collected(name) => definitions.contains_key(name) || dead[name] != (index, at),
                Definition::Absolute(..) | Definition::Section(_) | Definition::Alias(_) | Definition::Error(_) => {
                    false
                }
            });
            let publics = if collect_publics {
                inputs.iter().filter_map(|input| input.value.source()).map(|(_, symbol)| symbol).collect()
            } else {
                Vec::new()
            };
            (input.into_iter().chain(collected).min(), publics)
        })
        .collect();
    let locations = Locations::new(objects, prepared.spelling);
    let mut alias_publics =
        gathered.as_ref().filter(|_| collect_aliases).map_or_else(Vec::new, Gathered::referenced_aliases);
    let mut local_rvas = LocalRvas::placed(&prepared.outsecs);
    let mut absolutes = FxHashMap::default();
    let command = objects.first().filter(|object| bald_coff_types::SyntheticObject::Defsym.is(&object.name));
    let command_names = bald_par::Once::<FxHashSet<&[u8]>>::new();
    for (object_index, Events { unnamed, inputs, others }) in pending.into_iter().enumerate() {
        for symbol in unnamed {
            local_rvas.clear(object_index, symbol);
        }
        // `/FORCE:MULTIPLE` and its like drop all but the first definition.
        let mut kept = 0;
        let mut drop_later = |inputs: &[IdItem<'a, Def>], definitions: &NameMap<'a, Def>, warnings: &mut Vec<_>| {
            for input in inputs {
                let Some((_, symbol_index)) = input.value.source() else { continue };
                if let Some(first) = definitions.get(input.name)
                    && !first.is_source(object_index, symbol_index)
                {
                    if warn_multiple {
                        let site = definition(&objects[object_index].symbols.at(symbol_index));
                        let sites = [source(objects, first), (object_index, site)];
                        warnings.push(locations.duplicate(input.name, sites).into());
                    }
                    // References, even from this object, resolve to the
                    // first definition, as in lld-link and ld.
                    local_rvas.clear(object_index, symbol_index);
                }
            }
        };
        let duplicate = duplicates[object_index].0;
        let last = others.len();
        for (event_index, (before, event)) in others.into_iter().enumerate() {
            if duplicate == Some(event_index) {
                return Err(every_duplicate(par, objects, prepared, options));
            }
            if allow_multiple_definition {
                drop_later(&inputs[kept..before], &definitions, &mut warnings);
                kept = before;
            }
            match event {
                Definition::Alias(name) => alias_publics.push(name),
                Definition::Error(error) => return Err(error),
                Definition::Section(name) => {
                    if let Some(definition) = section_symbols::resolve(name, objects, prepared) {
                        definitions.insert_if_absent(name, definition);
                    }
                }
                Definition::Absolute(name, value, symbol_index) => {
                    if let Some(source) = definitions.get(name).and_then(|def| def.source()) {
                        if options.strict_absolutes && !(object_index == 0 && command.is_some()) {
                            let first = definition(&objects[source.0].symbols.at(source.1));
                            return Err(bald_error::resolution(
                                locations.duplicate(name, [(source.0, first), (object_index, None)]),
                            ));
                        }
                        if source < (object_index, symbol_index) {
                            continue;
                        }
                    }
                    if let Some(&old) = absolutes.get(name) {
                        if old != value && object_index == 0 && command.is_some() {
                            absolutes.insert(name, value);
                            continue;
                        }
                        if old != value
                            && let Some(command) = command
                            && command_names
                                .get_or_init(|| {
                                    command
                                        .symbols
                                        .iter()
                                        .filter(|s| s.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE)
                                        .map(|s| command.symbol_name(&s))
                                        .collect()
                                })
                                .contains(name)
                        {
                            continue;
                        }
                        // An earlier regular definition /OPT:REF collected won
                        // over this one. lld-link meets a later one too late.
                        if old != value && prepared.collected_definition(&objects[..object_index], name) {
                            continue;
                        }
                        ensure!(
                            allow_multiple_definition || old == value,
                            "conflicting absolute symbol {}{}",
                            prepared.spelling.name(name),
                            absolute_definers(objects, name, old, object_index)
                        );
                        if warn_multiple && old != value {
                            warnings.push(
                                format!(
                                    "duplicate absolute symbol `{}`: keeping {old:#x}, ignoring {value:#x}",
                                    String::from_utf8_lossy(name)
                                )
                                .into(),
                            );
                        }
                    }
                    absolutes.entry(name).or_insert(value);
                }
                Definition::Collected(name) if allow_multiple_definition => {
                    if warn_multiple && let Some(first) = definitions.get(name) {
                        warnings.push(
                            locations
                                .duplicate(
                                    name,
                                    [source(objects, first), (object_index, named(&objects[object_index], name))],
                                )
                                .into(),
                        );
                    }
                }
                // `duplicate` stops at the first that matters.
                Definition::Collected(_) => {}
            }
        }
        if duplicate == Some(last) {
            return Err(every_duplicate(par, objects, prepared, options));
        }
        if allow_multiple_definition {
            drop_later(&inputs[kept..], &definitions, &mut warnings);
        }
    }
    let mut symbols = Symbols {
        unresolved: FxHashSet::default(),
        null_weak: FxHashSet::default(),
        local_import_publics: Vec::new(),
        alias_publics,
        absolutes,
        definitions,
        local_rvas,
        public_sources: collect_publics.then(|| duplicates.into_iter().map(|(_, publics)| publics).collect()),
        warnings,
        short_aliases: [None, None],
    };
    // An input's definition these replace keeps no public.
    add_synthetic_definitions(&mut symbols, prepared, !options.stdcall.msvc || options.stdcall.mingw, options.gnu_ld);
    if let Some(command) = command {
        let names: Vec<&[u8]> = if command.symbols.len() <= symbols.definitions.len() {
            command.symbols.iter().map(|symbol| command.symbol_name(&symbol)).collect()
        } else {
            symbols
                .definitions
                .entries()
                .filter_map(|(name, _)| {
                    (symbols.absolutes.contains_key(name)
                        && command_names
                            .get_or_init(|| command.symbols.iter().map(|s| command.symbol_name(&s)).collect())
                            .contains(name))
                    .then_some(name)
                })
                .collect()
        };
        // GNU ld's own lists count even then.
        let made = |own: &Def| options.gnu_ld && own.source().is_none();
        for name in names {
            if symbols.definitions.get(name).is_some_and(made) {
                continue;
            }
            symbols.override_input(name);
            symbols.definitions.remove(name);
        }
    }
    before_aliases(&mut symbols)?;
    if prepared.gnu_ld {
        let names = prepared.symbols.weak_aliases.iter().map(|&(name, _)| name);
        symbols.null_weak = names
            .filter(|name| !symbols.absolutes.contains_key(name) && !symbols.definitions.contains_key(name))
            .collect();
    }
    resolve_local_weak_aliases(
        objects,
        prepared,
        &symbols.local_rvas,
        &mut symbols.definitions,
        &mut symbols.absolutes,
    );
    resolve_aliases(par, &mut symbols.definitions, &mut symbols.absolutes, prepared);
    let absolutes = &symbols.absolutes;
    symbols.null_weak.retain(|name| absolutes.get(name) == Some(&0));
    if collect_aliases {
        let roots = std::iter::once(options.image.entry.as_bytes())
            .chain(prepared.forced_symbols.iter().copied())
            .chain(prepared.export_requests.iter().map(|request| request.target_name().as_slice()));
        for root in roots {
            if let Some((&name, _)) = prepared.symbols.alternate_by_source.get_key_value(root) {
                symbols.alias_publics.push(name);
            }
        }
        // One of an import has no definition, as its slot and jump have none.
        symbols.alias_publics.retain(|name| match symbols.definitions.get(name) {
            Some(definition) => (definition.source())
                .is_some_and(|(oi, si)| objects[oi].symbol_name(&objects[oi].symbols.at(si)) != *name),
            None => !symbols.absolutes.contains_key(name),
        });
        symbols.alias_publics.sort_unstable();
        symbols.alias_publics.dedup();
    }
    let mut missing = Vec::new();
    let mut askers = None;
    for &name in &prepared.forced_symbols {
        if !symbols.definitions.contains_key(name)
            && !symbols.absolutes.contains_key(name)
            && !prepared.forced_imports.contains(name)
            && !bald_pe_image_base::is_alias(name, prepared.symbols.alias_limit(), |name| prepared.symbols.alias_target(name))
            // Missing CodeView PCH providers are diagnosed by the PDB writer.
            && !name.starts_with(b"__@@_PchSym_")
            // An ARM64EC link's `/ENTRY:f` names `#f` too, as lld-link's entry root aliases them.
            && !(prepared.arm64ec
                && bald_pe_arm64ec_names::mangled(name).is_some_and(|ec| symbols.definitions.contains_key(&ec)))
        {
            // Name the objects whose `.drectve` asked for it (LLD #35449).
            let (includes, entries) = askers.get_or_insert_with(|| (include_users(objects), entry_users(objects)));
            let users = includes.get(name).map_or(&[][..], Vec::as_slice);
            let users: Vec<&str> = users.iter().map(|&at| objects[at].name.as_str()).collect();
            let entry = |&&(_, value): &&(usize, &[u8])| {
                value == name || prepared.i386 && name.strip_prefix(b"_") == Some(value)
            };
            // `mingw_spelling`: GNU-style command lines have no `/INCLUDE`.
            let by = if options.error_limit.1 && users == [bald_coff_types::SyntheticObject::CommandLine.name()] {
                "--require-defined".to_owned()
            } else if name == b"__delayLoadHelper2" || name == b"___delayLoadHelper2@8" {
                "/DELAYLOAD".to_owned()
            } else if !users.is_empty() {
                format!("/INCLUDE in {}", users.join(", "))
            } else if let Some(&(at, _)) = entries.iter().find(entry) {
                format!("/ENTRY in {}", objects[at].name)
            } else {
                "/INCLUDE".to_owned()
            };
            let message = format!("undefined symbol `{}` forced by {by}", prepared.spelling.name(name));
            if !options.force_unresolved {
                missing.push(message);
                continue;
            }
            symbols.warnings.push(message.into());
            // A call to it is out of reach, unlike one to a real absolute zero.
            symbols.unresolved.insert(name);
            symbols.absolutes.insert(name, 0);
        }
    }
    if !missing.is_empty() {
        return Err(bald_pe_locations::failure(missing, options.error_limit));
    }
    Ok(symbols)
}

/// The object and place of a definition an input made.
fn source(objects: &[CoffObject<'_>], first: &Def) -> (usize, Option<Site>) {
    let (object, symbol) = first.source().unwrap();
    (object, definition(&objects[object].symbols.at(symbol)))
}

/// Where each name's first definition that a link collected is: its object,
/// and which of that object's events. Two are duplicates as two live ones are.
fn first_collected<'e, 'a: 'e>(
    others: impl Iterator<Item = &'e Vec<(usize, Definition<'a>)>>,
) -> FxHashMap<&'a [u8], (usize, usize)> {
    let mut first = FxHashMap::default();
    for (index, others) in others.enumerate() {
        for (at, (_, event)) in others.iter().enumerate() {
            if let Definition::Collected(name) = event {
                first.entry(*name).or_insert((index, at));
            }
        }
    }
    first
}

/// The place where `object` defines `name`.
fn named(object: &CoffObject<'_>, name: &[u8]) -> Option<Site> {
    (object.symbols.iter())
        .filter(|symbol| symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL)
        .filter(|symbol| object.symbol_name(symbol) == name)
        .find_map(|symbol| definition(&symbol))
}

/// lld's `>>> defined at` lines for an absolute `name` that is `old` in an
/// earlier object and another value in `object`.
/// The live definitions of a link in which each name has one at most, from
/// what planning gathered of the external symbols.
struct Gathered<'g, 'a> {
    objects: &'a [CoffObject<'a>],
    prepared: &'g Prepared<'a>,
}

impl<'g, 'a> Gathered<'g, 'a> {
    /// `None` where the symbols must be read again: a later step dropped
    /// sections, the link has no name table or allows several definitions, or
    /// a name has more than one, counting those that collection dropped.
    fn of(
        par: &bald_par::Par,
        objects: &'a [CoffObject<'a>],
        options: &bald_pe_write_plan::PeOptions,
        prepared: &'g Prepared<'a>,
    ) -> Option<Self> {
        let externals = &prepared.externals;
        let collects = par.iter(&externals.objects).any(|object| !object.collected.is_empty());
        let words = if collects { externals.count().div_ceil(64) } else { 0 };
        let dead: Vec<AtomicU64> = (0..words).map(|_| AtomicU64::new(0)).collect();
        // Whether a definition of the name with `id` was collected before.
        let again = |id: u32| dead[id as usize / 64].fetch_or(1 << (id % 64), Relaxed) >> (id % 64) & 1 != 0;
        let usable = externals.objects.len() == objects.len()
            && prepared.names.is_some()
            && options.script_sections.is_none()
            && !options.allow_multiple_definition
            && !options.force_multiple
            && externals.repeated().is_empty()
            && !par
                .iter(&externals.objects)
                .any(|object| object.collected.iter().any(|&(_, id)| externals.first(id).is_some() || again(id)));
        usable.then_some(Self { objects, prepared })
    }

    /// Whether all that the object at `index` adds are live definitions.
    fn is_plain(&self, index: usize, object: &CoffObject<'_>) -> bool {
        self.prepared.externals.objects[index].others.is_empty() && !object.symbol_index().undefined_locals
    }

    /// The symbols whose sections gave up their names.
    fn unnamed(&self, index: usize) -> Vec<usize> {
        let live = self.prepared.externals.objects[index].live.iter();
        live.filter(|live| live.replaced).map(|live| live.symbol as usize).collect()
    }

    fn publics(&self, index: usize) -> Vec<usize> {
        let live = self.prepared.externals.objects[index].live.iter();
        live.filter(|live| !live.replaced).map(|live| live.symbol as usize).collect()
    }

    fn definitions(&self, par: &bald_par::Par, table: &'a (dyn bald_coff::SymbolNames + 'a)) -> NameMap<'a, Def> {
        let Self { objects, prepared } = *self;
        let externals = &prepared.externals;
        let known = table.count();
        let live = |oi: usize| externals.objects[oi].live.iter().filter(|live| !live.replaced);
        let all = || par.into_iter(0..externals.objects.len());
        let counts: Vec<usize> = all().map(|oi| live(oi).count()).collect();
        let runs = all().map(|oi| {
            live(oi).map(move |live| {
                let placement = &prepared.placements[oi][live.section as usize];
                let rva = prepared.outsecs[placement.out.index()].rva + placement.off + u64::from(live.value);
                let named = (live.id as usize) < known;
                IdItem {
                    name: if named { b"" } else { objects[oi].symbol_name_of(live.symbol) },
                    id: if named { live.id } else { NONE },
                    value: Def::from_input(rva, placement.out, oi, live.symbol as usize),
                }
            })
        });
        NameMap::from_distinct_runs(par, runs, &counts, table)
    }

    /// The names with an `/ALTERNATENAME` that some object refers to.
    fn referenced_aliases(&self) -> Vec<&'a [u8]> {
        let externals = &self.prepared.externals;
        let referenced = |name: &&[u8]| externals.id(name).is_some_and(|id| externals.referenced(id).is_some());
        self.prepared.symbols.alternate_by_source.keys().copied().filter(referenced).collect()
    }
}

#[cold]
fn absolute_definers(objects: &[CoffObject<'_>], name: &[u8], old: u64, object: usize) -> String {
    let defines = |candidate: &&CoffObject<'_>| {
        candidate.symbols.iter().any(|symbol| {
            symbol.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE
                && symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                && u64::from(symbol.value) == old
                && candidate.symbol_name(&symbol) == name
        })
    };
    let first = objects[..object].iter().find(defines);
    (first.into_iter().chain([&objects[object]])).map(|object| format!("\n>>> defined at {}", object.name)).collect()
}

/// The error for every name the objects define twice: the merge stops at the
/// first, so their definitions are read again.
#[cold]
fn every_duplicate<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    prepared: &Prepared<'a>,
    options: &bald_pe_write_plan::PeOptions,
) -> anyhow::Error {
    let events: Vec<_> = par
        .iter(objects)
        .enumerate()
        .map(|(index, object)| {
            bald_pe_symbol_events::events(index, object, prepared, &options.command_absolute_values, false)
        })
        .collect();
    let mut first: FxHashMap<&[u8], (usize, usize)> = FxHashMap::default();
    for input in events.iter().flat_map(|events| &events.inputs) {
        if let Some(source) = input.value.source() {
            first.entry(input.name).or_insert(source);
        }
    }
    let locations = Locations::new(objects, prepared.spelling);
    let dead = first_collected(events.iter().map(|events| &events.others));
    let limit = options.error_limit.0;
    let mut messages = Vec::new();
    for (index, Events { inputs, others, .. }) in events.iter().enumerate() {
        let object = &objects[index];
        let later = (inputs.iter().enumerate())
            .filter_map(|(at, input)| Some((at, input.name, input.value.source()?)))
            .filter(|(_, name, source)| first[name] != *source)
            .map(|(at, name, (_, symbol))| ((at, true), name, definition(&object.symbols.at(symbol))));
        let collected = others.iter().enumerate().filter_map(|(at, (before, event))| match event {
            Definition::Collected(name) if first.contains_key(name) || dead[name] != (index, at) => {
                Some(((*before, false), *name, named(object, name)))
            }
            Definition::Collected(_)
            | Definition::Absolute(..)
            | Definition::Section(_)
            | Definition::Alias(_)
            | Definition::Error(_) => None,
        });
        let mut found: Vec<_> = later.chain(collected).collect();
        found.sort_by_key(|&(at, ..)| at);
        for (_, name, site) in found {
            let earlier = match first.get(name) {
                Some(&(earlier, symbol)) => (earlier, definition(&objects[earlier].symbols.at(symbol))),
                None => (dead[name].0, named(&objects[dead[name].0], name)),
            };
            messages.push(locations.duplicate(name, [earlier, (index, site)]));
            // One past the limit, so that the error still says there are more.
            if limit != 0 && messages.len() > limit {
                return bald_pe_locations::failure(messages, options.error_limit);
            }
        }
    }
    bald_pe_locations::failure(messages, options.error_limit)
}

/// The objects whose `.drectve` has an `/INCLUDE` of each name, in order.
fn include_users<'a>(objects: &'a [CoffObject<'_>]) -> FxHashMap<&'a [u8], Vec<usize>> {
    let mut users = FxHashMap::<_, Vec<_>>::default();
    for (at, object) in objects.iter().enumerate() {
        for value in object.directive_values(DirectiveOption::Include) {
            let users = users.entry(value).or_default();
            if users.last() != Some(&at) {
                users.push(at);
            }
        }
    }
    users
}

/// The `/ENTRY` names in the objects' `.drectve`, in order.
fn entry_users<'a>(objects: &'a [CoffObject<'_>]) -> Vec<(usize, &'a [u8])> {
    let entries = |(at, object): (usize, &'a CoffObject<'_>)| {
        object.directive_values(DirectiveOption::Entry).map(move |value| (at, value))
    };
    objects.iter().enumerate().flat_map(entries).collect()
}

fn add_synthetic_definitions<'a>(symbols: &mut Symbols<'a>, prepared: &Prepared<'a>, mingw: bool, gnu: bool) {
    // CRTs reference the bounds even when auto-import is disabled. LLD has reserved an empty data home; GNU may
    // alias the first section instead. Preserve input-provided bounds for that GNU fallback.
    let bounds = mingw
        .then(|| prepared.runtime_pseudo_reloc.or_else(|| prepared.order.first().map(|&out| (out, 0, 0))))
        .flatten();
    if let Some((out, offset, size)) = bounds {
        let start = prepared.outsecs[out.index()].rva + offset;
        // Both the 64-bit C spelling and i386's, with its leading underscore.
        for (name, rva) in [
            (b"__RUNTIME_PSEUDO_RELOC_LIST__".as_slice(), start),
            (b"___RUNTIME_PSEUDO_RELOC_LIST__".as_slice(), start),
            (b"__RUNTIME_PSEUDO_RELOC_LIST_END__".as_slice(), start + size),
            (b"___RUNTIME_PSEUDO_RELOC_LIST_END__".as_slice(), start + size),
        ] {
            if !gnu && !prepared.i386 && name.starts_with(b"___") {
                continue;
            }
            if prepared.runtime_pseudo_reloc.is_some() {
                symbols.override_input(name);
                symbols.replace_definition(name, Def::synthetic(rva, out));
            } else {
                symbols.definitions.insert_if_absent(name, Def::synthetic(rva, out));
            }
        }
    }
    let planned = &prepared.symbols;
    if let Some(common) = planned.common_out {
        let base = prepared.outsecs[common.index()].rva;
        for (name, offset) in &planned.common_place {
            symbols.definitions.insert_if_absent(name, Def::synthetic(base + offset, common));
        }
    }
    for (common, (out, offset)) in planned.script_commons.iter().filter_map(|c| Some((c, c.elsewhere?))) {
        let rva = prepared.outsecs[out.index()].rva + offset;
        symbols.definitions.insert_if_absent(common.name, Def::synthetic(rva, out));
    }
    for (name, list) in [
        (b"__CTOR_LIST__".as_slice(), planned.ctor_list),
        (b"__DTOR_LIST__".as_slice(), planned.dtor_list),
        (b"___CTOR_LIST__".as_slice(), planned.ctor_list),
        (b"___DTOR_LIST__".as_slice(), planned.dtor_list),
    ] {
        if !gnu && !prepared.i386 && name.starts_with(b"___") {
            continue;
        }
        // The linker's list wins over an input's, also for that input (see GNU ld's script).
        if let Some(list) = list {
            symbols.override_input(name);
            let rva = prepared.outsecs[list.out.index()].rva + list.start;
            symbols.replace_definition(name, Def::synthetic(rva, list.out));
        }
    }
}

fn resolve_local_weak_aliases<'a>(
    objects: &'a [CoffObject<'a>],
    prepared: &Prepared<'a>,
    locals: &LocalRvas,
    definitions: &mut NameMap<'a, Def>,
    absolutes: &mut FxHashMap<&'a [u8], u64>,
) {
    for alias in &prepared.symbols.local_weak {
        let name = alias.name;
        if definitions.contains_key(name) || absolutes.contains_key(name) {
            continue;
        }
        let oi = alias.object;
        let id = alias.target;
        let fallback = &objects[oi].symbols.at(id.index());
        if fallback.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL {
            continue;
        }
        if fallback.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE {
            absolutes.insert(name, u64::from(fallback.value));
        } else if fallback.section_number > 0 {
            let rva =
                locals.object(oi, &objects[oi], &prepared.placements[oi]).and_then(|object| object.get(id.index()));
            if let Some(rva) = rva.filter(|&rva| rva != NO_RVA) {
                let placement = prepared.placements[oi][fallback.section_number as usize - 1];
                definitions.insert(name, Def::from_input(rva, placement.out, oi, id.index()));
            }
        }
    }
}

fn resolve_aliases<'a>(
    par: &bald_par::Par,
    definitions: &mut NameMap<'a, Def>,
    absolutes: &mut FxHashMap<&'a [u8], u64>,
    prepared: &Prepared<'a>,
) {
    let symbols = &prepared.symbols;
    // Ordinary images have no input absolute definitions. Keep their existing
    // alias path, without extra per-alias hash lookups or allocations.
    if !absolutes.is_empty() {
        resolve_absolute_aliases(
            par,
            definitions,
            absolutes,
            &symbols.weak_aliases,
            &symbols.directive_aliases,
            &symbols.coff_weak_by_source,
        );
        return;
    }
    let weak = symbols.weak_aliases.iter().filter(|(name, _)| *name != b"__ImageBase");
    let directives =
        symbols.directive_aliases.iter().filter(|(from, _)| !symbols.coff_weak_by_source.contains_key(from));
    let aliases = define_direct(par, definitions, &FxHashMap::default(), weak.chain(directives));
    settle(aliases.iter().copied(), |name, fallback| {
        if !definitions.contains_key(name)
            && let Some(definition) = definitions.get(fallback).copied()
        {
            definitions.insert(name, definition);
            return true;
        }
        false
    });
}

/// Define, of `aliases`, each name with no definition whose fallback has
/// one, found in parallel: nearly all. The rest is returned, in order. Where
/// a name of those has another alias, which of the two resolves first is for
/// the passes over all of them to say, so none is defined.
fn define_direct<'a: 'b, 'b>(
    par: &bald_par::Par,
    definitions: &mut NameMap<'a, Def>,
    absolutes: &FxHashMap<&'a [u8], u64>,
    aliases: impl Iterator<Item = &'b (&'a [u8], &'a [u8])>,
) -> Vec<&'b (&'a [u8], &'a [u8])> {
    let aliases: Vec<_> = aliases.collect();
    let known = &*definitions;
    let found: Vec<(bool, Option<usize>, Option<Def>)> = (par.iter(&aliases).with_min_len(256))
        .map(|(name, fallback)| {
            let id = known.id_of(name);
            let open = known.get_at(id, || name).is_none() && !absolutes.contains_key(name);
            (open, id, known.get(fallback).filter(|_| open).copied())
        })
        .collect();
    let rows = || aliases.iter().zip(&found);
    let left: Vec<&[u8]> =
        rows().filter(|(_, (open, _, definition))| *open && definition.is_none()).map(|(alias, _)| alias.0).collect();
    let names: FxHashSet<&[u8]> = left.iter().copied().collect();
    let shared = || rows().any(|(alias, (.., definition))| definition.is_some() && names.contains(alias.0));
    if names.len() < left.len() || !left.is_empty() && shared() {
        return aliases;
    }
    let defined = (par.iter(&aliases).zip(&found)).filter_map(|((name, _), &(_, id, found))| Some((id, *name, found?)));
    let defined: Vec<_> = defined.collect();
    definitions.insert_absent(par, defined);
    // Only one whose fallback has a definition now, or is one of these
    // names itself, can still get one.
    let known = &*definitions;
    let left = (par.iter(&aliases).zip(&found)).filter(|((_, fallback), (open, _, definition))| {
        *open
            && definition.is_none()
            && (names.contains(fallback) || known.contains_key(fallback) || absolutes.contains_key(fallback))
    });
    let left: Vec<_> = left.map(|(&alias, _)| alias).collect();
    left
}

/// Define aliases in order, pass after pass, until a pass defines none.
/// `define` returns whether it did. Past a few passes, only the aliases of
/// newly defined names are tried again, at their turns.
fn settle<'a: 'b, 'b>(
    aliases: impl Iterator<Item = &'b (&'a [u8], &'a [u8])> + Clone,
    mut define: impl FnMut(&'a [u8], &'a [u8]) -> bool,
) {
    for _ in 0..4 {
        let mut defined = false;
        for &(name, fallback) in aliases.clone() {
            defined |= define(name, fallback);
        }
        if !defined {
            return;
        }
    }
    let aliases: Vec<_> = aliases.collect();
    let mut dependents: FxHashMap<&[u8], Vec<usize>> = FxHashMap::default();
    for (at, (_, fallback)) in aliases.iter().enumerate() {
        dependents.entry(fallback).or_default().push(at);
    }
    let mut turns: BinaryHeap<_> = (0..aliases.len()).map(|at| Reverse((0, at))).collect();
    while let Some(Reverse((pass, at))) = turns.pop() {
        let &(name, fallback) = aliases[at];
        if define(name, fallback) {
            let dependents = dependents.get(name).into_iter().flatten();
            turns.extend(dependents.map(|&next| Reverse((pass + usize::from(next <= at), next))));
        }
    }
}

/// Resolve COFF weak and alternate names while preserving strong absolute bindings.
pub fn resolve_absolute_aliases<'a>(
    par: &bald_par::Par,
    definitions: &mut NameMap<'a, Def>,
    absolutes: &mut FxHashMap<&'a [u8], u64>,
    weak: &[(&'a [u8], &'a [u8])],
    alternate: &[(&'a [u8], &'a [u8])],
    coff_weak: &FxHashMap<&'a [u8], &'a [u8]>,
) {
    let eligible = alternate.iter().filter(|(name, _)| !coff_weak.contains_key(name));
    let aliases = weak.iter().chain(eligible).filter(|(name, _)| *name != b"__ImageBase");
    let aliases = define_direct(par, definitions, absolutes, aliases);
    settle(aliases.iter().copied(), |name, fallback| {
        if definitions.contains_key(name) || absolutes.contains_key(name) {
            return false;
        }
        if let Some(definition) = definitions.get(fallback).copied() {
            definitions.insert(name, definition);
        } else if let Some(value) = absolutes.get(fallback).copied() {
            absolutes.insert(name, value);
        } else {
            return false;
        }
        true
    });
}

/// [`import_addresses`] for a count of distinct addresses before layout: in
/// an ARM64EC image, x64 code's `__imp_` names have slots of their own.
pub fn provisional_import_addresses(prepared: &Prepared<'_>) -> ImportAddresses {
    let mut imports = import_addresses(prepared);
    if prepared.arm64ec {
        imports.x64_slots = imports.slots.iter().map(|(name, &slot)| (name.clone(), slot | 1 << 62)).collect();
    }
    imports
}

pub fn import_addresses(prepared: &Prepared<'_>) -> ImportAddresses {
    let idata_rva = prepared.idata_section.map(|section| prepared.outsecs[section.id().index()].rva).unwrap_or(0);
    let iat_rva = idata_rva + prepared.idata_plan.iat_off;
    let mut slots: FxHashMap<BString, u64> =
        prepared.idata_plan.iat_slots.iter().map(|(name, &offset)| (name.clone(), iat_rva + offset)).collect();
    if let Some(layout) = prepared.delay_layout {
        let rva = prepared.outsecs[layout.writable.index()].rva + layout.writable_off;
        slots.extend(prepared.delay_plan.slots.iter().map(|(name, offset)| (name.clone(), rva + offset)));
    }
    let thunks = prepared.text_idx.map_or_else(FxHashMap::default, |text| {
        prepared
            .thunk_syms
            .iter()
            .enumerate()
            .map(|(index, name)| {
                (
                    name.clone(),
                    prepared.outsecs[text.index()].rva + prepared.thunk_base + prepared.thunk_offset(index).unwrap(),
                )
            })
            .collect()
    });
    ImportAddresses { idata_rva, slots, thunks, x64_slots: FxHashMap::default(), chunks: Vec::new() }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn include_users_are_listed_once_in_input_order() {
        let object = |directives: &str| {
            let mut bytes = vec![0; 60];
            bytes[..4].copy_from_slice(&[0x64, 0x86, 1, 0]);
            bytes[20..28].copy_from_slice(b".drectve");
            bytes[36..40].copy_from_slice(&(directives.len() as u32).to_le_bytes());
            bytes[40..44].copy_from_slice(&60u32.to_le_bytes());
            bytes[56..60].copy_from_slice(&0x0010_0a00u32.to_le_bytes());
            bytes.extend_from_slice(directives.as_bytes());
            bytes
        };
        let data =
            ["/include:b /include:a /include:b", "/include:B", "", "/include:a /include:c /include:b"].map(object);
        let objects = data.each_ref().map(|data| CoffObject::parse("x.obj", data).unwrap());
        let users = include_users(&objects);
        let expected = [(&b"a"[..], vec![0, 3]), (b"b", vec![0, 3]), (b"B", vec![1]), (b"c", vec![3])];
        assert_eq!(users, expected.into_iter().collect());
    }
}
