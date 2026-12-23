use anyhow::{Result, ensure};
use bald_coff::CoffObject;
use bald_coff_directive_option::DirectiveOption;
use bald_pe_locations::{Locations, Site, definition};
use bald_pe_names::names::NameMap;
use bald_pe_resolve_target::RelocTargetContext;
use bald_pe_section_symbols as section_symbols;
use bald_pe_symbol_events::Definition;
use bald_pe_write_plan::{Def, NO_RVA};
use bald_pe_write_prepare::Prepared;
use bstr::BString;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Reverse;
use std::collections::BinaryHeap;

pub struct Symbols<'a> {
    pub absolutes: FxHashMap<&'a [u8], u64>,
    pub unresolved: FxHashSet<&'a [u8]>,
    /// GNU-style links: names whose only value is a weak reference's null.
    pub null_weak: FxHashSet<&'a [u8]>,
    pub definitions: NameMap<'a, Def>,
    pub local_rvas: Vec<Vec<u64>>,
    pub public_sources: Option<Vec<Vec<usize>>>,
    /// Synthesized local IAT names that need publics but have no input section.
    pub local_import_publics: Vec<&'a [u8]>,
    /// Referenced alternate names materialized at a native fallback definition.
    pub alias_publics: Vec<&'a [u8]>,
    /// `/FORCE` diagnostics: duplicates and unresolved roots the link kept.
    pub warnings: Vec<bald_pe_warning::Warning>,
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
            alternate_names: &prepared.alternate_by_source,
            coff_weak: &prepared.coff_weak_by_source,
            local_rvas: &[],
            placements: &[],
            import_slot_rvas: &imports.slots,
            thunk_rvas: &imports.thunks,
            x64_import_slots: imports.x64_slots(),
            null_weak: &self.null_weak,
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
    pub fn seen_by(&self, object: &CoffObject<'_>, name: &[u8], rva: u64) -> u64 {
        let slot = || {
            let import = name.strip_prefix(b"__imp_")?;
            (self.slots.get(import) == Some(&rva)).then(|| self.x64_slots.get(import).copied())?
        };
        let x64 = object.header.machine == bald_coff_types::IMAGE_FILE_MACHINE_AMD64;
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
        && !prepared.directive_aliases.is_empty()
        && objects.iter().any(|object| {
            object.directive_values(bald_coff_directive_option::DirectiveOption::AlternateName).next().is_some()
        });
    let pending: Vec<_> = par
        .iter(objects)
        .enumerate()
        .map(|(index, object)| {
            bald_pe_symbol_events::events(index, object, prepared, &options.command_absolute_values, collect_aliases)
        })
        .collect();
    // With the link's name table, the definitions are indexed by name ID.
    let mut definitions = match prepared.names {
        Some(table) => {
            let groups: Vec<Vec<_>> = par
                .iter(&pending)
                .enumerate()
                .map(|(object_index, (_, events))| {
                    let ids = objects[object_index].name_ids(table.table());
                    let id = |symbol: usize| ids.and_then(|ids| ids.get(symbol)).copied().filter(|&id| id != u32::MAX);
                    (events.iter())
                        .filter_map(|event| {
                            let Definition::Input(name, definition, symbol) = event else { return None };
                            Some((*name, id(*symbol), *definition))
                        })
                        .collect()
                })
                .collect();
            NameMap::from_groups_with_ids(par, &groups, table, |_, _| {})
        }
        None => {
            let groups: Vec<Vec<_>> = par
                .iter(&pending)
                .map(|(_, events)| {
                    (events.iter())
                        .filter_map(|event| {
                            if let Definition::Input(name, definition, _) = event {
                                Some((*name, *definition))
                            } else {
                                None
                            }
                        })
                        .collect()
                })
                .collect();
            NameMap::from_groups(par, &groups, |_, _| {})
        }
    };
    // Each name's first input definition, as `definitions` holds it, by name
    // ID where every input definition's symbol has one: found without
    // hashing each name again.
    let first_by_id = prepared.names.and_then(|table| {
        let mut first = vec![u64::MAX; table.count()];
        for (object_index, (_, events)) in pending.iter().enumerate() {
            let ids = objects[object_index].name_ids(table.table())?;
            for event in events {
                if let Definition::Input(_, _, symbol_index) = event {
                    let slot = first.get_mut(*ids.get(*symbol_index)? as usize)?;
                    if *slot == u64::MAX {
                        *slot = ((object_index as u64) << 32) | *symbol_index as u64;
                    }
                }
            }
        }
        Some((first, table.table()))
    });
    let collect_publics =
        !allow_multiple_definition && prepared.debug_plan.as_ref().is_some_and(|debug| debug.has_pdb());
    let duplicates: Vec<_> = par
        .iter(&pending)
        .enumerate()
        .map(|(object_index, (_, events))| {
            let mut publics = Vec::new();
            if allow_multiple_definition {
                return (None, publics);
            }
            let duplicate = events.iter().enumerate().find_map(|(index, event)| {
                match event {
                    Definition::Input(name, _, symbol_index) => {
                        let by_id = first_by_id.as_ref().and_then(|(first, table)| {
                            let id = objects[object_index].name_ids(*table)?[*symbol_index];
                            first.get(id as usize).map(|&source| ((source >> 32) as usize, source as u32 as usize))
                        });
                        let (first_object, first_symbol) = by_id.unwrap_or_else(|| {
                            definitions
                                .get(name)
                                .and_then(|first| first.source())
                                .expect("every input definition was indexed")
                        });
                        if (first_object, first_symbol) != (object_index, *symbol_index) {
                            return Some(index);
                        }
                        if collect_publics {
                            publics.push(*symbol_index);
                        }
                    }
                    Definition::Collected(name) => {
                        if definitions.contains_key(name) {
                            return Some(index);
                        }
                    }
                    Definition::Absolute(..) | Definition::Section(_) | Definition::Alias(_) | Definition::Error(_) => {
                    }
                }
                None
            });
            (duplicate, publics)
        })
        .collect();
    let locations = Locations::new(objects, prepared.spelling);
    let mut alias_publics = Vec::new();
    let mut local_rvas = Vec::with_capacity(objects.len());
    let mut absolutes = FxHashMap::default();
    let command = objects.first().filter(|object| bald_coff_types::SyntheticObject::Defsym.is(&object.name));
    let command_names = bald_par::Once::<FxHashSet<&[u8]>>::new();
    for (object_index, (mut local, events)) in pending.into_iter().enumerate() {
        for (event_index, event) in events.into_iter().enumerate() {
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
                            let first = definition(&objects[source.0].symbols[source.1]);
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
                                        .map(|s| command.symbol_name(s))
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
                Definition::Input(name, _, symbol_index) if allow_multiple_definition => {
                    if let Some(first) = definitions.get(name)
                        && !first.is_source(object_index, symbol_index)
                    {
                        if warn_multiple {
                            warnings.push(
                                locations
                                    .duplicate(
                                        name,
                                        [
                                            source(objects, first),
                                            (object_index, definition(&objects[object_index].symbols[symbol_index])),
                                        ],
                                    )
                                    .into(),
                            );
                        }
                        // References, even from this object, resolve to the
                        // first definition, as in lld-link and ld.
                        local[symbol_index] = NO_RVA;
                    }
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
                Definition::Input(..) | Definition::Collected(_) => {
                    if duplicates[object_index].0 == Some(event_index) {
                        return Err(every_duplicate(par, objects, prepared, options));
                    }
                }
            }
        }
        local_rvas.push(local);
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
    };
    // An input's definition these replace keeps no public.
    add_synthetic_definitions(&mut symbols, prepared, !options.stdcall.msvc || options.stdcall.mingw, options.gnu_ld);
    if let Some(command) = command {
        let names: Vec<&[u8]> = if command.symbols.len() <= symbols.definitions.len() {
            command.symbols.iter().map(|symbol| command.symbol_name(symbol)).collect()
        } else {
            symbols
                .definitions
                .entries()
                .filter_map(|(name, _)| {
                    (symbols.absolutes.contains_key(name)
                        && command_names
                            .get_or_init(|| command.symbols.iter().map(|s| command.symbol_name(s)).collect())
                            .contains(name))
                    .then_some(name)
                })
                .collect()
        };
        for name in names {
            if let Some(previous) = symbols.definitions.remove(name)
                && let Some((object, index)) = previous.source()
            {
                symbols.local_rvas[object][index] = NO_RVA;
                symbols.public_sources = None;
            }
        }
    }
    before_aliases(&mut symbols)?;
    if prepared.gnu_ld {
        let names = prepared.weak_aliases.iter().map(|&(name, _)| name);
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
    resolve_aliases(&mut symbols.definitions, &mut symbols.absolutes, prepared);
    let absolutes = &symbols.absolutes;
    symbols.null_weak.retain(|name| absolutes.get(name) == Some(&0));
    if collect_aliases {
        let roots = std::iter::once(options.image.entry.as_bytes())
            .chain(prepared.forced_symbols.iter().copied())
            .chain(prepared.export_requests.iter().map(|request| request.target_name().as_slice()));
        for root in roots {
            if let Some((&name, _)) = prepared.alternate_by_source.get_key_value(root) {
                symbols.alias_publics.push(name);
            }
        }
        symbols.alias_publics.retain(|name| {
            symbols
                .definitions
                .get(name)
                .and_then(|d| d.source())
                .is_some_and(|(oi, si)| objects[oi].symbol_name(&objects[oi].symbols[si]) != *name)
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
            && !is_image_base_alias(name, prepared)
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
    (object, definition(&objects[object].symbols[symbol]))
}

/// The place where `object` defines `name`.
fn named(object: &CoffObject<'_>, name: &[u8]) -> Option<Site> {
    (object.symbols.iter())
        .filter(|symbol| symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL)
        .filter(|symbol| object.symbol_name(symbol) == name)
        .find_map(definition)
}

/// lld's `>>> defined at` lines for an absolute `name` that is `old` in an
/// earlier object and another value in `object`.
#[cold]
fn absolute_definers(objects: &[CoffObject<'_>], name: &[u8], old: u64, object: usize) -> String {
    let defines = |candidate: &&CoffObject<'_>| {
        candidate.symbols.iter().any(|symbol| {
            symbol.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE
                && symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                && u64::from(symbol.value) == old
                && candidate.symbol_name(symbol) == name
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
            bald_pe_symbol_events::events(index, object, prepared, &options.command_absolute_values, false).1
        })
        .collect();
    let mut first: FxHashMap<&[u8], (usize, usize)> = FxHashMap::default();
    for (object, events) in events.iter().enumerate() {
        for event in events {
            if let Definition::Input(name, _, symbol) = event {
                first.entry(name).or_insert((object, *symbol));
            }
        }
    }
    let locations = Locations::new(objects, prepared.spelling);
    let limit = options.error_limit.0;
    let mut messages = Vec::new();
    for (index, events) in events.iter().enumerate() {
        let object = &objects[index];
        for event in events {
            let (name, site) = match event {
                Definition::Input(name, _, symbol) if first[name] != (index, *symbol) => {
                    (*name, definition(&object.symbols[*symbol]))
                }
                Definition::Collected(name) if first.contains_key(name) => (*name, named(object, name)),
                Definition::Input(..)
                | Definition::Collected(_)
                | Definition::Absolute(..)
                | Definition::Section(_)
                | Definition::Alias(_)
                | Definition::Error(_) => continue,
            };
            let (earlier, symbol) = first[name];
            let earlier = (earlier, definition(&objects[earlier].symbols[symbol]));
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

// Header addresses have no output section and therefore no Def entry.
// Only otherwise unresolved /INCLUDE roots need this bounded alias walk.
fn is_image_base_alias<'a>(mut name: &'a [u8], prepared: &Prepared<'a>) -> bool {
    for _ in 0..=prepared.coff_weak_by_source.len() + prepared.alternate_by_source.len() {
        if name == b"__ImageBase" {
            return true;
        }
        let Some(&next) = prepared.coff_weak_by_source.get(name).or_else(|| prepared.alternate_by_source.get(name))
        else {
            break;
        };
        name = next;
    }
    false
}

fn add_synthetic_definitions<'a>(symbols: &mut Symbols<'a>, prepared: &Prepared<'a>, mingw: bool, gnu: bool) {
    // CRTs reference the bounds even when auto-import is disabled. LLD has
    // reserved an empty data home; GNU may alias the first section instead.
    // Preserve input-provided bounds for that GNU fallback.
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
                symbols.replace_definition(name, Def::synthetic(rva, out));
            } else {
                symbols.definitions.insert_if_absent(name, Def::synthetic(rva, out));
            }
        }
    }
    if let Some(common) = prepared.common_out {
        let base = prepared.outsecs[common.index()].rva;
        for (name, offset) in &prepared.common_place {
            symbols.definitions.insert_if_absent(name, Def::synthetic(base + offset, common));
        }
    }
    for (common, (out, offset)) in prepared.script_commons.iter().filter_map(|c| Some((c, c.elsewhere?))) {
        let rva = prepared.outsecs[out.index()].rva + offset;
        symbols.definitions.insert_if_absent(common.name, Def::synthetic(rva, out));
    }
    for (name, out) in [
        (b"__CTOR_LIST__".as_slice(), prepared.ctor_list_out),
        (b"__DTOR_LIST__".as_slice(), prepared.dtor_list_out),
        (b"___CTOR_LIST__".as_slice(), prepared.ctor_list_out),
        (b"___DTOR_LIST__".as_slice(), prepared.dtor_list_out),
    ] {
        if !gnu && !prepared.i386 && name.starts_with(b"___") {
            continue;
        }
        // The linker's list wins over an input's (see GNU ld's script).
        if let Some(out) = out {
            symbols.replace_definition(name, Def::synthetic(prepared.outsecs[out.index()].rva, out));
        }
    }
}

fn resolve_local_weak_aliases<'a>(
    objects: &'a [CoffObject<'a>],
    prepared: &Prepared<'a>,
    locals: &[Vec<u64>],
    definitions: &mut NameMap<'a, Def>,
    absolutes: &mut FxHashMap<&'a [u8], u64>,
) {
    for alias in &prepared.local_weak {
        let name = alias.name;
        if name == b"__ImageBase" || definitions.contains_key(name) || absolutes.contains_key(name) {
            continue;
        }
        let oi = alias.object;
        let id = alias.target;
        let fallback = &objects[oi].symbols[id.index()];
        if fallback.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL {
            continue;
        }
        if fallback.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE {
            absolutes.insert(name, u64::from(fallback.value));
        } else if fallback.section_number > 0 {
            let rva = locals[oi][id.index()];
            if rva != NO_RVA {
                let placement = prepared.placements[oi][fallback.section_number as usize - 1];
                definitions.insert(name, Def::from_input(rva, placement.out, oi, id.index()));
            }
        }
    }
}

fn resolve_aliases<'a>(
    definitions: &mut NameMap<'a, Def>,
    absolutes: &mut FxHashMap<&'a [u8], u64>,
    prepared: &Prepared<'a>,
) {
    // Ordinary images have no input absolute definitions. Keep their existing
    // alias path, without extra per-alias hash lookups or allocations.
    if !absolutes.is_empty() {
        resolve_absolute_aliases(
            definitions,
            absolutes,
            &prepared.weak_aliases,
            &prepared.directive_aliases,
            &prepared.coff_weak_by_source,
        );
        return;
    }
    let weak = prepared.weak_aliases.iter().filter(|(name, _)| *name != b"__ImageBase");
    let directives =
        prepared.directive_aliases.iter().filter(|(from, _)| !prepared.coff_weak_by_source.contains_key(from));
    settle(weak.chain(directives), |name, fallback| {
        if !definitions.contains_key(name)
            && let Some(definition) = definitions.get(fallback).copied()
        {
            definitions.insert(name, definition);
            return true;
        }
        false
    });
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
    definitions: &mut NameMap<'a, Def>,
    absolutes: &mut FxHashMap<&'a [u8], u64>,
    weak: &[(&'a [u8], &'a [u8])],
    alternate: &[(&'a [u8], &'a [u8])],
    coff_weak: &FxHashMap<&'a [u8], &'a [u8]>,
) {
    let eligible = alternate.iter().filter(|(name, _)| !coff_weak.contains_key(name));
    settle(weak.iter().chain(eligible), |name, fallback| {
        if name == b"__ImageBase" || definitions.contains_key(name) || absolutes.contains_key(name) {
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
    let mut slots: FxHashMap<BString, u64> =
        prepared.idata_plan.slot_off.iter().map(|(name, &offset)| (name.clone(), idata_rva + offset)).collect();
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
