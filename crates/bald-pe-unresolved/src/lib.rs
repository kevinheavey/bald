use anyhow::Result;
use bald_coff::CoffObject;
use bald_coff_archive::{IMPORT_TYPE_CODE, ShortImport};
use bald_coff_index::External;
use bald_coff_types::{IMAGE_SYM_CLASS_STATIC, IMAGE_SYM_CLASS_WEAK_EXTERNAL, SymbolId};
use bald_name_table::{KeyedMap, KeyedSet};
use bald_pe_image_layout::symbols::{ImportAddresses, Symbols};
use bald_pe_local_rvas::Locals;
use bald_pe_locations::{Locations, References, Site};
use bald_pe_names::set::NameSet;
use bald_pe_placements::Placements;
use bald_pe_resolve_target::{DiscardedLocal, RelocTargetContext, resolve_name, resolve_target};
use bald_pe_write_prepare::Prepared;
use bstr::BString;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

/// Own option-root spellings separately from the mutable output-section plan.
/// Only /FORCE needs to retain these additional absolute-zero definitions.
pub fn roots(prepared: &Prepared<'_>, entry: Option<&str>, force: bool) -> Vec<BString> {
    if !force {
        return Vec::new();
    }
    entry
        .into_iter()
        .map(BString::from)
        .chain(prepared.export_requests.iter().filter(|r| !r.is_forwarder()).map(|r| r.target_name().clone()))
        .chain(prepared.dropped_exports.iter().map(|(_, target)| target.clone()))
        .collect()
}

/// Report the relocation targets no definition, import or alias resolves.
/// Live sections' references are checked as relocations apply; this checks
/// them only for `force` (`/FORCE:UNRESOLVED`), which warns and defines each
/// as absolute zero, as lld-link does. An lld-link-style link (`lld_link`)
/// checks the COMDATs /OPT:REF collected as well: lld-link resolves symbols
/// before it collects anything, so what such a COMDAT refers to must be
/// defined too, there or in another collected COMDAT, or imported from
/// `library_imports` (which a collected COMDAT's reference alone gives no
/// import entry). Call it once every linker-defined symbol is defined.
#[expect(clippy::too_many_arguments, reason = "the parallel-work token beside the link's tables")]
pub fn report<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    prepared: &Prepared<'a>,
    symbols: &mut Symbols<'a>,
    (imports, library_imports): (&ImportAddresses, &[ShortImport]),
    (force, lld_link, gnu, mingw): (bool, bool, bool, bool),
    roots: &'a [BString],
    (error_limit, mingw_spelling): (usize, bool),
    warnings: &mut Vec<bald_pe_warning::Warning>,
) -> Result<()> {
    if !force && !lld_link {
        return Ok(());
    }
    let scan = (force, lld_link, mingw);
    // Like lld-link, report every missing name, not just the first.
    let missing = unresolved(par, objects, prepared, symbols, (imports, library_imports), scan);
    if !force {
        return if missing.is_empty() {
            Ok(())
        } else {
            Err(failure(par, objects, prepared, missing, gnu, (error_limit, mingw_spelling)))
        };
    }
    let uses = uses(par, objects, prepared, &missing, gnu);
    let messages = messages(objects, prepared, &missing, &uses);
    for (((name, object), uses), text) in missing.into_iter().zip(uses).zip(messages) {
        // Anti-dependencies and symbol table entries are uses without a place.
        let users: String = std::iter::once(&object)
            .chain(uses.objects().iter().filter(|&&user| user != object))
            .map(|&user| format!("{}\n", objects[user].name))
            .collect();
        warnings.push(bald_pe_warning::Warning::Undefined {
            symbol: String::from_utf8_lossy(name).into_owned(),
            users,
            text,
        });
        // Keep missing names separate: every u64, including MAX, is a valid absolute.
        symbols.unresolved.insert(name);
        // GNU BFD binds a missing relocation to the source output section.
        symbols.absolutes.insert(name, if gnu { u64::MAX } else { 0 });
    }
    if force {
        // These undefined references originate in options, so an object's
        // relocation or symbol table need not mention them at all.
        let context = symbols.name_context(prepared, imports);
        let missing: KeyedSet<_> =
            roots.iter().map(|s| s.as_slice()).filter(|name| resolve_name(name, &context, || None).is_err()).collect();
        let mut missing: Vec<_> = missing.into_iter().collect();
        missing.sort_unstable();
        for name in missing {
            warnings
                .push(bald_pe_names::undefined_symbol(name, "\n>>> referenced by <root>", prepared.spelling).into());
            symbols.unresolved.insert(name);
            symbols.absolutes.insert(name, 0);
        }
    }
    Ok(())
}

/// The error a GNU link fails with when applying its relocations returned
/// `failed`: one for every name that live sections refer to and nothing
/// defines, or `failed` itself if there is none. An undefined name may first
/// show as another failure, such as a weak reference's null out of reach.
#[cold]
pub fn explain<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    prepared: &Prepared<'a>,
    (symbols, imports): (&Symbols<'a>, &ImportAddresses),
    (mingw, error_limit): (bool, (usize, bool)),
    failed: anyhow::Error,
) -> anyhow::Error {
    // An unsupported relocation or damaged input is reported as it is.
    if !matches!(bald_error::category_in(&failed), None | Some(bald_error_core::ErrorKind::SymbolResolution)) {
        return failed;
    }
    // References to these are cleared (`bald_pe_image_relocations`).
    let cleared = bald_pe_resolve_target::script_discards(objects, &prepared.placements);
    let found: Vec<Vec<&[u8]>> = par
        .iter(objects)
        .enumerate()
        .map(|(object_index, object)| {
            let placements = &prepared.placements[object_index];
            let context = RelocTargetContext {
                objects,
                local_rvas: symbols
                    .local_rvas
                    .object(object_index, object, &prepared.placements[object_index])
                    .unwrap_or(Locals::NONE),
                placements,
                comdats: &prepared.comdats[object_index],
                ..symbols.name_context(prepared, imports)
            };
            let live = |&section: &usize| {
                !placements[section].dropped() && !placements[section].folded && !object.is_kept_dwarf(section)
            };
            (0..placements.len())
                .filter(live)
                .flat_map(|section| object.relocs(section))
                .filter_map(|reloc| Some((reloc, object.symbols.get(reloc.symbol.index())?)))
                .filter(|(reloc, symbol)| {
                    symbol.section_number == 0
                        && !(mingw
                            && (bald_pe_resolve_target::absent_symbol(object, symbol, placements)
                                || bald_pe_resolve_target::dropped_by_partial_link(symbol)))
                        && resolve_target(object, symbol, reloc.symbol, &context, DiscardedLocal::Winner).is_err()
                })
                .map(|(_, symbol)| object.symbol_name(&symbol))
                .filter(|name| !cleared.contains(name))
                .collect()
        })
        .collect();
    let mut seen = KeyedSet::default();
    let missing: Vec<_> = (found.into_iter().enumerate())
        .flat_map(|(object, names)| names.into_iter().map(move |name| (name, object)))
        .filter(|&(name, _)| seen.insert(name))
        .collect();
    if missing.is_empty() { failed } else { failure(par, objects, prepared, missing, true, error_limit) }
}

/// The error for undefined names, each with an object that names it.
#[cold]
fn failure<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    prepared: &Prepared<'a>,
    mut missing: Vec<(&'a [u8], usize)>,
    gnu: bool,
    error_limit: (usize, bool),
) -> anyhow::Error {
    // One past the limit, so that `failure` still says there are more.
    if error_limit.0 != 0 {
        missing.truncate(error_limit.0.saturating_add(1));
    }
    let uses = uses(par, objects, prepared, &missing, gnu);
    bald_pe_locations::failure(messages(objects, prepared, &missing, &uses), error_limit)
}

/// Where each undefined name is used.
#[cold]
fn uses<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    prepared: &Prepared<'a>,
    missing: &[(&'a [u8], usize)],
    gnu: bool,
) -> Vec<References> {
    let wanted: KeyedMap<&[u8], usize> = missing.iter().enumerate().map(|(at, &(name, _))| (name, at)).collect();
    let found: Vec<FxHashMap<usize, References>> = par
        .iter(objects)
        .enumerate()
        .map(|(object_index, object)| {
            let named: FxHashMap<usize, usize> = (object.symbols.iter().enumerate())
                .filter(|(_, symbol)| symbol.section_number == 0)
                .filter_map(|(index, symbol)| Some((index, *wanted.get(object.symbol_name(&symbol))?)))
                .collect();
            let mut references: FxHashMap<usize, References> = FxHashMap::default();
            if named.is_empty() {
                return references;
            }
            for (section, placement) in prepared.placements[object_index].iter().enumerate() {
                // GNU ld says nothing of what it collected.
                if placement.dropped() && (gnu || !placement.collected())
                    || object.section_name_at(section).starts_with(b".debug")
                {
                    continue;
                }
                for reloc in object.relocs(section) {
                    if let Some(&at) = named.get(&reloc.symbol.index()) {
                        let site = Site { section, offset: reloc.virtual_address };
                        references.entry(at).or_default().push(object_index, site);
                    }
                }
            }
            references
        })
        .collect();
    let mut references: Vec<References> = missing.iter().map(|_| References::default()).collect();
    for object in found {
        for (at, uses) in object {
            references[at].append(uses);
        }
    }
    references
}

/// What to say about each undefined name, given its uses.
#[cold]
fn messages<'a>(
    objects: &'a [CoffObject<'a>],
    prepared: &Prepared<'a>,
    missing: &[(&'a [u8], usize)],
    uses: &[References],
) -> Vec<String> {
    let spelling = prepared.spelling;
    let locations = Locations::new(objects, spelling);
    (missing.iter().zip(uses))
        .map(|(&(name, object), references)| {
            let uses = locations.referenced_by(references, &objects[object].name);
            bald_pe_names::undefined_symbol(name, &uses, spelling)
        })
        .collect()
}

/// Each unresolved target with the first object referencing it, in input
/// order, from the live sections and/or the collected COMDATs.
fn unresolved<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    prepared: &Prepared<'a>,
    symbols: &Symbols<'a>,
    (imports, library_imports): (&ImportAddresses, &[ShortImport]),
    (live, collected, mingw): (bool, bool, bool),
) -> Vec<(&'a [u8], usize)> {
    let mut seen = KeyedSet::default();
    let mut missing = Vec::new();
    // A collected COMDAT's import references selected no import entry, but
    // resolve as the live ones would: through every import an import library
    // offers (at an address of no consequence, as the section is dropped).
    let collected_imports = bald_par::Once::new();
    let collected_imports = || {
        collected_imports.get_or_init(|| {
            let mut slots = imports.slots.clone();
            let mut thunks = imports.thunks.clone();
            for import in library_imports {
                slots.entry(import.name.clone()).or_insert(0);
                if import.import_type == IMPORT_TYPE_CODE {
                    thunks.entry(import.name.clone()).or_insert(0);
                }
                // And an ARM64EC image's import's other names.
                for name in prepared
                    .arm64ec
                    .then(|| bald_pe_arm64ec_imports::defined_names(&import.name, import.import_type))
                    .into_iter()
                    .flatten()
                {
                    thunks.entry(name.into()).or_insert(0);
                }
            }
            ImportAddresses {
                idata_rva: imports.idata_rva,
                slots,
                thunks,
                x64_slots: imports.x64_slots.clone(),
                chunks: Vec::new(),
            }
        })
    };
    let table = symbols.definitions.name_table();
    let gone = |object_index: usize, symbol: &bald_coff_types::Symbol| {
        symbol.section_number > 0
            && (prepared.placements[object_index].get(symbol.section_number as usize - 1))
                .is_some_and(|placement| placement.collected())
    };
    let gone_symbols = |object_index: usize, object: &'a CoffObject<'a>| {
        let any = collected && prepared.placements[object_index].any_collected();
        let external = prepared.externals.objects[object_index].collected.iter().map(|&(symbol, _)| symbol);
        // A weak external stands for its static default, whose own name says
        // nothing.
        let weaks = object.symbol_index().weaks.iter().copied().filter(move |&index| {
            object
                .weak_fallback_index(SymbolId::from_u32(index))
                .and_then(|default| object.symbols.get(default.index()))
                .is_some_and(|default| default.storage_class == IMAGE_SYM_CLASS_STATIC && gone(object_index, &default))
        });
        any.then(|| external.chain(weaks).map(|symbol| symbol as usize)).into_iter().flatten()
    };
    let collected_names =
        if collected { NameSet::of_symbols(par, objects, table, gone_symbols) } else { NameSet::default() };
    // Every scanned relocation's target is resolved: in parallel per object,
    // keeping the first-seen order.
    let failed: Vec<Vec<&[u8]>> = par
        .iter(objects)
        .enumerate()
        .map(|(object_index, object)| {
            let mut failed = Vec::new();
            let ids = table.and_then(|table| object.name_ids(table.table()));
            // Collected sections matter only to lld-link's report.
            let placements = &prepared.placements[object_index];
            let every = if collected && placements.any_collected() { placements } else { Placements::NONE };
            let kept = placements.kept().filter(|_| every.is_empty());
            let context = |imports| RelocTargetContext {
                objects,
                local_rvas: symbols.local_rvas.object(object_index, object, placements).unwrap_or(Locals::NONE),
                placements,
                comdats: &prepared.comdats[object_index],
                ..symbols.name_context(prepared, imports)
            };
            let known = |symbol: usize| {
                collected_names
                    .contains_at(ids.map(|ids| ids[symbol]), || object.symbol_name(&object.symbols.at(symbol)))
            };
            // Most objects' symbols all resolve: each is looked at once then,
            // not every relocation.
            let index = object.symbol_index();
            if let Some(referred) = prepared.externals.referred.as_ref()
                && !mingw
                && (every.is_empty() || !index.common && !index.undefined_locals)
            {
                let resolves =
                    |symbol: usize, context: &RelocTargetContext<'_, '_>| self::resolves(object, symbol, context);
                // Found among the definitions, without its name.
                let defined = |symbol: usize| {
                    let id = ids.map(|ids| ids[symbol]).filter(|&id| id != u32::MAX);
                    id.is_some_and(|id| symbols.definitions.get_at(Some(id as usize), || b"").is_some())
                };
                let named = || {
                    let context = context(imports);
                    if index.undefined_locals || referred.is_loose(object_index) {
                        return referred.symbols(object_index).all(|symbol| resolves(symbol, &context));
                    }
                    // Its local symbols have addresses, and so has an
                    // external of a section it keeps. Another that the
                    // definitions list resolves there.
                    let resolves = |external: &External| {
                        let symbol = external.index as usize;
                        let section = external.section();
                        section.is_some_and(|section| placements.get(section).is_some_and(|place| !place.dropped()))
                            || section.is_none_or(|section| !object.is_droppable_section(section)) && defined(symbol)
                            || resolves(symbol, &context)
                    };
                    let weaks = index.weaks.iter().map(|&symbol| symbol as usize);
                    (index.externals.iter().filter(|external| referred.has(object_index, external.index as usize)))
                        .all(resolves)
                        && weaks
                            .filter(|&symbol| referred.has(object_index, symbol))
                            .all(|symbol| self::resolves(object, symbol, &context))
                };
                // Collected sections matter for what no object defines.
                let gone = || {
                    let context = context(collected_imports());
                    let undefined = index.undefined.iter().chain(&index.weaks).map(|&symbol| symbol as usize);
                    let mut undefined =
                        undefined.filter(|&symbol| !defined(symbol) && object.symbols.at(symbol).section_number == 0);
                    undefined.all(|symbol| known(symbol) || resolves(symbol, &context))
                };
                if (!live || named()) && (every.is_empty() || gone()) {
                    return failed;
                }
            }
            for (section, placement) in every.iter().enumerate().chain(kept) {
                let scanned =
                    if placement.dropped() { collected && placement.collected() } else { live && !placement.folded };
                if !scanned {
                    continue;
                }
                let imports = if placement.dropped() { collected_imports() } else { imports };
                let context = context(imports);
                for reloc in object.relocs(section) {
                    let Some(symbol) = object.symbols.get(reloc.symbol.index()) else {
                        continue;
                    };
                    if mingw
                        && bald_pe_resolve_target::absent_symbol(object, &symbol, &prepared.placements[object_index])
                    {
                        continue;
                    }
                    // A collected COMDAT's own definitions have no address.
                    if placement.collected() && (symbol.section_number != 0 || known(reloc.symbol.index())) {
                        continue;
                    }
                    if resolve_target(object, &symbol, reloc.symbol, &context, DiscardedLocal::Winner).is_err() {
                        let name = object.symbol_name(&symbol);
                        if placement.dropped() && reaches_collected(name, prepared, &collected_names) {
                            continue;
                        }
                        failed.push(name);
                    }
                }
            }
            failed
        })
        .collect();
    for (object_index, names) in failed.into_iter().enumerate() {
        for name in names {
            if seen.insert(name) {
                missing.push((name, object_index));
            }
        }
    }
    // lld-link reports every undefined symbol its symbol table holds, as it
    // resolves symbols before it reads a relocation: one only a dropped
    // section (debug data, IMAGE_SCN_LNK_REMOVE) or no section names too.
    if collected {
        let library = collected_imports();
        let context = symbols.name_context(prepared, library);
        // Those that nothing defines, in input order.
        let externals = &prepared.externals;
        let undefined: Vec<Option<(&[u8], usize)>> = (par.iter(&externals.undefined(par)))
            .map(|&(id, object_index, symbol)| {
                let object = &objects[object_index];
                let name = object.symbol_name(&object.symbols.at(symbol));
                let unresolved = symbols.definitions.get_at(externals.table_id(id), || name).is_none()
                    && !collected_names.contains(name)
                    && resolve_name(name, &context, || None).is_err()
                    && !reaches_collected(name, prepared, &collected_names);
                unresolved.then_some((name, object_index))
            })
            .collect();
        missing.extend(undefined.into_iter().flatten().filter(|&(name, _)| seen.insert(name)));
        if !prepared.symbols.blocked_anti_aliases.is_empty() {
            // The weak record itself is a reference in lld-link. A strong
            // definition still breaks the chain if /OPT:REF collected it.
            let mut blocked: KeyedSet<_> = (prepared.symbols.blocked_anti_aliases.iter())
                .filter_map(|&(name, target)| {
                    (!seen.contains(name)
                        && !collected_names.contains(target)
                        && !discarded_exit(prepared, name, target, &collected_names)
                        && !collected_names.contains(name)
                        && resolve_name(name, &context, || None).is_err())
                    .then_some(name)
                })
                .collect();
            for (object_index, object) in objects.iter().enumerate() {
                if blocked.is_empty() {
                    break;
                }
                for symbol in object.symbols.iter() {
                    if symbol.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL {
                        let name = object.symbol_name(&symbol);
                        if blocked.remove(name) {
                            missing.push((name, object_index));
                        }
                    }
                }
            }
        }
    }
    missing
}

// Early ARM64EC CRTs describe a call by two anti-dependencies:
// f -> #f -> #f$exit_thunk. Only the exit stub needs the guest
// address. If the stub was collected, its own reference must not
// keep f unresolved. A live relocation still has to resolve normally.
fn discarded_exit(prepared: &Prepared<'_>, name: &[u8], target: &[u8], collected: &NameSet<'_>) -> bool {
    prepared.arm64ec
        && target.strip_prefix(b"#") == Some(name)
        && prepared
            .symbols
            .alias_target(target)
            .is_some_and(|exit| exit.strip_suffix(b"$exit_thunk") == Some(target) && collected.contains(exit))
}

/// Whether `name`, which nothing live defines, still resolves in lld-link's
/// symbol table: to a collected COMDAT's definition directly, through a
/// weak external's default or `/ALTERNATENAME` chain, or as `__imp_X` with
/// X so defined (lld-link's local import). Checked only for a reference that
/// failed, so ordinary links never reach it.
fn reaches_collected(original: &[u8], prepared: &Prepared<'_>, collected_names: &NameSet<'_>) -> bool {
    let defined = |name: &[u8]| {
        collected_names.contains(name)
            || name.strip_prefix(b"__imp_").is_some_and(|base| collected_names.contains(base))
    };
    let mut name = original;
    for _ in 0..=prepared.symbols.alias_limit() {
        if defined(name) {
            return true;
        }
        // An anti-dependency chain stops at a target nothing live defines;
        // a collected COMDAT's definition of it still resolves it.
        if prepared.symbols.blocked_anti_aliases.iter().any(|&(from, target)| {
            from == name && (defined(target) || discarded_exit(prepared, from, target, collected_names))
        }) {
            return true;
        }
        match prepared.symbols.alias_target(name) {
            Some(next) => name = next,
            None => return false,
        }
    }
    false
}
fn resolves(object: &CoffObject<'_>, symbol: usize, context: &RelocTargetContext<'_, '_>) -> bool {
    let id = SymbolId::from_u32(symbol as u32);
    resolve_target(object, &object.symbols.at(symbol), id, context, DiscardedLocal::Winner).is_ok()
}
