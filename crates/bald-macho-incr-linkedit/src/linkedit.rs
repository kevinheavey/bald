use bald_binary_read::endian::{ByteOrder, Le};
use bald_macho_ids::{ObjectId, OutputSectionId};
use bald_macho_incr_image::image::OutputImage;
use bald_macho_incr_image::overlay::LinkeditOverlay;
use bald_macho_incr_place::place::Mini;
use bald_macho_incr_slots::{ImportSlots, NewSlots};
use bald_macho_incr_state::StateView;
use bald_macho_incr_symtab_stale::islands;
use bald_macho_incr_symtab_stale::table::{self, Part, Symbols, Wanted};
use bald_macho_types::{N_FUN, N_STAB, N_STSYM, N_TYPE, N_WEAK_DEF, N_WEAK_REF, Nlist64};
use bald_symbol_pattern::bytes::BytePattern;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::borrow::Cow;
use std::fs::File;

const N_SO: u8 = 0x64;
const N_OSO: u8 = 0x66;
const N_SECT: u8 = 0xe;
const N_GSYM: u8 = 0x20;
const INDIRECT_FLAGS: u32 = 0xC000_0000;

/// The new fixups: a chained-fixups blob, the classic rebase and bind
/// streams, or none for a static executable, whose pointers hold targets.
pub enum Dyld {
    Chained(Vec<u8>),
    Classic { rebase: Vec<u8>, bind: Vec<u8>, weak_bind: Vec<u8> },
    Static,
}

/// The link's symbol-table options, as the full link applied them.
#[derive(Clone, Copy)]
pub struct SymbolOptions<'a> {
    /// See `bald_macho_core::OutputKind::header_symbol`.
    pub header_symbol: &'static [u8],
    pub discard_locals: bool,
    pub debug_map: bool,
    pub oso_prefix: Option<&'a str>,
    pub exported: Option<&'a [BytePattern]>,
    pub unexported: Option<&'a [BytePattern]>,
    /// `-alias` pairs, (real name, alias).
    pub aliases: &'a [(String, String)],
}

/// Where the rebuilt link-edit data ends, 16-aligned: the signature
/// goes there.
pub struct Tail {
    pub code_limit: u64,
    /// How much of the string table now holds names.
    pub strings_used: u64,
}

/// What a debug map spells an object as: `N_OSO` by its absolute path.
/// One resolver serves a link: it reads the current directory once, where
/// one per name read it for each renamed object (two per codegen unit of a
/// dev build, which rustc renames every session).
fn resolved(resolver: &mut bald_macho_debug::OsoPathResolver, name: &str, prefix: Option<&str>) -> Vec<u8> {
    let mut name =
        resolver.resolve(name).unwrap_or_else(|_| bald_input_file_name::restore(name.as_bytes()).into_owned());
    bald_macho_debug::strip_oso_prefix(&mut name, prefix);
    name
}

#[expect(clippy::too_many_arguments)]
pub fn rebuild(
    par: &bald_par::Par,
    file: &File,
    image: &OutputImage,
    overlay: &mut LinkeditOverlay<'_, '_>,
    mini: &Mini,
    state: &StateView<'_>,
    renamed: &[(String, String)],
    dyld: &Dyld,
    options: SymbolOptions<'_>,
    slots: &[NewSlots],
    new_exports: Option<&[u8]>,
    strengths: &FxHashMap<String, bool>,
    weak_def_imports: &FxHashSet<Vec<u8>>,
    providers: &FxHashMap<String, i64>,
    uses: &FxHashMap<usize, (i64, i64)>,
    released: &FxHashSet<String>,
) -> Result<Tail, String> {
    let base = image.base();
    let symtab = image.symtab;
    let string_end = u64::from(symtab.stroff) + u64::from(symtab.strsize);
    let old_ranges = &mini.old_ranges;
    let changed_set: FxHashSet<usize> = mini.old.recorded().chain(&mini.removed).copied().collect();
    let changed = |object: usize| changed_set.contains(&object);
    let freed = bald_macho_incr_symtab_stale::Freed::new(par, old_ranges, state, &changed)?;

    let mapped = overlay.map();
    let map = mapped.as_deref().map(|map| &map[..]);
    let (symoff, symbols_len) = (symtab.symoff as usize, symtab.nsyms as usize * 16);
    let read;
    let raw = match map.and_then(|map| map.get(symoff..symoff.checked_add(symbols_len)?)) {
        Some(raw) => raw,
        None => {
            read = OutputImage::read_at(file, u64::from(symtab.symoff), symbols_len)
                .ok_or("the symbol table cannot be read")?;
            &read
        }
    };
    let symbols = Symbols::new(raw);
    // The old string table as the image has it, before the patch writes:
    // what a name is read from without a read of the file for each.
    let old_strings;
    let mapped_strings =
        map.zip(usize::try_from(string_end).ok()).and_then(|(map, end)| map.get(symtab.stroff as usize..end));
    let old_table = match mapped_strings {
        Some(strings) => strings,
        None => {
            old_strings = OutputImage::read_at(file, u64::from(symtab.stroff), symtab.strsize as usize)
                .ok_or("the string table cannot be read")?;
            &old_strings
        }
    };
    let used = match u32::try_from(state.strings_used) {
        Ok(used) if used != 0 && used <= symtab.strsize => used,
        _ => {
            let last = symbols.iter().map(|symbol| symbol.n_strx).max().unwrap_or(0);
            let name = table::string(old_table, last).ok_or("the string table cannot be read")?;
            (last + name.len() as u32 + 1).min(symtab.strsize)
        }
    };
    let dysymtab = image.dysymtab;
    // A static image has no LC_DYSYMTAB, but its table has the same parts:
    // locals and stabs, then external definitions, then undefined names.
    let (nlocal, ndef) = if dysymtab.command != 0 {
        (dysymtab.nlocal as usize, dysymtab.ndef as usize)
    } else {
        let nlocal = symbols.iter().position(|symbol| symbol.n_type & 0xe1 == 1).unwrap_or(symbols.len());
        (nlocal, symbols.iter().skip(nlocal).take_while(|symbol| symbol.n_type & 0xe != 0).count())
    };
    if nlocal.checked_add(ndef).is_none_or(|end| end > symbols.len()) {
        return Err("the symbol table's parts exceed it".into());
    }
    // A name as the patch leaves it: the old table's, unless a rename below
    // wrote over it. `written` holds the ends of what one did, by its start.
    let mut written: std::collections::BTreeMap<u32, u32> = std::collections::BTreeMap::new();
    let string = |overlay: &mut LinkeditOverlay<'_, '_>, written: &std::collections::BTreeMap<u32, u32>, strx: u32| {
        let name = table::string(old_table, strx)?;
        let end = strx + name.len() as u32;
        if (written.range(..=end).next_back()).is_none_or(|(_, &written)| written < strx) {
            return Some(Cow::Borrowed(name));
        }
        overlay.read(u64::from(symtab.stroff) + u64::from(strx), name.len()).map(Cow::Owned)
    };

    let mut resolver = bald_macho_debug::OsoPathResolver::default();
    let dropped: FxHashSet<Vec<u8>> = (mini.old.recorded().chain(&mini.removed))
        .filter(|&&index| index < state.object_count())
        .map(|&index| resolved(&mut resolver, state.object_name(index), options.oso_prefix))
        .collect();
    let paths: FxHashMap<Vec<u8>, Vec<u8>> = (renamed.iter())
        .map(|(old, new)| {
            (resolved(&mut resolver, old, options.oso_prefix), resolved(&mut resolver, new, options.oso_prefix))
        })
        .collect();
    let raw_names: FxHashMap<Vec<u8>, Vec<u8>> = renamed
        .iter()
        .map(|(old, new)| {
            (
                bald_input_file_name::restore(old.as_bytes()).into_owned(),
                bald_input_file_name::restore(new.as_bytes()).into_owned(),
            )
        })
        .collect();
    // Each debug-map group's object path, read up front and in parallel:
    // there is one per object, and each is a separate read of the file.
    let oso = symbols.matching(par, 1.min(nlocal)..nlocal, |index, symbol| {
        symbol.n_type == N_OSO && symbols.at(index - 1).n_type == N_SO
    });
    let oso_paths: FxHashMap<usize, Vec<u8>> = (par.iter(&oso))
        .map(|&index| {
            let path = table::string(old_table, symbols.at(index).n_strx).ok_or("a debug-map path cannot be read")?;
            Ok((index, path.to_vec()))
        })
        .collect::<Result<_, String>>()?;
    let changed_names = bald_macho_incr_symtab_stale::ChangedNames::new(state, &changed_set, options.aliases);
    let stale = |symbol: &Nlist64, name: Option<&[u8]>| {
        freed.stale(symbol, &changed_names, || name.ok_or_else(|| "a name cannot be read".into()))
    };
    // Only these can be stale: the rest are kept without a look at each.
    let absolute = Wanted::new(changed_names.absolute.iter().copied());
    let named = |strx: u32| absolute.find(old_table, strx).is_some();
    let named: Option<&(dyn Fn(u32) -> bool + Sync)> =
        if changed_names.absolute.is_empty() { None } else { Some(&named) };
    let doubtful = |within: std::ops::Range<usize>| symbols.doubtful(par, within, freed.ranges(), named);
    let mut offsets: FxHashMap<Cow<'_, [u8]>, u32> = FxHashMap::default();
    let mut locals = Part::default();
    let mut dropping = false;
    // Where the changed objects' entries were (see `SymbolHole`).
    let (mut maps_hole, mut locals_hole) = (SymbolHole::default(), SymbolHole::default());
    // The common N_GSYMs of the changed objects' groups, by group path.
    let (mut owned_commons, mut group) = (Vec::new(), &[][..]);
    let mut old_groups: FxHashSet<&[u8]> = FxHashSet::default();
    let mut visits = doubtful(0..nlocal).into_iter();
    let mut from = islands::keep(
        symbols,
        nlocal,
        &mut locals,
        &changed_names.absolute,
        |strx| table::string(old_table, strx).map(Cow::Borrowed),
        |name, strx| {
            offsets.entry(name).or_insert(strx);
        },
    )?;
    while from < nlocal {
        // A dropped group goes entry by entry.
        let index = if dropping { from } else { visits.find(|&at| at >= from).unwrap_or(nlocal) };
        locals.keep(from..index);
        if index == nlocal {
            break;
        }
        from = index + 1;
        let symbol = symbols.at(index);
        if symbol.n_type == N_SO && symbol.n_strx == 0 {
            // A group's closing N_SO, whose name is empty.
            if std::mem::take(&mut dropping) {
                maps_hole.note(locals.len());
            } else {
                locals.keep(index..index + 1);
            }
            continue;
        }
        if symbol.n_type == N_SO
            && let Some(path) = oso_paths.get(&(index + 1))
        {
            dropping = dropped.contains(path);
            group = path;
            if dropping {
                old_groups.insert(path);
            }
            // An unchanged object that was renamed keeps its group, which
            // now names it so: its N_OSO by path, and an N_SO naming the
            // object itself when its DWARF names no source.
            if !dropping && let Some(new) = rename_path(path, &paths) {
                let next = symbols.at(index + 1);
                write_string(overlay, u64::from(symtab.stroff) + u64::from(next.n_strx), &new)?;
                written.insert(next.n_strx, next.n_strx + new.len() as u32);
                let name = string(overlay, &written, symbol.n_strx).ok_or("a debug-map name cannot be read")?;
                if let Some(new) = rename_path(&name, &raw_names) {
                    write_string(overlay, u64::from(symtab.stroff) + u64::from(symbol.n_strx), &new)?;
                    written.insert(symbol.n_strx, symbol.n_strx + new.len() as u32);
                }
            }
        }
        let name = string(overlay, &written, symbol.n_strx);
        if !dropping && !(symbol.n_type & N_STAB == 0 && stale(&symbol, name.as_deref())?) {
            locals.keep(index..index + 1);
        } else {
            if dropping { &mut maps_hole } else { &mut locals_hole }.note(locals.len());
            if dropping && symbol.n_type == N_GSYM && symbol.n_sect != 0 {
                let name = name.clone().ok_or("a debug-map name cannot be read")?.into_owned();
                owned_commons.push(bald_macho_incr_symtab_stale::OwnedCommon { path: group.to_vec(), name });
            }
            offsets.entry(name.ok_or("a name cannot be read")?).or_insert(symbol.n_strx);
        }
    }
    // An object `-r` wrote brings the groups of the objects it holds, which
    // its own path does not name: kept, they would stand beside its new ones
    // and dsymutil would read the stale ones.
    if !oso_paths.is_empty() && dropped.iter().any(|path| !old_groups.contains(&path[..])) {
        let (defines, ranges) = (Wanted::new(changed_names.defined.iter().copied()), freed.ranges());
        let forwarded = symbols.matching(par, 0..nlocal, |_, symbol| match symbol.n_type {
            N_GSYM if symbol.n_sect == 0 => defines.find(old_table, symbol.n_strx).is_some(),
            N_FUN | N_GSYM | N_STSYM => symbol.n_sect != 0 && ranges.contains(symbol.n_value),
            _ => false,
        });
        if mini.objects.iter().any(|object| object.symbols.iter().any(Nlist64::is_stab))
            || forwarded.into_iter().any(|index| locals.position(index).is_some())
        {
            return Err("a changed object forwarded the debug maps of others".into());
        }
    }
    let mut defined = Part::default();
    let mut defined_hole = SymbolHole::default();
    let mut from = nlocal;
    for index in doubtful(nlocal..nlocal + ndef) {
        let symbol = symbols.at(index);
        let name = string(overlay, &written, symbol.n_strx);
        if stale(&symbol, name.as_deref())? {
            defined.keep(from..index);
            from = index + 1;
            defined_hole.note(defined.len());
            offsets.entry(name.ok_or("a name cannot be read")?).or_insert(symbol.n_strx);
        }
    }
    defined.keep(from..nlocal + ndef);
    let mut undefined: Vec<Nlist64> = symbols.iter().skip(nlocal + ndef).collect();
    let kept = bald_macho_incr_import_release::keep(&mut undefined, released, |s| table::string(old_table, s.n_strx))?;

    // The changed objects' entries, as the full link writes them, with their names added to the string table.
    let sec_order: Vec<OutputSectionId> = (image.sections.iter())
        .filter_map(|section| {
            (mini.out_secs.iter())
                .position(|out| out.segname == section.segname && out.sectname == section.sectname)
                .or_else(|| {
                    (0..state.section_count()).find(|&index| {
                        let old = state.section(index);
                        old.segname == section.segname && old.sectname == section.sectname
                    })
                })
                .map(OutputSectionId::from_usize_unchecked)
        })
        .collect();
    // The changed objects' tentative definitions keep their debug-map entries.
    let commons = if options.debug_map {
        // The old groups go by the names the objects had: a build may give
        // an edited object a new one.
        let paths: Vec<Vec<u8>> = (mini.objects.iter().enumerate())
            .map(|(index, object)| {
                let had = mini.old.recorded_owner(index).map(|old| state.object_name(old));
                resolved(&mut resolver, had.unwrap_or(&object.name), options.oso_prefix)
            })
            .collect();
        let names = (&mini.names, &mini.object_names);
        bald_macho_incr_symtab_stale::changed_commons(
            &mini.objects,
            names,
            &mini.globals,
            (&owned_commons, &old_groups),
            &paths,
            image,
        )?
    } else {
        Vec::new()
    };
    let input = bald_macho_write_inputs::SymtabInputs {
        folded: None,
        out_secs: &mini.out_secs,
        sec_order: &sec_order,
        placements: &mini.placements,
        objects: &mini.objects,
        names: &mini.names,
        object_names: &mini.object_names,
        common_syms: &commons,
        import_syms: &[],
        import_ordinal: &mini.import_ordinal,
        weak_imports: &mini.weak_imports,
        weak_def_imports: &FxHashSet::default(),
        objc_stubs: &FxHashMap::default(),
        globals: &mini.globals,
        hidden_weak: &mini.hidden_weak,
        header_symbol: options.header_symbol,
        base,
        discard_locals: options.discard_locals,
        debug_map: options.debug_map,
        ast_paths: &[],
        exported: options.exported,
        unexported: options.unexported,
        aliases: options.aliases,
        oso_prefix: options.oso_prefix,
        local_symbols: None,
    };
    // Reuse discarded symbols' names: appending them again shifts every
    // signature hash, turning a sparse patch into a complete signature write.
    let mut appended: Vec<u8> = Vec::new();
    let mut intern = |name: Vec<u8>| -> u32 {
        if name.is_empty() {
            return 0;
        }
        *offsets.entry(Cow::Owned(name)).or_insert_with_key(|name| {
            let offset = used + appended.len() as u32;
            appended.extend_from_slice(name);
            appended.push(0);
            offset
        })
    };
    let (mut new_maps, mut new_locals, mut new_defined) = (Vec::new(), Vec::new(), Vec::new());
    let mut body_locals = Vec::new();
    // An alias of a changed object's name is defined where that name is.
    let mut alias_targets: FxHashMap<Vec<u8>, Nlist64> = FxHashMap::default();
    let built: Vec<bald_macho_write::ObjectSymbols> = par
        .into_iter(0..mini.objects.len())
        .map(|object| bald_macho_write::object_symbols(&input, ObjectId::from_usize_unchecked(object)))
        .collect::<Result<_, _>>()
        .map_err(|error| error.to_string())?;
    let public = bald_macho_incr_refs::public_entries(
        &mini.names,
        mini.thunks.iter().map(|thunk| (thunk.name, thunk.at)),
        options.aliases,
    );
    let retarget = |name: &[u8], symbol: &mut Nlist64| {
        if let Some(&at) = public.get(name) {
            symbol.n_value = at;
            if let Some(section) = islands::section_at(image, at) {
                symbol.n_sect = section;
            }
        }
    };
    for built in built {
        alias_targets.extend(built.alias_targets.into_iter().map(|(name, mut symbol)| {
            retarget(&name, &mut symbol);
            (name, symbol)
        }));
        for (target, entries) in
            [(&mut new_maps, built.debug_map), (&mut new_locals, built.locals), (&mut new_defined, built.defined)]
        {
            for (name, mut symbol) in entries {
                let body = symbol;
                if symbol.n_type & bald_macho_types::N_TYPE == bald_macho_types::N_SECT {
                    retarget(&name, &mut symbol);
                }
                symbol.n_strx = intern(name);
                // A body moved behind a thunk keeps a local of its name, as a
                // fresh link names its code; exports and pointers use the thunk.
                if body.n_value != symbol.n_value && body.n_type & N_STAB == 0 && !options.discard_locals {
                    let n_desc = body.n_desc & !(N_WEAK_DEF | N_WEAK_REF);
                    body_locals.push(Nlist64 { n_strx: symbol.n_strx, n_type: N_SECT, n_desc, ..body });
                }
                target.push(symbol);
            }
        }
    }
    new_locals.append(&mut body_locals);
    let mut selectors = slots.iter().filter_map(NewSlots::objc);
    if let Some(first) = selectors.next() {
        // Incremental selector stubs all allocate from __TEXT,__text reserve.
        let number = islands::section_at(image, first.stub).ok_or("new Objective-C stub has no section")?;
        for added in std::iter::once(first).chain(selectors) {
            new_locals.push(Nlist64 {
                n_strx: intern(added.name.clone()),
                n_type: N_SECT,
                n_sect: number,
                n_desc: 0,
                n_value: added.stub,
            });
        }
    }
    let exported_index = options.exported.map(bald_symbol_pattern::bytes::PatternSet::new);
    let unexported_index = options.unexported.map(bald_symbol_pattern::bytes::PatternSet::new);
    for (name, mut symbol) in bald_macho_aliases::collect(
        options.aliases,
        |name| alias_targets.get(name).copied(),
        |name| {
            exported_index.as_ref().is_none_or(|p| p.matches(name))
                && !unexported_index.as_ref().is_some_and(|p| p.matches(name))
        },
        options.discard_locals,
    ) {
        symbol.n_strx = intern(name.to_vec());
        if symbol.n_type & bald_macho_types::N_EXT == 0 {
            new_locals.push(symbol);
        } else {
            new_defined.push(symbol);
        }
    }
    let mut undefined_index: FxHashMap<Vec<u8>, u32> = FxHashMap::default();
    // Imports the changed objects use that may have no symbol: new ones,
    // bound only from data, and ones no object used before.
    let unnamed: Vec<(Vec<u8>, i64, bool)> = (mini.imports.names.iter())
        .filter_map(|&name| {
            if mini.imports.objc_stub.contains_key(&name) {
                return None;
            }
            let bytes = mini.names.get(name);
            let text = std::str::from_utf8(bytes).ok()?;
            let known = state.import_index(text).is_some_and(|index| state.import_users(index) != 0);
            let ordinal = mini.import_ordinal.get(&name)?.raw();
            (!known).then(|| (bytes.to_vec(), ordinal, mini.weak_imports.contains(&name)))
        })
        .collect();
    if !unnamed.is_empty() || !strengths.is_empty() || slots.iter().any(|slot| slot.import().is_some()) {
        for (index, symbol) in undefined.iter_mut().enumerate() {
            let name = string(overlay, &written, symbol.n_strx).ok_or("an import's name cannot be read")?.into_owned();
            if let Some(&weak) = std::str::from_utf8(&name).ok().and_then(|name| strengths.get(name)) {
                symbol.n_desc = (symbol.n_desc & !bald_macho_types::N_WEAK_REF)
                    | if weak { bald_macho_types::N_WEAK_REF } else { 0 };
            }
            undefined_index.insert(name, index as u32);
        }
    }
    // An import the image recorded may have no symbol yet, when nothing
    // live referred to it: it gets one as a new import does.
    let missing: Vec<&ImportSlots> =
        (slots.iter().filter_map(NewSlots::import)).filter(|slot| !undefined_index.contains_key(&slot.name)).collect();
    let missing: Vec<(Vec<u8>, i64, bool)> =
        (missing.into_iter()).map(|slot| (slot.name.clone(), slot.ordinal, slot.weak)).chain(unnamed).collect();
    for (name, ordinal, weak) in missing {
        if undefined_index.contains_key(&name) {
            continue;
        }
        // Weak lookup belongs to the chained fixup, not n_desc: the full
        // symbol table keeps the actual provider's ordinal, or flat lookup.
        let flat = u32::from_le_bytes(image.head[24..28].try_into().unwrap_or_default()) & 0x80 == 0;
        let ordinal = if ordinal == -3 && flat {
            i64::from(bald_macho_types::BIND_SPECIAL_DYLIB_FLAT_LOOKUP)
        } else if ordinal == -3 {
            let text = std::str::from_utf8(&name).map_err(|_| "a weak import's name is invalid")?;
            providers
                .get(text)
                .copied()
                .or_else(|| state.import(text).map(|import| import.ordinal()))
                .filter(|&provider| provider > 0)
                .ok_or("a weak import has no authenticated provider ordinal")?
        } else {
            ordinal
        };
        // As the full link writes it: a dylib's, -bundle_loader's
        // (EXECUTABLE_ORDINAL for BIND_SPECIAL_DYLIB_MAIN_EXECUTABLE), else flat lookup.
        let ordinal = match ordinal {
            1.. => u16::try_from(ordinal)
                .ok()
                .filter(|&ordinal| ordinal <= 0xff)
                .ok_or("a new import's dylib ordinal does not fit")?,
            -1 => 0xff,
            _ => 0xfe,
        };
        let weak_definition = weak_def_imports.contains(&name);
        undefined_index.insert(name.clone(), undefined.len() as u32);
        undefined.push(Nlist64 {
            n_strx: intern(name),
            n_type: bald_macho_types::N_EXT,
            n_sect: 0,
            n_desc: (ordinal << 8)
                | if weak { bald_macho_types::N_WEAK_REF } else { 0 }
                | if weak_definition { 0x80 } else { 0 },
            n_value: 0,
        });
    }
    // Only a program with a debug map is stepped through.
    let mapped = options.debug_map && !(oso_paths.is_empty() && new_maps.is_empty());
    let jumps = mini.thunks.iter().filter(|_| mapped).map(|thunk| (mini.names.get(thunk.name), thunk.at));
    let new_islands = islands::entries(jumps, image, &mut intern)?;
    // The later place first, so that the earlier one stays valid; at one
    // place the debug map goes first.
    let (maps_at, locals_at) = (maps_hole.place(&new_maps, locals.len()), locals_hole.place(&new_locals, locals.len()));
    if locals_at >= maps_at {
        locals.insert(locals_at, new_locals);
        locals.insert(maps_at, new_maps);
    } else {
        locals.insert(maps_at, new_maps);
        locals.insert(locals_at, new_locals);
    }
    locals.insert(0, new_islands);
    let defined_at = defined_hole.place(&new_defined, defined.len());
    defined.insert(defined_at, new_defined);
    let new_nlocal = locals.len() as u32;
    let new_ndef = defined.len() as u32;
    let old_functions = freed.ranges();
    let (table, function_starts) = par.join(
        |par| table::write(par, symbols, [&locals, &defined], &undefined),
        |_| function_starts(file, image, mini, old_functions),
    );
    let function_starts = function_starts?;
    // Flat weak bindings use ordinal -2, so their retained coalescing policy
    // comes from N_REF_TO_WEAK, not the chained weak-lookup ordinal -3.
    let retain_flat_weak = state.has_weak_dylib_exports
        && u32::from_le_bytes(image.head[24..28].try_into().unwrap_or_default()) & 0x10080 == 0x10000;
    // The first live flat weak import marks the header.
    let all = locals.iter(symbols).chain(defined.iter(symbols)).chain(undefined.iter().copied());
    for symbol in all.take(if retain_flat_weak { usize::MAX } else { 0 }) {
        if symbol.n_type & (N_TYPE | N_STAB) == 0 && symbol.n_desc & 0x80 != 0 && symbol.n_strx < used {
            let name = string(overlay, &written, symbol.n_strx).ok_or("a weak import's name cannot be read")?;
            let live = std::str::from_utf8(&name)
                .ok()
                .and_then(|name| state.import_index(name))
                .is_some_and(|index| i64::from(state.import_users(index)) + uses.get(&index).map_or(0, |d| d.0) > 0);
            if live {
                let flags = overlay.read(24, 4).ok_or("the Mach-O header cannot be read")?;
                let flags = u32::from_le_bytes(flags.try_into().unwrap()) | 0x10000;
                overlay.write(24, &flags.to_le_bytes()).ok_or("the weak-binding header cannot be updated")?;
                break;
            }
        }
    }
    // Only a flat image's header tells whether it has undefined symbols, as
    // `bald_macho_commands` writes it.
    if image.dysymtab.nundef == 0 && !undefined.is_empty() && !image.static_image {
        let flags = overlay.read(24, 4).ok_or("the Mach-O header cannot be read")?;
        let flags = u32::from_le_bytes(flags.try_into().unwrap());
        if flags & bald_macho_types::MH_TWOLEVEL == 0 {
            let flags = flags & !bald_macho_types::MH_NOUNDEFS;
            overlay.write(24, &flags.to_le_bytes()).ok_or("the header's flags cannot be updated")?;
        }
    }
    // The indirect table names undefined symbols by index, which moved.
    let old_undef = (nlocal + ndef) as u32;
    let new_undef = new_nlocal + new_ndef;
    let indirect =
        OutputImage::read_at(file, u64::from(dysymtab.indirect_offset), dysymtab.indirect_count as usize * 4)
            .ok_or("the indirect symbol table cannot be read")?;
    // Defined GOT entries move with their symbols too. Existing names retain
    // their string offsets, including names recycled for changed definitions.
    let renewed = std::cell::LazyCell::new(|| {
        defined.added().map(|(index, symbol)| (symbol.n_strx, index)).collect::<FxHashMap<_, _>>()
    });
    let mut indirect: Vec<u32> = (indirect.as_chunks::<4>().0.iter())
        .map(|bytes| {
            let entry = u32::from_le_bytes(*bytes);
            if entry & INDIRECT_FLAGS != 0 {
                Some(entry)
            } else if entry >= old_undef {
                bald_macho_incr_import_release::moved(&kept, entry.checked_sub(old_undef)?, new_undef)
            } else {
                let entry = entry as usize;
                let strx = (entry < symbols.len()).then(|| symbols.at(entry).n_strx)?;
                let index = defined.position(entry).or_else(|| renewed.get(&strx).copied())?;
                Some(new_nlocal + index as u32)
            }
        })
        .collect::<Option<_>>()
        .ok_or("an indirect symbol entry lost its definition")?;
    // The new stub and GOT entries name their imports.
    let table_of = |name: &str| image.sections.iter().find(|section| section.sectname == name);
    for slot in slots.iter().filter_map(NewSlots::import) {
        let symbol = undefined_index.get(&slot.name).ok_or("a new import's symbol is missing")? + new_undef;
        for (address, table, width) in [
            (
                match slot.kind {
                    bald_macho_incr_slots::Cell::Regular { stub } => stub,
                    bald_macho_incr_slots::Cell::Tlv => None,
                },
                "__stubs",
                image.head.arch().stub_size() as u64,
            ),
            (slot.got.new.then_some(slot.got.at), "__got", 8),
        ] {
            let (Some(address), Some(section)) = (address, table_of(table)) else {
                continue;
            };
            let entry = section.reserved1 as usize + ((address - section.addr) / width) as usize;
            *indirect.get_mut(entry).ok_or("a new entry lies past the indirect symbol table")? = symbol;
        }
    }
    // New GOT entries for this image's external definitions name them too,
    // as a full link's do; others stay INDIRECT_SYMBOL_LOCAL.
    let named: Vec<(&[u8], u64)> = (slots.iter())
        .filter_map(|slot| match slot {
            NewSlots::Local(local) => match &local.source {
                bald_macho_incr_slots::LocalSource::Name(name) if local.got.new => {
                    Some((name.as_slice(), local.got.at))
                }
                bald_macho_incr_slots::LocalSource::Name(_) | bald_macho_incr_slots::LocalSource::Symbol { .. } => None,
            },
            NewSlots::Import(_) | NewSlots::Objc { .. } => None,
        })
        .collect();
    if let (false, Some(section)) = (named.is_empty(), table_of("__got")) {
        let wanted: FxHashMap<&[u8], u64> = named.into_iter().collect();
        let external = |symbol: &Nlist64| symbol.n_type & bald_macho_types::N_EXT != 0;
        // Found in the old table at once, and named where they are now.
        let names = Wanted::new(wanted.keys().copied());
        let kept = symbols.matching(par, nlocal..nlocal + ndef, |_, symbol| {
            external(symbol) && names.find(old_table, symbol.n_strx).is_some()
        });
        let kept = (kept.into_iter())
            .filter_map(|old| Some((defined.position(old)?, table::string(old_table, symbols.at(old).n_strx)?)));
        let added = defined.added().filter(|(_, symbol)| external(symbol)).filter_map(|(index, symbol)| {
            // Names the changed objects brought are still in `appended`.
            let name = match symbol.n_strx.checked_sub(used) {
                Some(at) => table::string(&appended, at)?,
                None => table::string(old_table, symbol.n_strx)?,
            };
            Some((index, name))
        });
        for (index, name) in kept.chain(added) {
            if let Some(&address) = wanted.get(name) {
                let entry = section.reserved1 as usize + ((address - section.addr) / 8) as usize;
                *indirect.get_mut(entry).ok_or("a new entry lies past the indirect symbol table")? =
                    new_nlocal + index as u32;
            }
        }
    }
    let indirect: Vec<u8> = indirect.iter().flat_map(|entry| entry.to_le_bytes()).collect();
    // Keep untouched entries, then map changed inputs through their current
    // atom placements using exactly the full writer's translation.
    let dic_blob = linkedit_data(file, image.data_in_code);
    let old_offsets: Vec<(u64, u64)> =
        (old_ranges.iter()).map(|&(from, to)| (from.saturating_sub(base), to.saturating_sub(base))).collect();
    let old_offsets = bald_macho_incr_ranges::Ranges::new(&old_offsets);
    let mut data_in_code: Vec<u8> = (dic_blob.as_chunks::<8>().0.iter())
        .filter(|entry| {
            let offset = u64::from(u32::from_le_bytes(entry[..4].try_into().unwrap_or_default()));
            !old_offsets.contains(offset)
        })
        .flatten()
        .copied()
        .collect();
    let added = bald_macho_finish_emit::data_in_code(&mini.objects, &mini.placements, &mini.out_secs, base);
    // An image without the table (`-no_data_in_code_info`, static) has none.
    if !added.is_empty() && image.data_in_code.command != 0 {
        data_in_code.extend(added);
        data_in_code.as_chunks_mut::<8>().0.sort_unstable_by_key(|entry| {
            (
                Le::get_at::<u32>(entry, 0),
                Le::get_at::<u16>(entry, 4),
                u16::from_le_bytes(entry[6..].try_into().unwrap()),
            )
        });
    }
    // The export trie: the patch's new one, else the image's, read only to
    // move it.
    let (exports_old, exports_len_old) = export_trie(image);
    let exports_len = new_exports.map_or(exports_len_old, <[u8]>::len);

    let (rebase, bind, chained, weak_bind): (&[u8], &[u8], &[u8], &[u8]) = match dyld {
        Dyld::Chained(chained) => (&[], &[], chained, &[]),
        Dyld::Classic { rebase, bind, weak_bind } => (rebase, bind, &[], weak_bind),
        Dyld::Static => (&[], &[], &[], &[]),
    };

    // An unchanged trie is borrowed from the old image, to stay in place.
    let (map, read);
    let at = usize::try_from(exports_old).ok().and_then(|at| Some((at, at.checked_add(exports_len)?)));
    let exports = match new_exports {
        Some(trie) => trie,
        None => match (overlay.map(), at) {
            (Some(mapped), Some((at, end))) if end <= mapped.len() => {
                map = mapped;
                &map[at..end]
            }
            _ => {
                read = OutputImage::read_at(file, exports_old, exports_len).ok_or("the export trie cannot be read")?;
                &read
            }
        },
    };
    crate::rewrite::rebuild(
        par,
        image,
        overlay,
        &bald_macho_linkedit::LinkeditPayload {
            rebase,
            bind,
            weak_bind,
            chained,
            export: exports,
            function_starts: &function_starts,
            data_in_code: &data_in_code,
            symtab: &table,
            indirect: &indirect,
            strtab: &[],
        },
        (used as usize, &appended, new_exports.is_none()),
        [new_nlocal, new_ndef, undefined.len() as u32],
    )
}

fn linkedit_data(file: &File, data: bald_macho_incr_image::image::LinkeditData) -> Vec<u8> {
    OutputImage::read_at(file, u64::from(data.offset), data.size as usize).unwrap_or_default()
}

/// The function starts: the changed objects' `old` functions out, new ones in.
fn function_starts(
    file: &File,
    image: &OutputImage,
    mini: &Mini,
    old: &bald_macho_incr_ranges::Ranges,
) -> Result<Vec<u8>, String> {
    if image.function_starts.command == 0 {
        return Ok(Vec::new());
    }
    let base = image.base();
    let starts_blob = linkedit_data(file, image.function_starts);
    let mut starts = Vec::new();
    use bald_macho_dyld::FunctionStart;
    let (mut at, mut address) = (0, FunctionStart::default());
    let mut in_old = old.ascending();
    while at < starts_blob.len() {
        let delta = bald_binary_read::leb128::read_uleb128(&starts_blob, &mut at).map_err(|_| "bad function starts")?;
        if delta == 0 {
            break;
        }
        address = address.next(delta);
        if !in_old(base + address.offset()) {
            starts.push(address);
        }
    }
    for (object_index, object) in mini.objects.iter().enumerate() {
        for (symbol_index, symbol) in object.symbols.iter().enumerate() {
            if symbol.is_stab() || !symbol.is_defined_sect() || object.sym_name(symbol).starts_with(b"L") {
                continue;
            }
            let atom = object.sym_sect[symbol_index];
            let Some(placement) =
                mini.placements.get(bald_macho_ids::AtomId::new(ObjectId::from_usize_unchecked(object_index), atom))
            else {
                continue;
            };
            let section = &mini.out_secs[placement.out_sec.index()];
            let input = &object.sections[atom.index()];
            // An empty atom starts no function (see the full writer's twin).
            if section.flags & bald_macho_types::S_ATTR_PURE_INSTRUCTIONS == 0 || input.size == 0 {
                continue;
            }
            let offset = section.addr + placement.offset + (symbol.n_value - input.addr) - base;
            starts.push(FunctionStart::for_symbol(object.cputype, symbol, offset));
        }
    }
    Ok(bald_macho_dyld::encode_function_starts(starts))
}

/// Where a run of the changed objects' symbols was dropped from a part of
/// the table, by its place among the entries kept. Their replacements fill
/// it when they are as many and it was one run, so the entries after it
/// keep their places, and the pages they fill need neither new hashes nor
/// writes: placed at the end instead, they moved every entry after the
/// first change (311 of the 532 pages a ripgrep dev patch changed). Any
/// other edit appends them, where an object a patch moved before already
/// is.
#[derive(Default)]
enum SymbolHole {
    #[default]
    Empty,
    Run {
        at: usize,
        count: usize,
    },
    Scattered,
}

impl SymbolHole {
    fn note(&mut self, kept: usize) {
        match self {
            Self::Empty => *self = Self::Run { at: kept, count: 1 },
            Self::Run { at, count } if *at == kept => *count += 1,
            Self::Run { .. } | Self::Scattered => *self = Self::Scattered,
        }
    }
    fn place<T>(&self, new: &[T], len: usize) -> usize {
        match *self {
            Self::Run { at, count } if count == new.len() => at,
            Self::Empty | Self::Run { .. } | Self::Scattered => len,
        }
    }
}

/// The image's export trie: its file offset and size.
pub fn export_trie(image: &OutputImage) -> (u64, usize) {
    match image.dyld_info {
        Some(info) => (u64::from(info.export.0), info.export.1 as usize),
        None => (u64::from(image.exports.offset), image.exports.size as usize),
    }
}

/// `path` under a renamed object's new path: the whole name, or an archive's
/// path before its member.
fn rename_path(path: &[u8], renamed: &FxHashMap<Vec<u8>, Vec<u8>>) -> Option<Vec<u8>> {
    if let Some(new) = renamed.get(path) {
        return Some(new.clone());
    }
    let at = path.iter().position(|&b| b == b'(')?;
    let new = renamed.get(&path[..at])?;
    Some([new.as_slice(), &path[at..]].concat())
}

/// Rewrite a string of the old table in place, which must keep its length:
/// a debug-map rename that changes it is refused.
pub fn write_string<const LINKEDIT: bool>(
    overlay: &mut bald_macho_incr_image::overlay::Overlay<'_, '_, LINKEDIT>,
    at: u64,
    bytes: &[u8],
) -> Result<(), String> {
    let old = (overlay.read(at, bytes.len() + 1)).ok_or("a debug-map path cannot be read")?;
    if old.iter().position(|&byte| byte == 0) != Some(bytes.len()) {
        return Err("a rename changes a debug map path's length".into());
    }
    overlay.write(at, bytes).ok_or_else(|| "a debug-map path cannot be written".into())
}
