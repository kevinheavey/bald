pub mod provide;
pub mod search;
use bald_macho_core::DylibUse;
use bald_macho_dylib::MachoDylib;
use bald_macho_ids::DylibOrdinal;
use bald_macho_name_map::{NameMap, NameSet};
use bald_macho_names::{NameId, NameTable};
use rustc_hash::{FxHashMap, FxHashSet};

pub struct Plan {
    pub dylibs: Vec<MachoDylib>,
    pub uses: Vec<DylibUse>,
    pub previous: Vec<bald_macho_types::PreviousDylib>,
    pub import_ordinal: NameMap<DylibOrdinal>,
}

/// A `-bundle_loader` executable's exports bind to it, after any dylib's.
/// `dynamic_lookup` names (`-U`) nothing exports are left for dyld to find
/// by flat lookup, as `-undefined dynamic_lookup` leaves every name.
#[inline]
pub fn plan(
    dylibs: Vec<MachoDylib>,
    input_uses: &[DylibUse],
    loader_and_lookup: (&[Vec<u8>], &[Vec<u8>], &[String]),
    names: &mut NameTable,
) -> Plan {
    plan_with_previous(dylibs, input_uses, loader_and_lookup, names, (&[], &[]))
}

/// The caller has already interned every possible import apart
/// from the dispatcher of Objective-C selector stubs. No later
/// operation, including a patch, can ask about another export.
pub fn plan_referenced(
    dylibs: Vec<MachoDylib>,
    input_uses: &[DylibUse],
    names: &mut NameTable,
    search: &[usize],
) -> Plan {
    plan_imports(true, dylibs, input_uses, (&[], &[], &[]), names, (&[], search))
}

pub fn plan_with_previous(
    dylibs: Vec<MachoDylib>,
    input_uses: &[DylibUse],
    loader_and_lookup: (&[Vec<u8>], &[Vec<u8>], &[String]),
    names: &mut NameTable,
    previous_and_search: (&[bald_macho_types::PreviousDylib], &[usize]),
) -> Plan {
    plan_imports(false, dylibs, input_uses, loader_and_lookup, names, previous_and_search)
}

fn plan_imports(
    requested: bool,
    dylibs: Vec<MachoDylib>,
    input_uses: &[DylibUse],
    (loader_exports, loader_weak_exports, dynamic_lookup): (&[Vec<u8>], &[Vec<u8>], &[String]),
    names: &mut NameTable,
    // `search` has the libraries in the order in which names are searched in
    // them. If it is empty, that is the order of `dylibs`.
    (previous, search): (&[bald_macho_types::PreviousDylib], &[usize]),
) -> Plan {
    // Keep the synthetic file's identity until symbol ownership is proved;
    // a separate input may export the same name under the same install name.
    // Weak, place in the search, index: the lowest rank wins.
    type Rank = (bool, usize, usize);
    let mut winners: FxHashMap<&[u8], Option<Rank>> =
        previous.iter().flat_map(|edge| &edge.symbols).map(|symbol| (symbol.as_slice(), None)).collect();
    if !winners.is_empty() {
        // These names are in the file of the explicit input.
        let moved: FxHashMap<(usize, &[u8]), usize> = (previous.iter())
            .flat_map(|edge| edge.symbols.iter().map(|symbol| ((edge.provider, symbol.as_slice()), edge.parent)))
            .collect();
        for (index, library) in dylibs.iter().enumerate() {
            let weak: FxHashSet<_> = library.weak_exports.iter().map(Vec::as_slice).collect();
            for symbol in &library.exports {
                let symbol = symbol.as_slice();
                if let Some(winner) = winners.get_mut(symbol) {
                    let place = moved.get(&(index, symbol)).copied().unwrap_or(index);
                    let rank = (weak.contains(symbol), place, index);
                    if winner.is_none_or(|old| rank < old) {
                        *winner = Some(rank);
                    }
                }
            }
        }
    }
    let previous: Vec<_> = previous
        .iter()
        .map(|edge| {
            let mut edge = edge.clone();
            edge.symbols
                .retain(|symbol| winners[symbol.as_slice()].is_some_and(|(_, _, index)| index == edge.provider));
            edge
        })
        .collect();
    let Combined { mut dylibs, mut uses, canonical } =
        combine(dylibs, input_uses, !previous.is_empty() || !search.is_empty());

    let previous: Vec<_> = previous
        .into_iter()
        .map(|edge| bald_macho_types::PreviousDylib {
            provider: canonical.as_ref().map_or(edge.provider, |map| map[edge.provider]),
            parent: canonical.as_ref().map_or(edge.parent, |map| map[edge.parent]),
            symbols: edge.symbols,
        })
        .collect();
    let mut order: Vec<usize> = Vec::new();
    if let Some(canonical) = canonical {
        spread_weak(&mut uses, input_uses, &canonical);
        if !search.is_empty() {
            order = search::all(dylibs.len(), &canonical, search);
        }
    }

    let mut import_ordinal = NameMap::default();
    let exports: Vec<Vec<Vec<u8>>> = (dylibs.iter_mut())
        .map(|dylib| {
            // Inlined libraries moved to separate load commands leave this set too.
            if dylib.thread_local_exports.len() <= 8 {
                dylib.thread_local_exports.retain(|name| dylib.exports.contains(name));
            } else {
                let wanted: FxHashSet<&[u8]> = dylib.thread_local_exports.iter().map(Vec::as_slice).collect();
                let exported: FxHashSet<&[u8]> =
                    dylib.exports.iter().map(Vec::as_slice).filter(|name| wanted.contains(name)).collect();
                dylib.thread_local_exports.retain(|name| exported.contains(name.as_slice()));
            }
            dylib.thread_local_exports.sort_unstable();
            dylib.thread_local_exports.dedup();
            std::mem::take(&mut dylib.exports)
        })
        .collect();
    let weak_exports: Vec<FxHashSet<&[u8]>> =
        dylibs.iter().map(|dylib| dylib.weak_exports.iter().map(Vec::as_slice).collect()).collect();
    // A bit can admit an extra lookup, never rule out a matching name.
    let bit = |len: usize| 1u64.wrapping_shl(len as u32);
    let mask = if requested && names.len() <= 1024 {
        (0..names.len()).filter_map(|i| names.id_at(i)).fold(0, |mask, id| mask | bit(names.get(id).len()))
    } else {
        u64::MAX
    };
    let mut found = Found { import_ordinal: &mut import_ordinal, weak_choice: NameSet::default() };
    for place in 0..exports.len() {
        let library = order.get(place).copied().unwrap_or(place);
        // The file of this library has some names for others.
        let moved = previous.iter().filter(|edge| edge.parent == library);
        let moved = moved.map(|edge| (edge.provider, edge.symbols.as_slice()));
        for (index, exports) in std::iter::once((library, exports[library].as_slice())).chain(moved) {
            let weak = &weak_exports[index];
            for name in exports {
                let id = if requested && name != b"_objc_msgSend" {
                    if mask & bit(name.len()) == 0 {
                        continue;
                    }
                    let Some(id) = names.find(name) else { continue };
                    id
                } else {
                    names.intern_unchecked(name)
                };
                let is_weak = !weak.is_empty() && weak.contains(name.as_slice());
                provide::offer(&mut found, id, DylibOrdinal::from_load_command_index_unchecked(index), is_weak);
            }
        }
    }
    let loader = DylibOrdinal::from_raw(i64::from(bald_macho_types::BIND_SPECIAL_DYLIB_MAIN_EXECUTABLE));
    let loader_weak: FxHashSet<&[u8]> = loader_weak_exports.iter().map(Vec::as_slice).collect();
    for name in loader_exports {
        let id = names.intern_unchecked(name);
        provide::offer_loader(&mut found, id, loader, loader_weak.contains(name.as_slice()));
    }
    let flat = DylibOrdinal::from_raw(i64::from(bald_macho_types::BIND_SPECIAL_DYLIB_FLAT_LOOKUP));
    for name in dynamic_lookup {
        import_ordinal.entry(names.intern_unchecked(name.as_bytes())).or_insert(flat);
    }
    Plan { dylibs, uses, previous, import_ordinal }
}

/// The library of each name, and those names that it has weak.
struct Found<'a> {
    import_ordinal: &'a mut NameMap<DylibOrdinal>,
    weak_choice: NameSet,
}

impl provide::Providers<NameId, DylibOrdinal> for Found<'_> {
    #[inline]
    fn has(&mut self, name: NameId) -> bool {
        self.import_ordinal.contains_key(&name)
    }
    #[inline]
    fn set(&mut self, name: NameId, library: DylibOrdinal) {
        self.import_ordinal.insert(name, library);
    }
    #[inline]
    fn mark(&mut self, name: NameId) {
        self.weak_choice.insert(name);
    }
    fn is_marked(&self, name: NameId) -> bool {
        self.weak_choice.contains(&name)
    }
    #[inline]
    fn unmark(&mut self, name: NameId) -> bool {
        self.weak_choice.remove(&name)
    }
}

/// The libraries with one load command for each install name.
struct Combined {
    dylibs: Vec<MachoDylib>,
    uses: Vec<DylibUse>,
    /// The place in `dylibs` of each input. Only if somebody asks for it.
    canonical: Option<Vec<usize>>,
}

/// Distinct paths, or one path given twice, can name the same installed
/// library. As in ld64 and ld64.lld, an option on any occurrence
/// (`-weak_framework` beside `-framework`, `-needed-l`, `-reexport-l`,
/// `-upward-l`) applies to the one load command.
fn join(kept: &mut DylibUse, again: DylibUse) {
    kept.needed |= again.needed;
    kept.weak |= again.weak;
    kept.reexport |= again.reexport;
    kept.upward |= again.upward;
    kept.autolinked &= again.autolinked;
}

/// Join the libraries of the same install name, at the place of the first.
fn combine(mut dylibs: Vec<MachoDylib>, input_uses: &[DylibUse], previous: bool) -> Combined {
    let (mut implicit, mut weak) = (false, false);
    for input_use in input_uses {
        implicit |= input_use.reexport_parent.is_some();
        weak |= input_use.weak;
    }
    let mut uses = Vec::with_capacity(dylibs.len());
    let mut seen = FxHashMap::default();
    let mut canonical = (previous || (implicit && weak)).then(|| Vec::with_capacity(dylibs.len()));
    let mut index = 0;
    while index < dylibs.len() {
        let input_use = input_uses.get(index).copied().unwrap_or_default();
        let into = match seen.entry(dylibs[index].install_name.clone()) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                let into = uses.len();
                slot.insert(into);
                uses.push(input_use);
                dylibs.swap(into, index);
                into
            }
            std::collections::hash_map::Entry::Occupied(slot) => {
                let into = *slot.get();
                join(&mut uses[into], input_use);
                let duplicate = std::mem::take(&mut dylibs[index]);
                bald_macho_dylib_merge::merge(&mut dylibs[into], duplicate);
                into
            }
        };
        if let Some(canonical) = &mut canonical {
            canonical.push(into);
        }
        index += 1;
    }
    dylibs.truncate(uses.len());
    Combined { dylibs, uses, canonical }
}

/// A weak library also weakens what only it passes on. This runs after
/// duplicate options have been combined, on the places in `canonical`, even
/// when either end had repeated inputs. A queue visits each weak library and
/// its outgoing edges once, including cycles.
fn spread_weak(uses: &mut [DylibUse], input_uses: &[DylibUse], canonical: &[usize]) {
    let mut heads = vec![usize::MAX; uses.len()];
    let mut edges: Vec<(usize, usize)> = Vec::new();
    // Only a library the weak one linked implicitly inherits its
    // weakness: one the command line links in its own right keeps the
    // strength asked for, wherever it appears.
    let mut index = 0;
    while index < input_uses.len() && index < canonical.len() {
        let input_use = input_uses[index];
        if input_use.autolinked
            && let Some(parent) = input_use.reexport_parent
            && parent < canonical.len()
        {
            let parent = canonical[parent];
            edges.push((canonical[index], heads[parent]));
            heads[parent] = edges.len() - 1;
        }
        index += 1;
    }
    let mut queue = Vec::new();
    let mut index = 0;
    while index < uses.len() {
        if uses[index].weak {
            queue.push(index);
        }
        index += 1;
    }
    let mut cursor = 0;
    while cursor < queue.len() {
        let mut edge = heads[queue[cursor]];
        cursor += 1;
        while edge != usize::MAX {
            let (child, next) = edges[edge];
            if !uses[child].weak {
                uses[child].weak = true;
                queue.push(child);
            }
            edge = next;
        }
    }
}

/// `-flat_namespace` loads each dylib's dependencies and inlines their
/// exports, but a name another dylib exports itself is that library's, as
/// in ld64: the indirect copy must not credit its importer's parent, which
/// would let `-dead_strip_dylibs` keep the parent and drop the provider.
pub fn prefer_own_exports(dylibs: &mut [MachoDylib]) {
    if dylibs.iter().all(|dylib| dylib.flat_inherited.is_empty()) {
        return;
    }
    let own: FxHashSet<Vec<u8>> = (dylibs.iter())
        .flat_map(|dylib| &dylib.exports[..dylib.own_exports.min(dylib.exports.len())])
        .cloned()
        .collect();
    for dylib in dylibs.iter_mut().filter(|dylib| !dylib.flat_inherited.is_empty()) {
        let own_count = dylib.own_exports.min(dylib.exports.len());
        let own_here: FxHashSet<&[u8]> = dylib.exports[..own_count].iter().map(Vec::as_slice).collect();
        let flat: FxHashSet<&[u8]> = (dylib.flat_inherited.iter())
            .map(Vec::as_slice)
            .filter(|name| own.contains(*name) && !own_here.contains(name))
            .collect();
        if flat.is_empty() {
            continue;
        }
        let mut position = 0;
        dylib.exports.retain(|name| {
            position += 1;
            position <= own_count || !flat.contains(name.as_slice())
        });
        let kept: FxHashSet<&[u8]> = dylib.exports.iter().map(Vec::as_slice).collect();
        dylib.weak_exports.retain(|name| !flat.contains(name.as_slice()) || kept.contains(name.as_slice()));
    }
}

/// `-flat_namespace`: dyld finds every import by name in all images, so
/// each binds with the flat-lookup ordinal, whichever dylib exports it.
pub fn flatten(import_ordinal: &mut NameMap<DylibOrdinal>) {
    let flat = DylibOrdinal::from_raw(i64::from(bald_macho_types::BIND_SPECIAL_DYLIB_FLAT_LOOKUP));
    import_ordinal.values_mut().for_each(|ordinal| *ordinal = flat);
}

/// The place of the library that a name comes from, if it has one.
fn source(import_ordinal: &NameMap<DylibOrdinal>, name: NameId, count: usize) -> Option<usize> {
    let ordinal = import_ordinal.get(&name)?.raw();
    (ordinal > 0 && ordinal as u64 <= count as u64).then(|| ordinal as usize - 1)
}

/// The indices of the dylibs none of `imports` comes from.
pub fn unused(
    count: usize,
    imports: impl IntoIterator<Item = NameId>,
    import_ordinal: &NameMap<DylibOrdinal>,
) -> Vec<usize> {
    let mut used = vec![false; count];
    for name in imports {
        if let Some(index) = source(import_ordinal, name, count) {
            used[index] = true;
        }
    }
    let mut unused = Vec::new();
    let mut index = 0;
    while index < count {
        if !used[index] {
            unused.push(index);
        }
        index += 1;
    }
    unused
}

/// A referenced previous provider fulfils its parent's explicit linkage.
pub fn fulfil_previous(
    previous: &[bald_macho_types::PreviousDylib],
    imports: impl Iterator<Item = NameId>,
    import_ordinal: &NameMap<DylibOrdinal>,
    names: &NameTable,
    uses: &mut [DylibUse],
) {
    if previous.is_empty() {
        return;
    }
    let imported: NameSet = imports.collect();
    fulfil(previous, &imported, import_ordinal, names, uses);
}

fn fulfil(
    previous: &[bald_macho_types::PreviousDylib],
    imported: &NameSet,
    import_ordinal: &NameMap<DylibOrdinal>,
    names: &NameTable,
    uses: &mut [DylibUse],
) {
    let mut index = 0;
    while index < previous.len() {
        let edge = &previous[index];
        if provides(edge, imported, import_ordinal, names) {
            uses[edge.parent].autolinked = true;
        }
        index += 1;
    }
}

/// Whether the image imports one of the names from their older home.
fn provides(
    edge: &bald_macho_types::PreviousDylib,
    imported: &NameSet,
    import_ordinal: &NameMap<DylibOrdinal>,
    names: &NameTable,
) -> bool {
    let mut index = 0;
    while index < edge.symbols.len() {
        if let Some(name) = names.find(&edge.symbols[index])
            && imported.contains(&name)
            && import_ordinal.get(&name).is_some_and(|ordinal| ordinal.raw() == edge.provider as i64 + 1)
        {
            return true;
        }
        index += 1;
    }
    false
}

/// The install names of `dylibs`, but for those linked only as another's
/// public re-exports: such a one may have no file of its own, and the
/// library that re-exports it answers for its names.
pub fn named(dylibs: &[MachoDylib], uses: &[DylibUse]) -> Vec<String> {
    let implicit = |dylib_use: &DylibUse| dylib_use.autolinked && dylib_use.reexport_parent.is_some();
    (dylibs.iter().enumerate())
        .filter(|&(index, _)| !uses.get(index).is_some_and(implicit))
        .map(|(_, dylib)| dylib.install_name.clone())
        .collect()
}

/// Drop the `unused` dylibs that are neither needed nor re-exported, of
/// all of them (`-dead_strip_dylibs`) or else just the auto-linked ones,
/// renumbering the ordinals of the rest. Apple `ld` keeps libSystem
/// regardless: its initializers set up the process. Returns the weak export
/// names of removed libraries so native overrides survive reexport stripping.
/// `left_out` gains the names whose chosen library was removed.
pub fn strip(
    unused: &[usize],
    all: bool,
    dylibs: &mut Vec<MachoDylib>,
    uses: &mut Vec<DylibUse>,
    import_ordinal: &mut NameMap<DylibOrdinal>,
    left_out: &mut NameSet,
) -> Vec<Vec<u8>> {
    let dropped = leaving(unused, all, dylibs, uses);
    if !dropped.contains(&true) {
        return Vec::new();
    }
    // Each kept dylib's new load-command index.
    let renumbered = renumber(&dropped);
    import_ordinal.retain(|&name, ordinal| {
        if ordinal.raw() <= 0 {
            return true;
        }
        let index = usize::try_from(ordinal.raw() - 1).expect("dylib ordinals start at 1");
        match renumbered.get(index).copied().flatten() {
            Some(new) => {
                *ordinal = DylibOrdinal::from_load_command_index_unchecked(new);
                true
            }
            None => {
                left_out.insert(name);
                false
            }
        }
    });
    remove(dylibs, uses, &dropped)
}

/// Remove the dropped libraries, and return their weak exports.
fn remove(dylibs: &mut Vec<MachoDylib>, uses: &mut Vec<DylibUse>, dropped: &[bool]) -> Vec<Vec<u8>> {
    let mut removed_weak = Vec::new();
    let mut index = 0;
    while index < dylibs.len() {
        if dropped[index] {
            removed_weak.append(&mut dylibs[index].weak_exports);
        }
        index += 1;
    }
    keep(dylibs, dropped);
    keep(uses, dropped);
    removed_weak
}

/// The libraries to drop.
fn leaving(unused: &[usize], all: bool, dylibs: &[MachoDylib], uses: &[DylibUse]) -> Vec<bool> {
    let mut dropped = Vec::with_capacity(dylibs.len());
    while dropped.len() < dylibs.len() {
        let index = dropped.len();
        let system = dylibs[index].install_name == "/usr/lib/libSystem.B.dylib";
        let optional = all || dylibs[index].dead_strippable;
        let dylib_use = uses.get(index).copied().unwrap_or_default();
        dropped.push(unused.contains(&index) && !system && drops(optional, dylib_use));
    }
    dropped
}

/// Whether a dylib that nothing uses goes. `optional` is set for all of them
/// by `-dead_strip_dylibs`, and for one by its own flag.
fn drops(optional: bool, dylib_use: DylibUse) -> bool {
    (optional || dylib_use.autolinked) && !dylib_use.needed && !dylib_use.reexport
}

/// The place of each kept row once the others are gone.
fn renumber(dropped: &[bool]) -> Vec<Option<usize>> {
    let mut places = Vec::with_capacity(dropped.len());
    let mut next = 0;
    while places.len() < dropped.len() {
        if dropped[places.len()] {
            places.push(None);
        } else {
            places.push(Some(next));
            next += 1;
        }
    }
    places
}

/// Remove the dropped rows and keep the order of the others.
fn keep<T>(rows: &mut Vec<T>, dropped: &[bool]) {
    let mut kept = 0;
    let mut index = 0;
    while index < rows.len() && index < dropped.len() {
        if !dropped[index] {
            rows.swap(kept, index);
            kept += 1;
        }
        index += 1;
    }
    rows.truncate(kept);
}

/// Load weakly each dylib everything imported from which is a weak import,
/// as Apple `ld` does: an image that can do without all of a library's
/// symbols can launch without the library.
pub fn weaken_optional(
    uses: &mut [DylibUse],
    imports: impl IntoIterator<Item = NameId>,
    import_ordinal: &NameMap<DylibOrdinal>,
    weak_imports: &NameSet,
) {
    // Per dylib: whether it has an import, and whether one is strong.
    let mut imported = vec![(false, false); uses.len()];
    for name in imports {
        if let Some(index) = source(import_ordinal, name, uses.len()) {
            let (_, strong) = imported[index];
            imported[index] = (true, strong || !weak_imports.contains(&name));
        }
    }
    let mut index = 0;
    while index < uses.len() {
        let (any, strong) = imported[index];
        let dylib_use = &mut uses[index];
        dylib_use.optional = !dylib_use.weak && any && !strong;
        dylib_use.weak |= dylib_use.optional;
        index += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn options_on_a_repeated_library_apply_to_its_one_load_command() {
        let dylib = || MachoDylib {
            app_extension_unsafe: false,
            warnings: Vec::new(),
            dead_strippable: false,
            thread_local_exports: Vec::new(),
            install_name: "/S/L/F/Foo.framework/Foo".into(),
            exports: Vec::new(),
            weak_exports: Vec::new(),
            reexported: Vec::new(),
            compatibility_version: 0x1_0000,
            current_version: 0x1_0000,
            own_exports: 0,
            inlined: Vec::new(),
            allowable_clients: Vec::new(),
            parent_umbrella: None,
            flat_inherited: Vec::new(),
        };
        let weak = DylibUse { weak: true, ..DylibUse::default() };
        let mut names = NameTable::default();
        let plan = plan(vec![dylib(), dylib()], &[DylibUse::default(), weak], (&[], &[], &[]), &mut names);
        assert_eq!(plan.dylibs.len(), 1);
        assert!(plan.uses[0].weak);
    }
    #[test]
    fn duplicate_requests_accumulate_policy_in_every_order_and_keep_distinct_installs() {
        let dylib = |install: &str| MachoDylib {
            app_extension_unsafe: false,
            warnings: Vec::new(),
            dead_strippable: false,
            thread_local_exports: Vec::new(),
            install_name: install.into(),
            exports: vec![b"_value".to_vec()],
            weak_exports: Vec::new(),
            reexported: Vec::new(),
            compatibility_version: 0x1_0000,
            current_version: 0x1_0000,
            own_exports: 1,
            inlined: Vec::new(),
            allowable_clients: Vec::new(),
            parent_umbrella: None,
            flat_inherited: Vec::new(),
        };
        for bits in 0..32 {
            for reverse in [false, true] {
                let requested = DylibUse {
                    weak: bits & 1 != 0,
                    needed: bits & 2 != 0,
                    reexport: bits & 4 != 0,
                    upward: bits & 8 != 0,
                    autolinked: bits & 16 != 0,
                    ..DylibUse::default()
                };
                let auto = DylibUse { autolinked: true, ..DylibUse::default() };
                let uses = if reverse { [requested, auto] } else { [auto, requested] };
                let mut names = NameTable::default();
                let mut second = dylib("/one");
                second.exports = vec![b"_other".to_vec()];
                let mut result = plan(
                    vec![dylib("/one"), second, dylib("/two")],
                    &[uses[0], uses[1], DylibUse::default()],
                    (&[], &[], &[]),
                    &mut names,
                );
                assert_eq!(result.dylibs.len(), 2);
                assert!(names.find(b"_other").is_some());
                let kept = result.uses[0];
                assert_eq!(
                    (kept.weak, kept.needed, kept.reexport, kept.upward, kept.autolinked),
                    (requested.weak, requested.needed, requested.reexport, requested.upward, requested.autolinked)
                );
                let value = names.find(b"_value").unwrap();
                assert_eq!(result.import_ordinal[&value].raw(), 1);
                strip(
                    &[0, 1],
                    true,
                    &mut result.dylibs,
                    &mut result.uses,
                    &mut result.import_ordinal,
                    &mut NameSet::default(),
                );
                assert_eq!(result.dylibs.len(), usize::from(requested.needed || requested.reexport));
            }
        }
    }

    #[test]
    fn duplicate_parent_options_reach_reexports_without_weakening_other_libraries() {
        for weak in [false, true] {
            for reverse in [false, true] {
                let dylib = |install: &str| MachoDylib { install_name: install.into(), ..Default::default() };
                let weak_use = DylibUse { weak, ..Default::default() };
                let parent_uses =
                    if reverse { [weak_use, DylibUse::default()] } else { [DylibUse::default(), weak_use] };
                let inherited =
                    |parent| DylibUse { autolinked: true, reexport_parent: Some(parent), ..Default::default() };
                let mut names = NameTable::default();
                let result = plan(
                    vec![
                        dylib("/ui"),
                        dylib("/other"),
                        dylib("/ui"),
                        dylib("/render"),
                        dylib("/deep"),
                        dylib("/render"),
                    ],
                    &[parent_uses[0], DylibUse::default(), parent_uses[1], inherited(0), inherited(3), inherited(2)],
                    (&[], &[], &[]),
                    &mut names,
                );
                assert_eq!(result.dylibs.len(), 4);
                assert_eq!(result.uses.iter().map(|usage| usage.weak).collect::<Vec<_>>(), [weak, false, weak, weak]);
            }
        }
    }
}

#[cfg(test)]
mod removed_metadata_tests {
    use super::*;
    #[test]
    fn stripping_returns_only_removed_weak_exports() {
        let mut dylibs = vec![
            MachoDylib {
                install_name: "/public/weak".into(),
                weak_exports: vec![b"_removed".to_vec()],
                ..Default::default()
            },
            MachoDylib {
                install_name: "/direct/weak".into(),
                weak_exports: vec![b"_kept".to_vec()],
                ..Default::default()
            },
        ];
        let mut uses = vec![DylibUse { autolinked: true, ..Default::default() }, DylibUse::default()];
        let removed = strip(&[0, 1], false, &mut dylibs, &mut uses, &mut NameMap::default(), &mut NameSet::default());
        assert_eq!(removed, [b"_removed".to_vec()]);
        assert_eq!(dylibs.len(), 1);
        assert_eq!(dylibs[0].weak_exports, [b"_kept".to_vec()]);
    }
}
