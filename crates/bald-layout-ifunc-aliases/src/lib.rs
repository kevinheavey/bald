pub mod exported;
pub mod got;
pub mod lld;
pub mod origins;
pub mod stubs;
use bald_input_types::{FileId, FileRef, GlobalId, InputSymbolId, SectionId};
use bald_iplt_table::{IpltSlotId, IpltTable};
use bald_resolve_types::{Definition, Resolution};
use origins::Origins;
use rustc_hash::{FxHashMap, FxHashSet};
pub fn canonicalize(
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    iplt: &mut IpltTable,
    global_flags: &mut [u8],
    lld: bool,
) {
    // LLD evaluates aliases after canonicalizing directly referenced IFUNCs.
    // Reuse the original slot: an alias must never acquire a second address.
    if !iplt.canonical.is_empty() {
        let mut aliased_canonical = false;
        let mut canonical_globals = 0;
        for &target in &iplt.canonical {
            if let bald_got_key::GotTarget::Global(id) = target
                && let Definition::Section(origin) = resolution.globals[id.index()].def
            {
                global_flags[id.index()] &= !bald_reloc_scan::GF_IFUNC;
                canonical_globals += 1;
                aliased_canonical |= !lld && !owns_definition(files, resolution, id, origin);
            }
        }
        // Ordinary canonical definitions already own their slot. Only a second
        // spelling of a definition needs an origin index. If a directly used
        // spelling is itself an alias, retain the full slot-unification walk.
        let mut definitions =
            aliased_canonical.then(|| definition_slots(files, resolution, iplt, canonical_globals, lld));
        for (index, global) in resolution.globals.iter().enumerate() {
            let Definition::Section(origin) = global.def else { continue };
            // In a static program, few files define IFUNCs.
            if !files[origin.file.index()].symbol_features.has_ifunc() {
                continue;
            }
            let id = GlobalId::from_usize_unchecked(index);
            if !aliased_canonical
                && (owns_definition(files, resolution, id, origin)
                    || files[origin.file.index()].symbols[origin.sym.index()].sym_type()
                        != bald_elf_types::STT_GNU_IFUNC)
            {
                continue;
            }
            let definitions =
                definitions.get_or_insert_with(|| definition_slots(files, resolution, iplt, canonical_globals, lld));
            if let Some(&slot) = definitions.get(&origin) {
                let target = bald_got_key::GotTarget::global(id);
                iplt.canonical.insert(target);
                iplt.slots.insert(target, slot);
                global_flags[index] &= !bald_reloc_scan::GF_IFUNC;
            }
        }
        let mut aliases: FxHashMap<GlobalId, Vec<GlobalId>> = FxHashMap::default();
        for symbol in &resolution.script_symbols {
            if symbol.sym_type != bald_elf_types::STT_GNU_IFUNC {
                continue;
            }
            let base = symbol.alias.or(match symbol.section {
                bald_resolve_types::ScriptSection::RelativeTo(id) => Some(id),
                bald_resolve_types::ScriptSection::Absolute | bald_resolve_types::ScriptSection::Evaluated => None,
            });
            if let Some(base) = base {
                aliases.entry(base).or_default().push(symbol.global);
            }
        }
        if aliases.is_empty() {
            return;
        }
        let mut pending: Vec<_> = iplt
            .canonical
            .iter()
            .filter_map(|target| match target {
                bald_got_key::GotTarget::Global(id) => Some(*id),
                bald_got_key::GotTarget::Local(..) => None,
            })
            .collect();
        while let Some(base) = pending.pop() {
            let Some(children) = aliases.remove(&base) else {
                continue;
            };
            let slot = iplt.slots[&bald_got_key::GotTarget::global(base)];
            for id in children {
                let target = bald_got_key::GotTarget::global(id);
                if iplt.canonical.insert(target) {
                    iplt.slots.insert(target, slot);
                    global_flags[id.index()] &= !bald_reloc_scan::GF_IFUNC;
                    pending.push(id);
                }
            }
        }
    }
}

#[inline]
fn owns_definition(files: &[FileRef<'_>], resolution: &Resolution<'_>, id: GlobalId, origin: InputSymbolId) -> bool {
    origin
        .sym
        .index()
        .checked_sub(files[origin.file.index()].first_global)
        .and_then(|index| resolution.file_globals[origin.file.index()].get(index))
        == Some(&id)
}

fn definition_slots(
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    iplt: &IpltTable,
    capacity: usize,
    lld: bool,
) -> FxHashMap<InputSymbolId, IpltSlotId> {
    let mut definitions = FxHashMap::with_capacity_and_hasher(capacity, Default::default());
    for &target in &iplt.canonical {
        if let bald_got_key::GotTarget::Global(id) = target
            && let Definition::Section(origin) = resolution.globals[id.index()].def
            && (!lld || owns_definition(files, resolution, id, origin))
        {
            definitions.insert(origin, iplt.slots[&target]);
        }
    }
    definitions
}

/// The place of an IFUNC's resolver.
pub type ResolverPlace = (FileId, Option<SectionId>, u64);

fn resolver_place(
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    target: bald_got_key::GotTarget,
) -> Option<ResolverPlace> {
    let origin = match target {
        bald_got_key::GotTarget::Global(id) => lld::origin(resolution, id)?,
        bald_got_key::GotTarget::Local(file, sym) => InputSymbolId::new(file, sym),
    };
    let object = files[origin.file.index()];
    let sym = origin.sym.index();
    Some((origin.file, object.sym_real_section(sym), object.symbols[sym].st_value))
}

/// Gives the IFUNCs that a file uses their slots, until there are too many. In GNU mode, global
/// names of one place share a slot. `places` has the slot of each place.
pub fn add_targets(
    iplt: &mut IpltTable,
    places: &mut FxHashMap<ResolverPlace, IpltSlotId>,
    (files, resolution): (&[FileRef<'_>], &Resolution<'_>),
    targets: &[bald_got_key::GotTarget],
    lld: bool,
) -> bool {
    if iplt.keys.is_empty() {
        iplt.slots.reserve(targets.len());
        iplt.keys.reserve(targets.len());
    }
    for &target in targets {
        let place = if lld { None } else { resolver_place(files, resolution, target) };
        let Some(place) = place else {
            if !iplt.try_add(target) {
                return false;
            }
            continue;
        };
        if places.is_empty() {
            places.reserve(targets.len());
        }
        if let Some(&slot) = places.get(&place) {
            iplt.slots.insert(target, slot);
            continue;
        }
        if !iplt.try_add(target) {
            return false;
        }
        places.insert(place, iplt.slots[&target]);
    }
    true
}

/// Mark the slots of the names that code calls or whose address it computes. `stubs` has a
/// flag for each slot.
pub fn mark_stubs(iplt: &IpltTable, direct: &[bald_got_key::GotTarget], stubs: &mut [bool]) {
    for target in direct {
        stubs[iplt.slots[target].index()] = true;
    }
}

/// The stub in a marked slot is the address of all names that share the slot, so that
/// `&f == &alias`.
pub fn share_stubs(
    iplt: &IpltTable,
    names: &[bald_got_key::GotTarget],
    stubs: &[bool],
    canonical: &mut FxHashSet<bald_got_key::GotTarget>,
) {
    for &target in names {
        if stubs[iplt.slots[&target].index()] {
            canonical.insert(target);
        }
    }
}

/// The places of these names and their slots, sorted.
#[must_use]
pub fn sorted_places(
    iplt: &IpltTable,
    (files, origins): (&[FileRef<'_>], &Origins<'_, '_>),
    names: &FxHashSet<bald_got_key::GotTarget>,
) -> Vec<(ResolverPlace, IpltSlotId)> {
    let mut places = Vec::with_capacity(names.len());
    places.extend(names.iter().filter_map(|&name| Some((origins.place(files, name)?, iplt.slots[&name]))));
    places.sort_unstable();
    places
}

fn slot_at(places: &[(ResolverPlace, IpltSlotId)], place: ResolverPlace) -> Option<IpltSlotId> {
    places.binary_search_by_key(&place, |entry| entry.0).ok().map(|found| places[found].1)
}

/// Give the global names that no file mentions the slot of their IFUNC, if that is among
/// `places`, and add them to `direct`. A library can ask for such a name, and has to find the
/// address of the others.
pub fn add_unused_names(
    iplt: &mut IpltTable,
    (files, resolution, origins): (&[FileRef<'_>], &Resolution<'_>, &Origins<'_, '_>),
    places: &[(ResolverPlace, IpltSlotId)],
    direct: &mut FxHashSet<bald_got_key::GotTarget>,
) {
    let mut add = |id: GlobalId| {
        let target = bald_got_key::GotTarget::global(id);
        if let Some(place) = origins.place(files, target)
            && let Some(slot) = slot_at(places, place)
            && !iplt.slots.contains_key(&target)
        {
            iplt.slots.insert(target, slot);
            direct.insert(target);
        }
    };
    for used in places.chunk_by(|a, b| a.0.0 == b.0.0) {
        let file = used[0].0.0.index();
        let object = files[file];
        for (symbol, &id) in object.symbols[object.first_global..].iter().zip(resolution.file_globals[file].iter()) {
            if symbol.sym_type() == bald_elf_types::STT_GNU_IFUNC {
                add(id);
            }
        }
    }
    // Names of `--defsym` have the place of the name that they stand for.
    resolution.defsym_aliases.iter().copied().for_each(&mut add);
    for symbol in &resolution.script_symbols {
        if symbol.sym_type == bald_elf_types::STT_GNU_IFUNC {
            add(symbol.global);
        }
    }
}

/// These names have a stub as their address, so they are ordinary functions from then on.
pub fn make_ordinary(canonical: &FxHashSet<bald_got_key::GotTarget>, global_flags: &mut [u8]) {
    for target in canonical {
        if let bald_got_key::GotTarget::Global(id) = target {
            global_flags[id.index()] &= !bald_reloc_scan::GF_IFUNC;
        }
    }
}

/// Publish fixed GNU x86-64 direct-address facts without changing resolver
/// flags. Call after `canonicalize`: these demands do not require its global walk.
pub fn retain_direct(iplt: &mut IpltTable, direct: FxHashSet<bald_got_key::GotTarget>) {
    if direct.is_empty() {
        return;
    }
    debug_assert!(iplt.canonical.is_empty());
    iplt.canonical = direct;
}

/// Whether a GOT address is the resolver result rather than a canonical stub.
#[inline]
pub fn resolver_got(arch: bald_elf_types::Arch, lld: bool, pic: bool, direct: bool) -> bool {
    use bald_elf_types::Arch;
    if lld {
        return (arch.is_x86_64() || arch.is_arm()) && (pic || !direct) || arch.is_aarch64() || arch.is_riscv();
    }
    // Fixed i386 images keep canonical stub addresses in ordinary GOT words.
    (arch.is_aarch64()
        || arch.is_riscv()
        || pic && (arch.is_arm() || matches!(arch, Arch::Ppc64 | Arch::Ppc64Be))
        || arch.is_x86_family())
        && (pic || !direct && arch != Arch::X86)
}

/// A tagged native alias uses the same loader-filled resolver slot as its
/// protected GNU export, including under function-only symbolic binding.
#[inline]
pub fn resolver_got_target(
    iplt: &IpltTable,
    target: bald_got_key::GotTarget,
    (arch, lld, pic, direct): (bald_elf_types::Arch, bool, bool, bool),
) -> bool {
    resolver_got(arch, lld, pic, direct)
        || !lld && pic && arch == bald_elf_types::Arch::Sparc64 && iplt.resolver_words.contains(&target)
}

#[inline]
fn is_ifunc(
    files: &[bald_input_types::FileRef<'_>],
    global_flags: &[u8],
    iplt: &IpltTable,
    target: bald_got_key::GotTarget,
) -> bool {
    match target {
        bald_got_key::GotTarget::Global(global) => global_flags[global.index()] & bald_reloc_scan::GF_IFUNC != 0,
        bald_got_key::GotTarget::Local(file, symbol) => {
            files[file.index()].symbols[symbol.index()].sym_type() == bald_elf_types::STT_GNU_IFUNC
                && !iplt.canonical.contains(&target)
        }
    }
}

/// Whether an ordinary address keeps its GOT slot rather than an IFUNC resolver slot.
#[inline]
fn retain_got_address(
    (files, flags, iplt): (&[bald_input_types::FileRef<'_>], &[u8], &IpltTable),
    target: bald_got_key::GotTarget,
    (arch, lld, pic, canonical): (bald_elf_types::Arch, bool, bool, bool),
    has_ifuncs: bool,
    imported: impl Fn(bald_input_types::GlobalId) -> bool,
) -> bool {
    !((has_ifuncs || matches!(target, bald_got_key::GotTarget::Global(_)))
        && is_ifunc(files, flags, iplt, target)
        && !matches!(target, bald_got_key::GotTarget::Global(global) if imported(global))
        && resolver_got_target(iplt, target, (arch, lld, pic, canonical && iplt.canonical.contains(&target))))
}
