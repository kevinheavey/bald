pub mod exported;
pub mod got;
pub mod lld;
use bald_input_types::{FileId, FileRef, GlobalId, InputSymbolId, SectionId};
use bald_iplt_table::{IpltSlotId, IpltTable};
use bald_resolve_types::Resolution;
use rustc_hash::{FxHashMap, FxHashSet};
/// All names of an IFUNC whose stub is the address of one of them get this address, and are
/// ordinary functions from then on.
pub fn canonicalize(
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    iplt: &mut IpltTable,
    global_flags: &mut [u8],
    lld: bool,
) {
    // LLD evaluates aliases after canonicalizing directly referenced IFUNCs.
    // Reuse the original slot: an alias must never acquire a second address.
    if iplt.canonical.is_empty() {
        return;
    }
    let known = settle(files, resolution, &iplt.canonical, global_flags, lld);
    // Ordinary canonical definitions already own their slot. Only a second
    // spelling of a definition needs an origin index. If a directly used
    // spelling is itself an alias, retain the full slot-unification walk.
    let mut definitions =
        if known.second_name { Some(definition_slots(files, resolution, iplt, known.globals, lld)) } else { None };
    share_definitions((files, resolution, lld), &known, &mut definitions, iplt, global_flags);
    let aliases = script_aliases(resolution);
    if !aliases.is_empty() {
        share_script_names(aliases, iplt, global_flags);
    }
}

/// The stub is the address of the name, which is an ordinary function from then on.
#[inline(always)]
fn make_ordinary(global_flags: &mut [u8], id: GlobalId) {
    global_flags[id.index()] &= !bald_reloc_scan::GF_IFUNC;
}

/// The symbol of an input that defines the name.
#[inline(always)]
fn section_of(resolution: &Resolution<'_>, id: GlobalId) -> Option<InputSymbolId> {
    resolution.globals[id.index()].def.section()
}

/// How many globals with a definition have a stub as their address, and whether one of them is a
/// second name of its definition.
struct Settled {
    globals: usize,
    second_name: bool,
}

/// The names whose stub is their address are ordinary functions.
#[inline(always)]
fn settle(
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    canonical: &FxHashSet<bald_got_key::GotTarget>,
    global_flags: &mut [u8],
    lld: bool,
) -> Settled {
    let mut known = Settled { globals: 0, second_name: false };
    for &target in canonical {
        if let bald_got_key::GotTarget::Global(id) = target
            && let Some(origin) = section_of(resolution, id)
        {
            make_ordinary(global_flags, id);
            known.globals += 1;
            known.second_name |= renamed(files, resolution, id, origin, lld);
        }
    }
    known
}

/// Whether GNU ld's rules let the name take the slot of another one.
#[inline(always)]
fn renamed(
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    id: GlobalId,
    origin: InputSymbolId,
    lld: bool,
) -> bool {
    !lld && !owns_definition(files, resolution, id, origin)
}

/// Give the other names of these definitions the same slot. `definitions` may already have the slots.
#[inline(always)]
fn share_definitions(
    (files, resolution, lld): (&[FileRef<'_>], &Resolution<'_>, bool),
    known: &Settled,
    definitions: &mut Option<FxHashMap<InputSymbolId, IpltSlotId>>,
    iplt: &mut IpltTable,
    global_flags: &mut [u8],
) {
    for (index, global) in resolution.globals.iter().enumerate() {
        if let Some(origin) = global.def.section() {
            let id = GlobalId::from_usize_unchecked(index);
            share_definition((files, resolution, lld), known, definitions, iplt, global_flags, (id, origin));
        }
    }
}

#[inline(always)]
fn share_definition(
    (files, resolution, lld): (&[FileRef<'_>], &Resolution<'_>, bool),
    known: &Settled,
    definitions: &mut Option<FxHashMap<InputSymbolId, IpltSlotId>>,
    iplt: &mut IpltTable,
    global_flags: &mut [u8],
    (id, origin): (GlobalId, InputSymbolId),
) {
    if !known.second_name && !second_name(files, resolution, id, origin) {
        return;
    }
    if let Some(slot) = slot_of(definitions, (files, resolution, iplt), origin, known.globals, lld) {
        share_slot(iplt, global_flags, id, slot);
    }
}

/// The slot of a definition. The first question makes the table.
#[inline(always)]
fn slot_of(
    definitions: &mut Option<FxHashMap<InputSymbolId, IpltSlotId>>,
    (files, resolution, iplt): (&[FileRef<'_>], &Resolution<'_>, &IpltTable),
    origin: InputSymbolId,
    capacity: usize,
    lld: bool,
) -> Option<IpltSlotId> {
    let definitions = definitions.get_or_insert_with(|| definition_slots(files, resolution, iplt, capacity, lld));
    definitions.get(&origin).copied()
}

/// The name of an IFUNC that another name defines.
#[inline(always)]
fn second_name(files: &[FileRef<'_>], resolution: &Resolution<'_>, id: GlobalId, origin: InputSymbolId) -> bool {
    !owns_definition(files, resolution, id, origin)
        && files[origin.file.index()].symbols[origin.sym.index()].sym_type() == bald_elf_types::STT_GNU_IFUNC
}

/// The stub in this slot is the address of the name. The result says whether it was not before.
#[inline(always)]
fn share_slot(iplt: &mut IpltTable, global_flags: &mut [u8], id: GlobalId, slot: IpltSlotId) -> bool {
    let target = bald_got_key::GotTarget::global(id);
    let new = iplt.canonical.insert(target);
    iplt.slots.insert(target, slot);
    make_ordinary(global_flags, id);
    new
}

/// The IFUNCs that a script or an option defines as another name, by that name.
#[inline(always)]
fn script_aliases(resolution: &Resolution<'_>) -> FxHashMap<GlobalId, Vec<GlobalId>> {
    let mut aliases: FxHashMap<GlobalId, Vec<GlobalId>> = FxHashMap::default();
    for symbol in &resolution.script_symbols {
        if symbol.sym_type != bald_elf_types::STT_GNU_IFUNC {
            continue;
        }
        let base = match (symbol.alias, symbol.section) {
            (Some(id), _) | (None, bald_resolve_types::ScriptSection::RelativeTo(id)) => Some(id),
            (None, bald_resolve_types::ScriptSection::Absolute | bald_resolve_types::ScriptSection::Evaluated) => None,
        };
        if let Some(base) = base {
            aliases.entry(base).or_default().push(symbol.global);
        }
    }
    aliases
}

/// Give these names of IFUNCs, and in turn their own aliases, the slot of the name that they stand for.
#[inline(always)]
fn share_script_names(
    mut aliases: FxHashMap<GlobalId, Vec<GlobalId>>,
    iplt: &mut IpltTable,
    global_flags: &mut [u8],
) {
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
                make_ordinary(global_flags, id);
                pending.push(id);
            }
        }
    }
}

#[inline]
fn owns_definition(files: &[FileRef<'_>], resolution: &Resolution<'_>, id: GlobalId, origin: InputSymbolId) -> bool {
    match origin.sym.index().checked_sub(files[origin.file.index()].first_global) {
        Some(index) => resolution.file_globals[origin.file.index()].get(index).is_some_and(|owner| *owner == id),
        None => false,
    }
}

/// The definition that a name lends its slot to. With LLD's rules that is only the name that defines it.
#[inline(always)]
fn definition_slot(
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    iplt: &IpltTable,
    target: bald_got_key::GotTarget,
    lld: bool,
) -> Option<(InputSymbolId, IpltSlotId)> {
    let bald_got_key::GotTarget::Global(id) = target else { return None };
    let origin = section_of(resolution, id)?;
    if !lld || owns_definition(files, resolution, id, origin) { Some((origin, iplt.slots[&target])) } else { None }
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
        if let Some((origin, slot)) = definition_slot(files, resolution, iplt, target, lld) {
            definitions.insert(origin, slot);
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
    let bald_got_key::GotTarget::Global(id) = target else { return None };
    let origin = lld::origin(resolution, id)?;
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
