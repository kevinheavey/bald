use bald_macho_core::{Def, Imports, MachoPlacements, OutSec, Placement};
use bald_macho_ids::{AtomId, DylibOrdinal, OutputSectionId};
use bald_macho_incr_changed::Changed;
use bald_macho_incr_gone::Gone;
use bald_macho_incr_live::match_atoms::{
    ClaimInputs, anchor_atoms, claim_old_selves, literal, literal_index, resolve_names, skipped,
};
use bald_macho_incr_live::placement::{defines_external, extend_tails, raise_alignment};
use bald_macho_incr_live::{atom_keys, atom_symbols, live_atoms};
use bald_macho_incr_refs::{implicit_addresses, recorded::Recorded, recorded::recorded};
use bald_macho_incr_state::{AtomState, GlobalState, StateView};
use bald_macho_input::MachoObject;
use bald_macho_names::{NameId, NameTable, ObjectNames, ObjectNamesBuilder};
use bald_symbol_pattern::bytes::BytePattern;
use rustc_hash::{FxHashMap, FxHashSet};

/// How the full link split objects into atoms.
#[derive(Clone, Copy)]
pub struct Split {
    /// Every symbol starts an atom (`-dead_strip` or `-order_file`).
    pub all: bool,
    /// Only atoms something live reaches are kept (`-dead_strip`).
    pub dead_strip: bool,
    /// Public definitions root dylibs and bundles, including newly added names.
    pub keep_all_globals: bool,
    /// The image exports weak names (MH_WEAK_DEFINES), which another
    /// image may have coalesced with: they keep their address.
    pub weak_exports: bool,
    /// The image's own references to weak names go through dyld
    /// (MH_BINDS_TO_WEAK), which a patch does not redo.
    pub binds_to_weak: bool,
    /// String literals keep their input section (`-separate_cstring_literal_sections`).
    pub separate_literals: bool,
    /// The full link moved constant `__DATA` sections to `__DATA_CONST`
    /// and renamed nothing else: changed atoms go where the full link put them.
    pub data_const: bool,
}
/// The changed objects, ready to relocate.
pub struct Mini {
    pub dead_strip: bool,
    pub arch: bald_macho_core::Arch,
    pub objects: Vec<MachoObject<'static>>,
    pub old: bald_macho_incr_live::ObjectMap,
    /// Recorded objects that are gone, replaced by nothing.
    pub removed: Vec<usize>,
    pub names: NameTable<'static>,
    /// Each name's recorded global, by [`NameId`].
    pub recorded: Vec<Option<u32>>,
    pub object_names: ObjectNames,
    pub globals: bald_macho_names::map::NameMap<Def>,
    pub imports: Imports,
    pub import_ordinal: FxHashMap<NameId, DylibOrdinal>,
    pub weak_imports: FxHashSet<NameId>,
    /// Source declarations, before dead stripping; true means all are weak.
    pub declared_imports: FxHashMap<NameId, bool>,
    /// Recorded imports that a full `-dead_strip` link would not bind.
    pub lost_imports: Vec<usize>,
    /// The atoms kept that such a link would strip, by object and index.
    pub unreached: FxHashSet<(usize, usize)>,
    /// The weak names a changed object's copy defines, and those of them the full link made local.
    pub weak_defs: FxHashSet<NameId>,
    pub hidden_weak: FxHashSet<NameId>,
    /// Functions other objects reach at an address their code left.
    pub thunks: Vec<Thunk>,
    /// Names whose new references need their code, not an entry thunk.
    pub interior: FxHashSet<NameId>,
    pub placements: MachoPlacements,
    pub out_secs: Vec<OutSec>,
    pub alignments_changed: bool,
    /// Each placed atom's new state, by (object, atom).
    pub placed: Vec<(usize, usize, AtomState)>,
    /// The old atoms' `[addr, addr + slot)`: what the patch frees.
    pub old_ranges: Vec<(u64, u64)>,
    /// Where each section's free reserve now begins.
    pub cursors: Vec<u64>,
}
/// Reserved bytes for the jump at a moved function's public address.
pub const THUNK_SIZE: u64 = 12;

/// A branch at `at`, the address `name` keeps, to its code at `target`.
#[derive(Clone, Copy)]
pub struct Thunk {
    pub name: NameId,
    pub at: u64,
    pub target: u64,
}

/// Whether data comes before the function at `value` in its section, under
/// an `.alt_entry` or in an object without subsections: bytes that no code
/// runs on from.
fn data_before(object: &MachoObject<'_>, section: usize, value: u64, arch: bald_macho_core::Arch) -> bool {
    let section = &object.sections[section];
    let offset = value.saturating_sub(section.addr) as usize;
    offset != 0
        && section.is_code()
        && bald_elf64_view::runs_on::surely(
            if arch == bald_macho_core::Arch::Arm64 { bald_elf_types::EM_AARCH64 } else { bald_elf_types::EM_X86_64 },
            object.section_bytes(section).get(..offset).unwrap_or_default(),
        )
}

/// Why the changed objects cannot be placed as they are.
pub enum Refusal {
    /// The link must run in full, for this reason.
    Fail(bald_relink_reason::Decline),
    /// The changed objects need more: `pull`, recorded objects that define
    /// names the image dropped, to place too; and `imports`, names the image
    /// does not import, whose dylibs to find; and `lost`, recorded names
    /// still needed that nothing now defines, for gained members. Retry.
    More { pull: Vec<usize>, imports: Vec<String>, lost: Vec<String> },
}

impl From<String> for Refusal {
    fn from(message: String) -> Self {
        Self::Fail(message.into())
    }
}

impl From<&str> for Refusal {
    fn from(message: &str) -> Self {
        Self::Fail(message.into())
    }
}

fn fail<T>(message: impl Into<String>) -> Result<T, Refusal> {
    Err(Refusal::Fail(bald_relink_reason::Decline::proof(message)))
}

/// The full link merged every input's Objective-C image info into the first's:
/// each flag stays, or a version is the lowest, only as all of them agree. A
/// changed object whose own record is the merged one leaves that as it is,
/// whatever its old record was. Give the first input's object that record and
/// empty the others', as the full link did; false if any record differs.
fn keep_image_info(
    objects: &mut [MachoObject<'static>],
    old_atoms: &[Vec<AtomState>],
    out_secs: &[OutSec],
    old_bytes: &dyn Fn(u64, usize) -> Option<Vec<u8>>,
) -> bool {
    let info = |name: &str| bald_macho_types::SectionKind::ObjcImageInfo.is(name);
    for (object, old) in objects.iter_mut().zip(old_atoms) {
        for index in 0..object.sections.len() {
            let section = &object.sections[index];
            if !info(&section.sectname) {
                continue;
            }
            let Some(out) = out_secs.iter().position(|out| info(&out.sectname) && out.segname == section.segname)
            else {
                return false;
            };
            if old_bytes(out_secs[out].addr, 8).as_deref() != Some(object.section_bytes(section)) {
                return false;
            }
            if !old.iter().any(|atom| atom.out_sec as usize == out && atom.size == 8) {
                let section = &mut object.sections[index];
                section.size = 0;
                section.extras_mut().rewritten = Some(Vec::new());
            }
        }
    }
    true
}

/// `old_bytes` reads the image; `new_imports` supplies new dylib ordinals.
/// `linker_held` identifies metadata consumers; `required` names must stay defined.
#[expect(clippy::too_many_arguments)]
pub fn prepare(
    par: &bald_par::Par,
    arch: bald_macho_core::Arch,
    changed: &[Changed],
    parsed: Vec<MachoObject<'static>>,
    state: &StateView<'_>,
    split: Split,
    old_bytes: &dyn Fn(u64, usize) -> Option<Vec<u8>>,
    new_imports: &FxHashMap<String, i64>,
    removed: &[usize],
    linker_held: &(dyn Fn(&str) -> bool + Sync),
    required: &(dyn Fn(&str) -> bool + Sync),
    visibility: (Option<&[BytePattern]>, Option<&[BytePattern]>),
) -> Result<Mini, Refusal> {
    bald_macho_incr_lto_roots::check(state, changed, &parsed, removed).map_err(Refusal::from)?;
    let mut objects = parsed;
    if objects.iter().any(|object| object.cputype != arch.cputype() || object.has_indirect_symbols) {
        return fail("a changed object has a different architecture or indirect aliases");
    }
    bald_macho_incr_refs::sections::name(&mut objects, (split.separate_literals, split.data_const));
    if split.all {
        bald_macho_atoms::split_atoms(par, &mut objects);
    } else {
        bald_macho_atoms::split_weak_functions::<true>(par, &mut objects, false);
    }
    match bald_macho_eh_prune::implicit::explicit_frame_pointers(par, &mut objects) {
        Ok(true) => {}
        // A full link refuses the object, naming the frame.
        Ok(false) => return fail("a changed object's __eh_frame is malformed or describes code outside every section"),
        Err(error) => return fail(error.to_string()),
    }
    let old = bald_macho_incr_live::ObjectMap::new(changed.iter().map(|object| object.index).collect(), state);
    // The recorded objects this patch replaces: the changed ones, then the
    // ones an archive lost, whose slots and names it takes over too.
    let old_all: Vec<usize> = old.owners().iter().chain(removed).copied().collect();
    let old_set: FxHashSet<u32> = old.recorded().chain(removed).map(|&index| index as u32).collect();
    bald_macho_incr_refs::commons::check(state, &objects, old.previous(), removed).map_err(Refusal::from)?;
    // The globals some object that did not change refers to: those keep
    // their definition and address. Each global counts the objects that
    // refer to it, the changed ones' old selves among them.
    let changed_users = bald_macho_incr_gone::ref_counts(state, old.recorded().chain(removed), false);
    // An unchanged object's losing weak copy refers to the winner too.
    let copies = bald_macho_incr_live::weak::Copies::new(state, old.recorded().chain(removed).copied());
    let used = |global: usize| {
        state.users(global) > changed_users.get(&global).copied().unwrap_or(0)
            || copies.outside(state, global).copies != 0
    };
    // What a fresh -dead_strip link still reaches from outside: references
    // from kept atoms only, and no losing weak copy (a fresh link drops it).
    let changed_live = bald_macho_incr_gone::ref_counts(state, old.recorded().chain(removed), true);
    let live_used = |global: usize| state.live_users(global) > changed_live.get(&global).copied().unwrap_or(0);
    let symbol_count = objects.iter().map(|object| object.symbols.len()).sum();
    let mut names = NameTable::with_capacity(symbol_count);
    let mut object_names = ObjectNamesBuilder::with_capacity(objects.len(), symbol_count);
    for object in &objects {
        let mut row = object_names.start_object();
        for name in object.symbol_names() {
            row.push(names.intern_hashed_unchecked(name));
        }
    }
    let object_names = object_names.finish();
    let name_of = |object: usize, symbol: usize| {
        object_names.get(bald_macho_ids::InputSymbolId::from_indices_unchecked(object, symbol))
    };
    let text = |name: NameId| String::from_utf8_lossy(names.get(name)).into_owned();
    // Each name's recorded global, looked up once: every pass below asks.
    let resolved = resolve_names(par, &names, &objects, &name_of, state);
    let global_index = |name: NameId| resolved[name.index()].map(|index| index as usize);
    let global_of = |name: NameId| global_index(name).map(|index| state.global_at(index));
    // What the changed objects define, which must not take a name from an
    // object that did not change, nor give one up that such an object uses.
    let mut globals: bald_macho_names::map::NameMap<Def> = Default::default();
    let mut weak_copies: FxHashMap<NameId, Vec<(usize, usize)>> = FxHashMap::default();
    for (object_index, object) in objects.iter().enumerate() {
        for (symbol_index, symbol) in object.symbols.iter().enumerate() {
            if symbol.is_stab()
                || !symbol.is_ext()
                || !(symbol.is_defined_sect() || symbol.is_absolute() || symbol.is_common())
            {
                continue;
            }
            let name = name_of(object_index, symbol_index);
            if symbol.is_common() || (symbol.is_weak_def() && symbol.is_defined_sect()) {
                // A common can satisfy demand before archive search. Weak copies
                // instead need choose_weak's recorded-copy and live-winner proof.
                if symbol.is_common()
                    && let Some(definer) = global_of(name).and_then(|global| global.definer)
                    && definer.index() < state.object_count()
                    && !old_set.contains(&definer.get())
                    && state.object_name(definer.index()).ends_with(')')
                    && state.object_name(definer.index()).contains('(')
                {
                    return fail(format!("{} may preempt an archive member", text(name)));
                }
                if symbol.is_common() {
                    continue;
                }
                if global_of(name).is_none() && state.import(&text(name)).is_some() {
                    return fail(format!("{} becomes a definition instead of an import", text(name)));
                }
                // Existing weak names retain their coalescing slots and
                // exported addresses. A new weak binding needs a full link.
                if split.binds_to_weak && global_of(name).is_none_or(|g| g.flags & GlobalState::WEAK == 0) {
                    return fail(format!("{} defines weak {}", object.name, text(name)));
                }
                weak_copies.entry(name).or_default().push((object_index, symbol_index));
                continue;
            }
            match global_of(name) {
                Some(global) if !global.definer.is_some_and(|d| old_set.contains(&d.get())) => {
                    return fail(format!("{} defines {}, defined elsewhere", object.name, text(name)));
                }
                None if state.import(&text(name)).is_some() => {
                    return fail(format!("{} defines {}, which the image imports", object.name, text(name)));
                }
                _ => {}
            }
            let def = if symbol.is_absolute() {
                Def::Absolute { value: symbol.n_value }
            } else {
                Def::Section {
                    obj: bald_macho_ids::ObjectId::from_usize_unchecked(object_index),
                    sect: object.sym_sect[symbol_index],
                    value: symbol.n_value,
                }
            };
            if globals.insert(name, def).is_some() {
                return fail(format!("{} is defined twice", text(name)));
            }
        }
    }
    copies
        .dropped_keep_visibility(state, &old_set, &|name| {
            names.find(name).is_some_and(|name| weak_copies.contains_key(&name))
        })
        .map_err(Refusal::from)?;
    let weak = bald_macho_incr_live::weak::choose_weak(
        &objects,
        weak_copies,
        &globals,
        &old,
        state,
        &old_set,
        &global_of,
        &|name| global_index(name).map_or_else(Default::default, |global| copies.outside(state, global)),
    )
    .map_err(Refusal::from)?;
    globals.extend(weak.globals.iter().copied());
    let dropped: FxHashSet<(usize, usize)> = weak.dropped.iter().copied().collect();
    let defined: FxHashSet<usize> = globals.keys().filter_map(&global_index).collect();
    // The slots of the names here: few of the changed objects' many names
    // have one.
    let local_got: FxHashMap<NameId, u64> =
        state.local_got().filter_map(|(name, slot)| Some((names.find(name.as_bytes())?, slot))).collect();
    // Retained consumers embed both the value and whether dyld slides it.
    // Even equal numeric values need different fixups when binding kind changes.
    for (name, &def) in globals.iter() {
        let Some(index) = global_index(name) else {
            continue;
        };
        let global = state.global_at(index);
        let was_absolute = global.flags & GlobalState::ABSOLUTE != 0;
        let changed = match def {
            Def::Absolute { value } => !was_absolute || global.addr != value,
            Def::Section { .. } => was_absolute,
            Def::Common { .. } => false,
        };
        if changed && (used(index) || local_got.contains_key(&name) || linker_held(global.name)) {
            return fail(format!("{} changes its absolute binding, which retained consumers use", global.name));
        }
    }
    let mut lost = Vec::new();
    for index in old.recorded().chain(removed).flat_map(|&object| state.defines(object)) {
        let global = state.global_at(index);
        if !defined.contains(&index) && (used(index) || required(global.name)) {
            lost.push(global.name.to_owned());
        }
    }
    // What the changed objects use: a recorded definition or an import.
    let mut pull = Vec::new();
    let mut stripped = Vec::new();
    let mut missing = Vec::new();
    let mut imports = Imports::default();
    let mut import_ordinal = FxHashMap::default();
    let mut weak_imports = FxHashSet::default();
    let mut declared_imports = FxHashMap::<_, bool>::default();
    for (object_index, object) in objects.iter().enumerate() {
        for (symbol_index, symbol) in object.symbols.iter().enumerate() {
            if symbol.is_stab() || !symbol.is_ext() || symbol.is_defined_sect() {
                continue;
            }
            let name = name_of(object_index, symbol_index);
            if let Some(weak) = declared_imports.get_mut(&name) {
                *weak &= symbol.n_desc & bald_macho_types::N_WEAK_REF != 0;
            }
            if globals.contains_key(&name) || imports.names.contains(&name) {
                continue;
            }
            if let Some(recorded) = global_of(name).map(recorded) {
                let global = match recorded {
                    Recorded::Common(addr) => {
                        globals.insert(name, Def::Common { addr });
                        continue;
                    }
                    Recorded::Definition(global) => global,
                };
                let Some(definer) = global.definer.filter(|d| !old_set.contains(&d.get())) else {
                    // What LTO dropped is lost only to a live atom (below).
                    if global.definer.is_none() && global.flags & GlobalState::LTO != 0 {
                        stripped.push((object_index, symbol_index, Err(global.name)));
                    } else {
                        lost.push(global.name.to_owned());
                    }
                    continue;
                };
                if global.addr == 0 && global.flags & GlobalState::ABSOLUTE == 0 {
                    // Dead stripped: its object joins the patch if a live atom refers to it (below).
                    stripped.push((object_index, symbol_index, Ok(definer.index())));
                    continue;
                }
                // An absolute value is not slid, so pointers to it are
                // not rebased; any other is an address in the image.
                let def = if global.flags & GlobalState::ABSOLUTE != 0 {
                    Def::Absolute { value: global.addr }
                } else {
                    Def::Common { addr: global.addr }
                };
                globals.insert(name, def);
                continue;
            }
            // Not a recorded global: an import, old or new.
            declared_imports.insert(name, symbol.n_desc & bald_macho_types::N_WEAK_REF != 0);
            let spelled = text(name);
            if let Some(import) = state.import(&spelled) {
                imports.names.insert(name);
                for (slot, map) in [
                    (import.stub(), &mut imports.stub),
                    (import.got, &mut imports.got),
                    (import.tlv, &mut imports.tlv),
                    (import.objc().map(|objc| objc.stub), &mut imports.objc_stub),
                ] {
                    if let Some(slot) = slot {
                        map.insert(name, slot);
                    }
                }
                import_ordinal.insert(name, DylibOrdinal::from_raw(import.ordinal()));
                if import.weak() {
                    weak_imports.insert(name);
                }
            } else if spelled.starts_with("_objc_msgSend$") && state.import("_objc_msgSend").is_some() {
                imports.names.insert(name);
                import_ordinal.insert(name, DylibOrdinal::from_raw(0));
            } else if let Some(&ordinal) = new_imports.get(&spelled) {
                imports.names.insert(name);
                import_ordinal.insert(name, DylibOrdinal::from_raw(ordinal));
                if symbol.n_desc & bald_macho_types::N_WEAK_REF != 0 {
                    weak_imports.insert(name);
                }
            } else {
                missing.push(spelled);
            }
        }
    }
    let (symbols_by_atom, keys): (Vec<Vec<Vec<usize>>>, Vec<Vec<u64>>) = {
        use rayon::prelude::*;
        (par.iter(&objects))
            .map(|object| {
                let symbols = atom_symbols(object);
                let keys = atom_keys(object, &symbols);
                (symbols, keys)
            })
            .unzip()
    };
    let mut live = live_atoms(
        par,
        &objects,
        &globals,
        &names,
        &object_names,
        &symbols_by_atom,
        &keys,
        &dropped,
        &|name| {
            global_of(name).is_some_and(|global| global.addr != 0)
                || std::str::from_utf8(names.get(name)).is_ok_and(required)
        },
        state,
        &old,
        split.dead_strip,
        split.keep_all_globals,
        visibility,
        (&weak.chosen, &weak.hidden),
    );
    // A dead-stripped definition only an atom dead stripping drops refers
    // to stays dropped, as in a full link: a Rust edit's codegen units hold
    // much dead code, whose references pulled hundreds of objects that the
    // patch then placed nothing of.
    let referenced = if split.dead_strip && !stripped.is_empty() {
        bald_macho_incr_live::live_references(&objects, &live)
    } else {
        Vec::new()
    };
    for (object, symbol, definer) in stripped {
        match definer {
            _ if split.dead_strip && !referenced[object].contains(&(symbol as u32)) => {}
            Ok(definer) => pull.push(definer),
            Err(name) => lost.push(name.to_owned()),
        }
    }
    if !(pull.is_empty() && missing.is_empty() && lost.is_empty()) {
        pull.sort_unstable();
        pull.dedup();
        missing.sort_unstable();
        missing.dedup();
        lost.sort_unstable();
        lost.dedup();
        return Err(Refusal::More { pull, imports: missing, lost });
    }
    // A defined name loaded through the GOT needs the slot the image has.
    // The slot holds the recorded address, which the name keeps or a thunk
    // stands for (below); a slot whose name has no live record holds an
    // address the patch does not know.
    for name in globals.keys() {
        if let Some(&slot) = local_got.get(&name) {
            if !global_of(name).is_some_and(|global| global.addr != 0) {
                return fail(format!("the GOT entry for {} holds an address the image no longer records", text(name)));
            }
            imports.local_got.insert(name, slot);
        }
        // A weak thread variable defined here is reached through the
        // `__thread_ptrs` cell dyld binds by name to whichever copy it
        // coalesces to. Others are addressed directly: their cell is a
        // rebase to where the descriptor was.
        if global_of(name).is_some_and(|global| global.flags & GlobalState::WEAK != 0)
            && let Some(slot) = state.import(&text(name)).and_then(|import| import.tlv)
        {
            imports.tlv.insert(name, slot);
        }
    }
    // A patch keeps what the image kept; a fresh link would strip what is
    // no longer reached, and with it exports and binds others can see.
    let (mut lost_imports, mut unreached) = (Vec::new(), FxHashSet::default());
    if split.dead_strip {
        let (exported, unexported) = (
            visibility.0.map(bald_symbol_pattern::bytes::PatternSet::new),
            visibility.1.map(bald_symbol_pattern::bytes::PatternSet::new),
        );
        // A list names a hidden definition too, but does not export it, nor
        // so keep it.
        let root = |name: &[u8], global: Option<usize>| {
            std::str::from_utf8(name).is_ok_and(required)
                && !(global.is_some_and(|global| state.global_at(global).flags & GlobalState::PRIVATE != 0)
                    && exported.as_ref().is_some_and(|patterns| patterns.matches(name)))
        };
        let fresh = live_atoms(
            par,
            &objects,
            &globals,
            &names,
            &object_names,
            &symbols_by_atom,
            &keys,
            &dropped,
            &|name| {
                let global = global_index(name);
                global.is_some_and(live_used) || root(names.get(name), global)
            },
            state,
            &old.unrecorded(),
            true,
            split.keep_all_globals,
            visibility,
            (&weak.chosen, &weak.hidden),
        );
        // Exporting keeps only what this image defines and shows: an import
        // or a hidden definition nothing reaches any more is still stale.
        // Only an exported list exports a weak name whose every copy is hidden.
        let shown = |index: usize| {
            let global = state.global_at(index);
            let weak = global.flags & GlobalState::WEAK != 0;
            let public = global.flags & GlobalState::PRIVATE == 0 && (exported.is_some() || !weak);
            global.definer.is_some() && (public || weak && state.weak_copy_counts(index).1 != 0)
        };
        let rooted = |name: &[u8], global: Option<usize>| {
            root(name, global)
                || ((split.keep_all_globals || exported.is_some())
                    && global.is_some_and(shown)
                    && exported.as_ref().is_none_or(|patterns| patterns.matches(name))
                    && unexported.as_ref().is_none_or(|patterns| !patterns.matches(name)))
        };
        // An executable's trie leaves these out, unless a library's weak definition has one (`bald_macho_exports`).
        let hides = !split.keep_all_globals && exported.is_none() && !state.has_weak_rust_dylib_exports;
        let unseen = |name: &[u8]| hides && bald_macho_exports::is_rust_name(name);
        let replaced: Vec<usize> = old.recorded().chain(removed).copied().collect();
        let outside = bald_macho_incr_stale::Outside {
            state,
            old: &replaced,
            old_set: &old_set,
            used: &live_used,
            rooted: &rooted,
            unseen: &unseen,
            resolved: &|object, symbol| global_index(name_of(object, symbol)),
        };
        use bald_macho_incr_stale::{Stale, stale_name};
        match stale_name(&objects, &symbols_by_atom, &live, &fresh, &outside, &mut lost_imports) {
            Some(Stale::Name(name)) => {
                return fail(format!("{name} is no longer reached, and a full link strips it with -dead_strip"));
            }
            Some(Stale::Definers(pull)) => return Err(Refusal::More { pull, imports: vec![], lost: vec![] }),
            None => unreached = bald_macho_incr_stale::unreached(&objects, &live, &fresh),
        }
    }
    // Each object keeps the frames of its live functions, as the full link
    // keeps them; its pruned `__eh_frame` is then live if anything is left.
    bald_macho_eh_prune::prune_eh_frame(par, &mut objects, |atom| live[atom.object().index()][atom.section().index()]);
    for (object, flags) in objects.iter().zip(&mut live) {
        for (atom, section) in object.sections.iter().enumerate() {
            if section.is_section(bald_macho_types::SectionKind::EhFrame) {
                flags[atom] = !object.section_bytes(section).is_empty();
            }
        }
    }
    // Nor does a weak copy that lost bring in what it refers to.
    if split.dead_strip || !dropped.is_empty() {
        bald_macho_incr_import_strength::retain_live(&mut imports, &objects, &names, &object_names, &live, required);
        weak_imports.retain(|name| imports.names.contains(name));
    }
    let mut out_secs: Vec<OutSec> = (0..state.section_count())
        .map(|index| {
            let section = state.section(index);
            OutSec {
                zerofill: bald_macho_types::is_zerofill_type(section.flags),
                segname: section.segname,
                sectname: section.sectname,
                flags: section.flags,
                align_pow2: section.align_pow2,
                extent: section.size.into(),
                addr: section.addr,
                offset: section.offset as u32,
                reserved1: 0,
                reserved2: 0,
                parts: Vec::new(),
            }
        })
        .collect();
    let mut alignments_changed = false;
    let mut cursors: Vec<u64> = (0..state.section_count()).map(|i| state.section(i).cursor).collect();
    let mut placements = MachoPlacements::new(objects.iter().map(|object| object.sections.len()));
    let mut placed = Vec::new();
    let mut old_ranges = Vec::new();
    let mut literals: FxHashMap<usize, FxHashMap<Vec<u8>, u64>> = FxHashMap::default();
    let mut old_atoms: Vec<Vec<AtomState>> = old
        .previous()
        .chain(removed.iter().copied().map(Some))
        .map(|owner| owner.map(|index| state.atoms(index).collect()).unwrap_or_default())
        .collect();
    if !keep_image_info(&mut objects, &old_atoms, &out_secs, old_bytes) {
        return fail("a changed object may change the merged Objective-C image info");
    }
    if !bald_macho_incr_live::placement::attributes_preserved(&objects, &live, &old_atoms, &out_secs, state, &old_all) {
        return fail("the changed objects change section attributes");
    }
    extend_tails(&objects, &keys, &live, &out_secs, state, &mut old_atoms, &mut cursors);
    for atoms in &old_atoms {
        old_ranges.extend(atoms.iter().map(|atom| (atom.addr, atom.addr + atom.slot)));
    }
    let mut gone = Gone::new(&old_atoms, objects.len());
    let anchors = anchor_atoms(
        &objects,
        &symbols_by_atom,
        &|object, symbol| global_index(name_of(object, symbol)),
        &live,
        &old_all,
        &mut gone,
        state,
        &out_secs,
    );
    for (object_index, object) in objects.iter().enumerate() {
        let by_atom = &symbols_by_atom[object_index];
        // Atoms keyed by contents may share a key: each has a list.
        let mut by_key: FxHashMap<u64, Vec<usize>> = FxHashMap::default();
        for (index, atom) in old_atoms[object_index].iter().enumerate() {
            by_key.entry(atom.key).or_default().push(index);
        }
        let claims = claim_old_selves(
            ClaimInputs {
                object,
                object_index,
                out_secs: &out_secs,
                live: &live[object_index],
                keys: &keys[object_index],
                anchors: &anchors,
                by_key: &by_key,
                old_bytes,
            },
            &mut gone,
        );
        // The object's other old slots, by section and size: freed, they
        // take its atoms that found no old self, but for those a name
        // others reach or a shared literal pinned.
        let mut free: FxHashMap<u32, Vec<(u64, usize)>> = FxHashMap::default();
        for (index, old_atom) in old_atoms[object_index].iter().enumerate() {
            if !gone.taken()[object_index][index] && !old_atom.pinned {
                free.entry(old_atom.out_sec).or_default().push((old_atom.slot, index));
            }
        }
        for slots in free.values_mut() {
            slots.sort_unstable();
        }
        for (atom_index, atom) in object.sections.iter().enumerate() {
            if !live[object_index][atom_index] || skipped(atom) {
                continue;
            }
            let Some(out) = (out_secs.iter())
                .position(|section| section.segname == atom.segname && section.sectname == atom.sectname)
            else {
                return fail(format!("{} needs a new section {},{}", object.name, atom.segname, atom.sectname));
            };
            // Section types determine file backing and loader interpretation.
            if !atom.compatible_type(out_secs[out].flags) {
                return fail(format!("{} changes section type", object.name));
            }
            alignments_changed |= raise_alignment(atom, &mut out_secs[out])?;
            // Elsewhere an atom may only go back where it was: those sections
            // keep no room, and the runtime reads some of them as arrays.
            let room = bald_macho_core::section_policy(&atom.segname, &atom.sectname, atom.flags).can_place();
            let symbols = &by_atom[atom_index];
            let key = keys[object_index][atom_index];
            let size = atom.size;
            // New frames take slack while compact unwind can still name them.
            let need = bald_macho_incr_live::placement::patch_slot(atom, &out_secs[out], object.cputype);
            let pinned = defines_external(object, symbols)
                || (!local_got.is_empty()
                    && (symbols.iter()).any(|&index| local_got.contains_key(&name_of(object_index, index))));
            // Its old place, if it fits there, else room past the cursor. A
            // pinned literal may hold another object's folded copy: it is
            // reused only unchanged, and else left as it is.
            let is_literal = literal(atom.flags);
            // Its old self, else a removed object's atom of its key, else
            // the smallest free old slot it fits: its object's, else a
            // removed object's.
            let reuse = claims[atom_index].or_else(|| {
                if !room || is_literal {
                    return None;
                }
                let fits = |addr: u64| atom.alignment_padding(addr) == 0;
                gone.same((out as u32, key, size), fits)
                    .or_else(|| {
                        let slots = free.get_mut(&(out as u32))?;
                        let first = slots.partition_point(|&(slot, _)| slot < size);
                        let found = (first..slots.len()).find(|&at| {
                            let index = slots[at].1;
                            !gone.taken()[object_index][index] && fits(old_atoms[object_index][index].addr)
                        })?;
                        let (_, index) = slots.remove(found);
                        gone.mark_taken(object_index, index);
                        Some((object_index, index))
                    })
                    .or_else(|| gone.smallest((out as u32, size), fits))
            });
            // A new literal shares an identical one the image holds, as the
            // full link merges them.
            let shared = if reuse.is_none() && is_literal {
                literals
                    .entry(out)
                    .or_insert_with(|| literal_index(&out_secs[out], state.section(out).cursor, old_bytes))
                    .get(object.section_bytes(atom))
                    .copied()
                    .filter(|&addr| atom.alignment_padding(addr) == 0)
            } else {
                None
            };
            let addr = match reuse {
                Some((changed, index)) => {
                    gone.mark_taken(changed, index);
                    old_atoms[changed][index].addr
                }
                None if shared.is_some() => shared.unwrap_or_default(),
                None if !room => {
                    return fail(format!("{} changes {},{}", object.name, atom.segname, atom.sectname));
                }
                None => {
                    let section = &out_secs[out];
                    let start = section.addr + cursors[out];
                    let addr =
                        start.checked_add(atom.alignment_padding(start)).ok_or("aligned atom address exceeds u64")?;
                    // (A malformed size can reach past the address space.)
                    let end = section.addr + section.extent.allocated();
                    if addr.checked_add(need).is_none_or(|need_end| need_end > end) {
                        return Err(Refusal::Fail(bald_relink_reason::Decline::new(
                            bald_relink_reason::Kind::Capacity,
                            format!("{},{} has no room left", section.segname, section.sectname),
                        )));
                    }
                    cursors[out] = addr + need - section.addr;
                    if is_literal && let Some(index) = literals.get_mut(&out) {
                        index.insert(object.section_bytes(atom).to_vec(), addr);
                    }
                    addr
                }
            };
            let section = &out_secs[out];
            let placement =
                Placement { out_sec: OutputSectionId::from_usize_unchecked(out), offset: addr - section.addr };
            placements.set(AtomId::from_indices_unchecked(object_index, atom_index), Some(placement));
            // Runtime fixup collection uses the output parts to distinguish
            // owners of coalesced bytes. Plain byte-only atoms need no rows.
            if !atom.relocs.is_empty() {
                out_secs[out].parts.push((AtomId::from_indices_unchecked(object_index, atom_index), placement.offset));
            }
            let slot = reuse.map_or(need, |(changed, index)| old_atoms[changed][index].slot);
            // A personality routine finds each exception table through the
            // unwind information, and code has room after it: one that shrank
            // may leave a gap. The runtime walks other sections whole, and
            // Objective-C registers the selector each reference holds.
            if slot != size
                && atom.sectname != "__gcc_except_tab"
                && atom.flags & bald_macho_types::S_ATTR_PURE_INSTRUCTIONS == 0
                && bald_macho_core::section_policy(&atom.segname, &atom.sectname, atom.flags)
                    != bald_macho_types::SectionPolicy::Expandable
            {
                return fail("a custom section would contain an internal gap");
            }
            placed.push((
                object_index,
                atom_index,
                AtomState {
                    key,
                    addr,
                    size,
                    slot,
                    out_sec: out as u32,
                    section_attrs: atom.flags & !bald_macho_types::SECTION_TYPE,
                    pinned,
                    // The copy folded into its old self still lands here.
                    shared: reuse.is_some_and(|(changed, index)| old_atoms[changed][index].shared),
                    end_label: bald_macho_incr_symtab_stale::has_end_label(object, atom_index, symbols),
                },
            ));
        }
    }
    for (i, section) in out_secs.iter_mut().enumerate() {
        // No atom lands in `__unwind_info` or a `-sectcreate` section: the
        // extent keeps their sizes (the unwind rewrite publishes the table's).
        if bald_macho_core::section_policy(&section.segname, &section.sectname, section.flags).exact() {
            bald_macho_incr_live::placement::update_exact_extent(
                &mut section.extent,
                state.section(i).cursor,
                cursors[i],
                &mut alignments_changed,
            )?;
        }
        section.parts.sort_unstable_by_key(|(_, offset)| *offset);
    }
    if bald_macho_incr_live::placement::frees_fixed_entry(&old_atoms, gone.taken(), &out_secs) {
        return fail("a changed object drops an entry of a section that keeps no room");
    }
    if bald_macho_incr_retention::order::reordered(
        state,
        placed.iter().map(|(object, _, atom)| (*object, atom.out_sec, atom.addr)),
        |object, section, addr| old_atoms[object].iter().any(|atom| atom.out_sec == section && atom.addr == addr),
    ) {
        return fail("a changed object's initializers, terminators or +load methods would run in another order");
    }
    // Retained source users and synthetic tables keep public addresses.
    // A moved function normally leaves an entry jump, unless PC captures
    // or displaced references require its physical body instead, or data
    // before it is read through its address.
    let interior = bald_macho_incr_refs::displaced(&objects, &object_names, |oi, si| {
        placements.get(AtomId::from_indices_unchecked(oi, si)).is_some()
    });
    for &name in &interior {
        if let Some(global) = global_of(name)
            && global.flags & GlobalState::THUNK != 0
            && !matches!(globals.get(&name), Some(Def::Section { .. }))
        {
            return fail(format!("{} gains a displaced reference to its entry thunk", global.name));
        }
    }
    let mut thunks = Vec::new();
    // Where in their code the thunked names are, and where other names that
    // must keep their address are defined.
    let (mut entries, mut fixed) = (FxHashMap::default(), Vec::new());
    // What the patch now places, by address: a jump left at a moved name's
    // old address must not land on it (an atom of several names re-placed
    // over its old self moves the later ones within it).
    let mut now_placed: Option<Vec<(u64, u64)>> = None;
    let mut body_users = FxHashSet::default();
    let mut implicit = vec![None; objects.len()];
    for (name, &def) in globals.iter() {
        let Def::Section { obj, sect, value } = def else {
            continue;
        };
        let Some(index) = global_index(name) else {
            continue;
        };
        let global = state.global_at(index);
        let exported_weak = split.weak_exports && weak.chosen.contains(&name) && !weak.hidden.contains(&name);
        let held = used(index) || local_got.contains_key(&name) || exported_weak || linker_held(global.name);
        let addr = bald_macho_reloc_target::final_addr(&out_secs, &placements, &objects, def);
        // A name dead stripping dropped had no live reference to keep.
        if !held || addr == global.addr || global.addr == 0 {
            if held && global.addr != 0 {
                fixed.push((obj, sect, value));
            }
            continue;
        }
        let body_address = global.flags & GlobalState::INTERIOR != 0
            || interior.contains(&name)
            || data_before(&objects[obj.index()], sect.index(), value, arch)
            || *implicit[obj.index()]
                .get_or_insert_with(|| implicit_addresses(&objects[obj.index()], obj, &placements, &out_secs));
        if body_address {
            if used(index) {
                body_users.insert(index);
                continue;
            }
            if !exported_weak {
                fixed.push((obj, sect, value));
                continue;
            }
            return fail(format!("{} has a displaced address held by image metadata", global.name));
        }
        let runs = |section: usize| {
            (out_secs.get(section)).is_some_and(|out| out.flags & bald_macho_types::S_ATTR_PURE_INSTRUCTIONS != 0)
        };
        let code = placements.get(AtomId::new(obj, sect)).is_some_and(|placement| runs(placement.out_sec.index()));
        let room = if global.flags & GlobalState::THUNK != 0 {
            THUNK_SIZE
        } else {
            // A linker-made definition has no atom to make room in, and one
            // that was data, which others read, cannot hold a branch.
            (global.definer.into_iter())
                .flat_map(|definer| state.atoms(definer.index()))
                .find(|atom| atom.addr <= global.addr && global.addr < atom.addr + atom.slot)
                .filter(|atom| runs(atom.out_sec as usize))
                .map_or(0, |atom| atom.addr + atom.slot - global.addr)
        };
        if !code || room < THUNK_SIZE {
            return fail(format!("{}, which other objects use, would move", global.name));
        }
        let ranges = now_placed.get_or_insert_with(|| {
            // An arm64 branch island can occupy the tail of the new
            // caller's slot. A public entry jump cannot share those bytes.
            let mut ranges: Vec<_> = placed
                .iter()
                .map(|(_, _, atom)| {
                    let occupied = if arch == bald_macho_core::Arch::Arm64 { atom.slot } else { atom.size };
                    (atom.addr, atom.addr + occupied)
                })
                .collect();
            ranges.sort_unstable();
            ranges
        });
        let before = ranges.partition_point(|&(start, _)| start < global.addr + THUNK_SIZE);
        if before.checked_sub(1).is_some_and(|last| ranges[last].1 > global.addr) {
            return fail(format!("{} moves within code the patch places where its jump would go", global.name));
        }
        // Pointers held elsewhere keep the old address: it must be as aligned
        // as a full link makes the new body's start. That is its section's
        // alignment cut to the start's own, as the body may sit at an offset
        // within it; its bytes, at `addr`, keep the whole modulus.
        let body = &objects[obj.index()].sections[sect.index()];
        let align = 1u64 << body.align_pow2.min(body.addr.trailing_zeros()).min(12);
        if !global.addr.is_multiple_of(align) {
            return fail(format!("{} moves and its old address no longer meets its alignment", global.name));
        }
        thunks.push(Thunk { name, at: global.addr, target: addr });
        if entries.insert((obj, sect, value), (global.addr, addr)).is_some_and(|(at, _)| at != global.addr) {
            return fail(format!("{} and another name of its code would have different addresses", global.name));
        }
    }
    if !body_users.is_empty() {
        let pull = bald_macho_incr_refs::consumers(state, &old_set, &body_users);
        if pull.is_empty() {
            return fail("a moved body's consumers are absent from the reference ledger");
        }
        return Err(Refusal::More { pull, imports: Vec::new(), lost: Vec::new() });
    }
    // A function's other names have its address: the entry jump's.
    if fixed.iter().any(|place| entries.contains_key(place)) {
        return fail("a moved function has another name, which must keep its own address");
    }
    if !entries.is_empty() {
        let thunked: FxHashSet<NameId> = thunks.iter().map(|thunk| thunk.name).collect();
        for (name, &def) in globals.iter() {
            let Def::Section { obj, sect, value } = def else {
                continue;
            };
            let Some(&(at, target)) = entries.get(&(obj, sect, value)) else {
                continue;
            };
            if interior.contains(&name) {
                return fail("a moved function has another name, with a displaced reference");
            }
            if !thunked.contains(&name) {
                thunks.push(Thunk { name, at, target });
            }
        }
    }
    // Functions closer than a thunk apart cannot both keep theirs.
    thunks.sort_unstable_by_key(|thunk| thunk.at);
    if (thunks.windows(2)).any(|pair| pair[0].target != pair[1].target && pair[0].at + THUNK_SIZE > pair[1].at) {
        return fail("two moved functions are too close for their thunks");
    }
    Ok(Mini {
        unreached,
        lost_imports,
        dead_strip: split.dead_strip,
        arch,
        objects,
        old,
        removed: removed.to_vec(),
        names,
        recorded: resolved,
        object_names,
        globals,
        imports,
        import_ordinal,
        weak_imports,
        declared_imports,
        weak_defs: weak.chosen,
        hidden_weak: weak.hidden,
        thunks,
        interior,
        placements,
        out_secs,
        alignments_changed,
        placed,
        old_ranges,
        cursors,
    })
}
