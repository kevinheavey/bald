//! Names a patch moves between its own objects, which only they use.
use bald_coff::CoffObject;
use bald_pe_incr_model::{ObjectState, Pinned};
use bald_pe_incr_state::state::{State, name_key};
use rustc_hash::{FxHashMap, FxHashSet};

/// Hand each name in `free` (`bald_pe_incr_pull::given_up`) to the changed
/// object that now defines it. Only the patch's objects use such a name, so
/// it may take a new address: its new object places it as its own (with no
/// jump left behind), and its old object no longer accounts for it, so
/// placing that one later cannot retire the new definition. It is moved
/// (`State::moved`): a unique COMDAT may now hold its one definition. A
/// name no changed object defines, or that leaves or joins an archive
/// member, stays with its old object: placing that one retires it or
/// declines.
pub fn adopt(state: &mut State, objects: &[(usize, CoffObject<'_>)], free: bald_pe_incr_pull::Free) {
    let pins: FxHashMap<u128, Pinned> = free.iter().map(|(_, pin)| (pin.key, pin.clone())).collect();
    let definers = definers(objects, &pins);
    state.moved.extend(hand_over(&mut state.objects, definers, free).into_iter().map(|pin| (pin.key, pin)));
}

/// The pins of `free` that went to their name's object in `definers`.
fn hand_over(
    objects: &mut [ObjectState],
    mut definers: FxHashMap<u128, usize>,
    free: bald_pe_incr_pull::Free,
) -> Vec<Pinned> {
    // An archive member's names decide which members a full link pulls
    // in, and in which order: leave those to its old object.
    definers.retain(|_, new| !objects[*new].is_member());
    // An object that gave a name up does not define it: what it loses is
    // never what it takes, so all may lose theirs first.
    let mut lost: FxHashMap<usize, FxHashSet<u128>> = FxHashMap::default();
    let mut moves = Vec::new();
    for (old, pin) in free {
        if let Some(&new) = definers.get(&pin.key)
            && !objects[old].is_member()
        {
            lost.entry(old).or_default().insert(pin.key);
            moves.push((new, pin));
        }
    }
    for (old, keys) in lost {
        if let Some(detail) = &mut objects[old].detail {
            detail.pinned.retain(|p| !keys.contains(&p.key));
        }
    }
    let mut held = held(objects, &definers);
    let mut moved = Vec::new();
    for (new, pin) in moves {
        if let Some(detail) = &mut objects[new].detail
            && held.insert(pin.key)
        {
            detail.pinned.push(Pinned { thunk_room: 0, ..pin.clone() });
            moved.push(pin);
        }
    }
    moved
}

/// The names of `definers` that their object already accounts for.
pub fn held(objects: &[ObjectState], definers: &FxHashMap<u128, usize>) -> FxHashSet<u128> {
    let owners: FxHashSet<usize> = definers.values().copied().collect();
    let mut held = FxHashSet::default();
    for object in owners {
        let pinned = objects[object].detail.iter().flat_map(|detail| &detail.pinned).map(|pin| pin.key);
        held.extend(pinned.filter(|key| definers.get(key) == Some(&object)));
    }
    held
}

/// Each `given_up` name's first definer among the changed `objects`, in one
/// pass: searching the objects per name took ruff's repartitioned units
/// 1.8 s each attempt.
pub fn definers(objects: &[(usize, CoffObject<'_>)], given_up: &FxHashMap<u128, Pinned>) -> FxHashMap<u128, usize> {
    let mut definers = FxHashMap::default();
    if given_up.is_empty() {
        return definers;
    }
    for (index, object) in objects {
        for s in object.symbols.iter() {
            if s.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL && s.section_number > 0 {
                let key = name_key(object.symbol_name(&s));
                if given_up.contains_key(&key) {
                    definers.entry(key).or_insert(*index);
                }
            }
        }
    }
    definers
}

#[test]
fn names_move_as_one_at_a_time() {
    use bald_pe_incr_model::{ObjectDetail, ObjectOrigin};
    let mut state = 7u64;
    let mut below = move |limit: usize| {
        state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
        (state >> 33) as usize % limit
    };
    let mut moves = 0;
    for _ in 0..2000 {
        let pin = |key: usize, rva: usize| Pinned { key: key as u128, rva: rva as u64, thunk_room: 8 };
        // An object pins each name at most once, and defines none it gave up.
        let mut free = Vec::new();
        let definers: FxHashMap<u128, usize> =
            (0..8).filter_map(|key| Some((key, below(5))).filter(|&(_, object)| object != 4)).collect();
        let objects: Vec<_> = (0..4)
            .map(|object| {
                let origin = if below(5) == 0 { ObjectOrigin::ArchiveMember } else { ObjectOrigin::Loose };
                let pinned: Vec<_> = (0..8).filter(|_| below(3) == 0).map(|key| pin(key, 8 * object + key)).collect();
                let gave_up = |pin: &&Pinned| definers.get(&pin.key) != Some(&object);
                free.extend(pinned.iter().filter(gave_up).filter(|_| below(4) != 0).map(|pin| (object, pin.clone())));
                (origin, (below(6) != 0).then_some(pinned))
            })
            .collect();
        let make = || -> Vec<ObjectState> {
            (objects.iter())
                .map(|(origin, pinned)| ObjectState {
                    origin: *origin,
                    name: String::new(),
                    digest: [0; 16],
                    invariants: 0,
                    discarded_comdats: 0,
                    contents_comdats: 0,
                    has_directives: false,
                    private_weak: false,
                    no_pdb_module: false,
                    section_flags: Default::default(),
                    detail: pinned.clone().map(|pinned| ObjectDetail { pinned, ..Default::default() }),
                    ranges: Vec::new(),
                })
                .collect()
        };
        let (mut together, mut singly) = (make(), make());
        let moved = hand_over(&mut together, definers.clone(), free.clone());
        let mut expected = Vec::new();
        for (old, pin) in free {
            let Some(&new) = definers.get(&pin.key) else { continue };
            if singly[old].is_member() || singly[new].is_member() {
                continue;
            }
            if let Some(detail) = &mut singly[old].detail {
                detail.pinned.retain(|p| p.key != pin.key);
            }
            if let Some(detail) = &mut singly[new].detail
                && !detail.pinned.iter().any(|p| p.key == pin.key)
            {
                detail.pinned.push(Pinned { thunk_room: 0, ..pin.clone() });
                expected.push(pin);
            }
        }
        assert_eq!(moved, expected);
        let pins = |objects: Vec<ObjectState>| -> Vec<_> {
            objects.into_iter().map(|object| object.detail.map(|detail| detail.pinned)).collect()
        };
        assert_eq!(pins(together), pins(singly));
        moves += moved.len();
    }
    assert!(moves > 1000, "{moves}");
}
