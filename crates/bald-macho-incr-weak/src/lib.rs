//! Weak definitions in a patch, resolved as the full link resolved them:
//! the first strong copy, else the first weak one, in link order, or with
//! Apple's rule the first of the best ones. A copy
//! that loses is not placed, and references reach the winner. A weak name
//! stays visible unless every copy, winning or not, is hidden.
use bald_id::NonMaxU32;
use bald_macho_core::Def;
use bald_macho_incr_slots_state::weak_rank;
use bald_macho_incr_state::{Global, GlobalState, StateView};
use bald_macho_input::MachoObject;
use bald_macho_name_map::{NameMap, NameSet};
use bald_macho_names::NameId;
use rustc_hash::{FxHashMap, FxHashSet};

/// How the changed objects' weak definitions resolve.
#[derive(Default)]
pub struct WeakChoice {
    /// Each name's definition: a changed object's copy, or the address of
    /// the copy the image holds.
    pub globals: Vec<(NameId, Def)>,
    /// The names a changed object's weak copy now defines.
    pub chosen: NameSet,
    /// Those whose chosen copy is hidden, so that the symbol table makes
    /// them local as the full link did.
    pub hidden: NameSet,
    /// The copies that lose, by (object, atom): no reference reaches them.
    pub dropped: Vec<(usize, usize)>,
}

/// The weak copies of a name that the objects a patch leaves alone hold,
/// and whether the name was visible.
#[derive(Clone, Copy, Default)]
pub struct Outside {
    /// The image made the name visible: some copy of it was.
    was_visible: bool,
    /// How many unchanged objects hold a copy, and a visible one.
    pub copies: u32,
    visible: u32,
}

/// The weak copies the objects a patch replaces held, by global: how many,
/// and how many visible. The rest are the unchanged objects'.
pub struct Copies(FxHashMap<usize, (u32, u32)>);

impl Copies {
    pub fn new(state: &StateView<'_>, replaced: impl Iterator<Item = usize>) -> Self {
        let mut held: FxHashMap<usize, (u32, u32)> = FxHashMap::default();
        for index in replaced {
            for (global, hidden) in state.weak_copies(index) {
                let count = held.entry(global).or_default();
                count.0 += 1;
                count.1 += u32::from(!hidden);
            }
        }
        Self(held)
    }

    /// The copies of global `index` the unchanged objects hold.
    pub fn outside(&self, state: &StateView<'_>, index: usize) -> Outside {
        Self::subtract(state.weak_copy_counts(index), self.0.get(&index).copied().unwrap_or_default())
    }

    #[inline(always)]
    fn subtract((copies, visible): (u32, u32), (gone, gone_visible): (u32, u32)) -> Outside {
        Outside {
            was_visible: visible != 0,
            copies: copies.saturating_sub(gone),
            visible: visible.saturating_sub(gone_visible),
        }
    }

    /// A weak name the replaced objects held a copy of, and the changed
    /// ones (`held`) now do not, whose winning copy is an unchanged
    /// object's: its symbol and export are the image's, so its visibility,
    /// which only the copies elsewhere decide now, must not change.
    pub fn dropped_keep_visibility(
        &self,
        state: &StateView<'_>,
        replaced: &FxHashSet<u32>,
        held: &dyn Fn(&[u8]) -> bool,
    ) -> Result<(), String> {
        for &index in self.0.keys() {
            let global = state.global_at(index);
            let rest = self.outside(state, index);
            if global.flags & GlobalState::WEAK != 0
                && global.addr != 0
                && !global.definer.is_some_and(|definer| replaced.contains(&definer.get()))
                && rest.was_visible != (rest.visible != 0)
                && !held(global.name.as_bytes())
            {
                return Err(format!("weak {} changes visibility", global.name));
            }
        }
        Ok(())
    }
}

/// `copies` are each weak name's copies in the changed objects, by (object,
/// symbol); `strong` the names they define strongly; `old` each object's
/// recorded index, its place in link order; `replaced` the recorded
/// objects the patch replaces, changed or gone; `global_of` the image's
/// definition of a name; `outside` the copies of it the rest hold;
/// `first_weak` whether the first copy wins, however good the others are.
#[expect(clippy::too_many_arguments)]
pub fn choose_weak<'state>(
    objects: &[MachoObject<'static>],
    copies: NameMap<Vec<(usize, usize)>>,
    strong: &NameMap<Def>,
    old: &bald_macho_incr_live::ObjectMap,
    state: &StateView<'_>,
    replaced: &FxHashSet<u32>,
    global_of: &dyn Fn(NameId) -> Option<Global<'state>>,
    outside: &dyn Fn(NameId) -> Outside,
    first_weak: bool,
) -> Result<WeakChoice, String> {
    let mut choice = WeakChoice::default();
    let mut losing: FxHashSet<(usize, usize)> = FxHashSet::default();
    // Most patches never need this membership proof. When they do, index
    // each replaced object's unsorted weak-copy rows once, rather than
    // scanning all its copies again for each weak name.
    let mut previous: FxHashMap<usize, FxHashSet<&str>> = FxHashMap::default();
    let mut had_copy = |object: usize, name: &str| {
        object < state.object_count()
            && previous
                .entry(object)
                .or_insert_with(|| state.weak_copies(object).map(|(index, _)| state.global_at(index).name).collect())
                .contains(name)
    };
    for (name, mut copies) in copies {
        let rank = |&(object, symbol): &(usize, usize)| {
            if first_weak { None } else { bald_macho_weak_rank::rank(&objects[object], symbol) }
        };
        copies.sort_by_cached_key(|copy| (rank(copy), old.owner(copy.0), copy.1));
        // An added object's state index is past every recorded one, not its
        // place in link order, which decides between copies.
        if copies.len() > 1 && copies.iter().any(|&(object, _)| old.recorded_owner(object).is_none()) {
            return Err("an added object and another hold copies of a weak name".into());
        }
        let atom = |(object, symbol): (usize, usize)| (object, objects[object].sym_sect[symbol].index());
        let rest = outside(name);
        let visible = rest.visible > 0
            || (copies.iter())
                .any(|&(object, symbol)| !bald_macho_live_roots::hidden_copy(&objects[object].symbols[symbol]));
        // The archive member that supplied a name is not loaded for it if an
        // object that had none now defines it, though the member still does.
        if let Some(global) = global_of(name)
            && let Some(provider) = global.definer
            && replaced.contains(&provider.get())
            && provider.index() < state.object_count()
            && state.object_name(provider.index()).ends_with(')')
            && state.object_name(provider.index()).contains('(')
        {
            let strong = strong.get(&name).map(|def| match def {
                Def::Section { obj, .. } => old.owner(obj.index()),
                Def::Absolute { .. } | Def::Common { .. } => usize::MAX,
            });
            let owners = || copies.iter().map(|&(object, _)| old.owner(object)).chain(strong);
            if owners().any(|owner| owner == provider.index())
                && owners().any(|owner| owner != provider.index() && !had_copy(owner, global.name))
            {
                return Err(format!("{} may change its archive selection", global.name));
            }
        }
        let winner = if strong.contains_key(&name) {
            None
        } else {
            let global = global_of(name);
            // New weak copies may prevent archive extraction. A dropped
            // archive definition must be resolved again even for old copies.
            if let Some(global) = &global
                && global.definer.is_some_and(|definer| {
                    definer.index() < state.object_count() && !replaced.contains(&definer.get()) && {
                        let provider = state.object_name(definer.index());
                        provider.ends_with(')') && provider.contains('(')
                    }
                })
                && (global.addr == 0 && global.flags & GlobalState::ABSOLUTE == 0
                    || copies.iter().any(|&(object, _)| !had_copy(old.owner(object), global.name)))
            {
                return Err(format!("weak {} may change its archive selection", global.name));
            }
            elect(
                global,
                rest,
                visible,
                &copies,
                &rank,
                |d| replaced.contains(&d),
                |oi| old.owner(oi),
                |object, name| {
                    old.recorded_owner(object).is_none()
                        || (state.object_name(old.owner(object)).contains('(') && !had_copy(old.owner(object), name))
                },
                |def| choice.globals.push((name, def)),
            )?
        };
        if let Some((object, symbol)) = winner {
            let defining = &objects[object].symbols[symbol];
            choice.globals.push((
                name,
                Def::Section {
                    obj: bald_macho_ids::ObjectId::from_usize_unchecked(object),
                    sect: objects[object].sym_sect[symbol],
                    value: defining.n_value,
                },
            ));
            choice.chosen.insert(name);
            if !visible {
                choice.hidden.insert(name);
            }
        }
        losing.extend(copies.iter().copied().filter(|&copy| Some(copy) != winner));
        choice.dropped.extend(copies.into_iter().filter(|&copy| Some(copy) != winner).map(atom));
    }
    // As the full link, drop an atom only when losing copies alone name it.
    if let Some(name) = bald_macho_live_roots::other_name_in_atoms(objects, &choice.dropped, &losing) {
        return Err(format!("a losing weak copy shares its atom with {}", String::from_utf8_lossy(name)));
    }
    Ok(choice)
}

#[inline(always)]
#[expect(clippy::too_many_arguments)]
fn elect(
    global: Option<Global<'_>>,
    rest: Outside,
    visible: bool,
    copies: &[(usize, usize)],
    rank: &dyn Fn(&(usize, usize)) -> Option<u8>,
    replaced: impl Fn(u32) -> bool,
    owner: impl Fn(usize) -> usize,
    mut uncertain: impl FnMut(usize, &str) -> bool,
    retain: impl FnOnce(Def),
) -> Result<Option<(usize, usize)>, String> {
    // The best of `copies` comes first. How does it compare with the copy
    // that won, which no unchanged object has a better one than?
    let won = global.as_ref().filter(|global| global.flags & GlobalState::WEAK != 0);
    let best = copies.first().and_then(rank);
    let mut than_won = std::cmp::Ordering::Equal;
    if let (Some(best), Some(global)) = (best, won)
        && (rest.copies != 0 || !global.definer.is_some_and(|definer| replaced(definer.get())))
    {
        let Some(won) = weak_rank::get(global.flags) else {
            return Err(format!("how good the copies of weak {} are is not known", global.name));
        };
        than_won = best.cmp(&won);
    }
    Ok(match global {
        // A copy no changed object holds won, and is in the image.
        Some(global)
            if !global.definer.is_some_and(|definer| replaced(definer.get()))
                && (global.addr != 0 || global.flags & GlobalState::ABSOLUTE != 0) =>
        {
            let Some(definer) = global.definer else {
                return Err(format!("{} is weak and linker-made", global.name));
            };
            // A new earlier weak copy can replace this winner. Added
            // objects have appended state indices, not link-order ranks.
            // A previously added archive member can acquire a copy later.
            if global.flags & GlobalState::WEAK != 0
                && (than_won.is_lt()
                    || than_won.is_eq()
                        && (copies.iter().filter(|copy| rank(copy) == best))
                            .any(|&(object, _)| owner(object) < definer.index() || uncertain(object, global.name)))
            {
                return Err(format!("another copy of weak {} may win", global.name));
            }
            // Its symbol and export are the image's, which a patch
            // leaves be.
            if global.flags & GlobalState::WEAK != 0 && visible != rest.was_visible {
                return Err(format!("weak {} becomes {}", global.name, if visible { "visible" } else { "hidden" }));
            }
            let def = if global.flags & GlobalState::ABSOLUTE != 0 {
                Def::Absolute { value: global.addr }
            } else {
                Def::Common { addr: global.addr }
            };
            retain(def);
            None
        }
        // A changed object's copy won. Another changed object's
        // copy taking over may instead lose to an unchanged
        // object's copy between them in link order.
        Some(global)
            if global.addr != 0
                && rest.copies != 0
                && (than_won.is_gt()
                    || (copies.first())
                        .is_some_and(|&(object, _)| NonMaxU32::new(owner(object) as u32) != global.definer)) =>
        {
            return Err(format!("another copy of weak {} would win", global.name));
        }
        // A changed object's strong copy turned weak: an unchanged
        // object's weak copy, which lost to it, may come first in
        // link order.
        Some(global) if global.addr != 0 && rest.copies != 0 && global.flags & GlobalState::WEAK == 0 => {
            return Err(format!("{} is weak now, and an earlier weak copy may win", global.name));
        }
        // An unchanged object's strong definition wins, though nothing used
        // it and dead stripping dropped it: it is not in the image to use.
        Some(global)
            if global.addr == 0
                && global.flags & (GlobalState::WEAK | GlobalState::ABSOLUTE) == 0
                && global.definer.is_some_and(|definer| !replaced(definer.get())) =>
        {
            return Err(format!("weak {} loses to a definition the image dropped", global.name));
        }
        // Its copies were all dead in the image: an unchanged object's copy
        // may come first in link order.
        Some(global) if global.addr == 0 && rest.copies != 0 => {
            return Err(format!("another copy of weak {} may win", global.name));
        }
        _ => copies.first().copied(),
    })
}
