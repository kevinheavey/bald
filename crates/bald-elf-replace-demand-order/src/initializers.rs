//! The place in the link of an object that gains its first initializers.
//!
//! The cache has each object's place in the full link. Nothing followed
//! that of an object without initializers since (`unchanged`): its place
//! is what a link has now if the command line names it outright, or if no
//! patch since changed what decides when it loads.
use super::Key;
use bald_elf_replace::Changed;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_old::stable;
use bald_elf_types::{SHN_UNDEF, STB_LOCAL};
use bald_input_cache_format::Loaded;
use bald_input_name::name_key;
use bald_input_types::GsymMeta;
use rustc_hash::{FxHashMap, FxHashSet};

pub fn place(
    par: &bald_par::Par,
    (loaded, shelf): (&Loaded<'_>, &Shelf<'_, '_, '_>),
    changed: &[Changed<'_>],
    eager: &FxHashMap<String, usize>,
    key: &str,
) -> Result<u64, String> {
    // rustc's units come and go, and its libraries change order.
    if key.ends_with(".rcgu.o") || key.contains(".rlib(") {
        return Err("a first initializer of a Rust object needs a full link".into());
    }
    let place = bald_elf_replace_old::order(par, loaded, key);
    let place = place.ok_or("the place in the link of an object with a first initializer is unknown")?;
    if !eager.contains_key(key) && !settled(loaded, shelf, changed, eager) {
        return Err("an edit changed what is asked of the inputs that load when asked".into());
    }
    Ok(place)
}

const DEFINED: u32 = 1 << 20 | GsymMeta::REPLACE_FULL_LINK;

/// What an object asks for, in turn, and what it defines.
type Names = (Vec<Key>, FxHashSet<Key>);

/// Whether the inputs loaded when asked load as they did in the full link:
/// no object asks otherwise than it did there for a name one of them
/// defines, or defines otherwise one that some object asks for.
fn settled(
    loaded: &Loaded<'_>,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    eager: &FxHashMap<String, usize>,
) -> bool {
    if shelf.state.is_some_and(|state| state.selected_members.is_some()) {
        return false;
    }
    let key = |name: &[u8]| name_key(shelf.keys, name);
    let mut now: FxHashMap<&str, Names> = FxHashMap::default();
    for object in shelf.state.iter().flat_map(|state| &state.objects) {
        let defines = object.names.iter().map(|name| &name.name).chain(&object.spare).map(|name| key(name));
        let asks = bald_elf_replace_demand::strong_requests(object).map(key).collect();
        now.insert(&object.key, (asks, defines.collect()));
    }
    for c in changed.iter().filter(|c| c.old.present.is_none()) {
        let globals = c.object.symbols.iter().enumerate();
        let globals = globals.filter(|(_, s)| s.binding() != STB_LOCAL && s.shndx != u32::from(SHN_UNDEF));
        let defines = globals.map(|(i, _)| key(c.object.symbol_name(i))).collect();
        now.insert(&c.key, (bald_elf_replace_demand::requests(&c.object).map(key).collect(), defines));
    }
    let (mut asked, mut provided) = (FxHashSet::default(), FxHashSet::default());
    let mut lazy: FxHashSet<Key> = FxHashSet::default();
    let mut requested: FxHashSet<Key> = now.values().flat_map(|(asks, _)| asks).copied().collect();
    for (path, entry) in &loaded.index {
        let Ok(path) = std::str::from_utf8(path).map(stable) else {
            return false;
        };
        let names = |of: fn(u32) -> bool| entry.meta().iter().filter(move |m| of(m.flags)).map(|m| (m.len, m.h, m.c));
        let defines = names(|flags| flags & DEFINED != 0);
        let asks = names(|flags| flags & (1 << 19 | DEFINED) == 0);
        requested.extend(asks.clone());
        if !eager.contains_key(&path) {
            if path.ends_with(".rcgu.o") {
                // A unit rustc stopped making asks for nothing now.
                return false;
            }
            lazy.extend(defines.clone());
        }
        let Some((asks_now, defines_now)) = now.remove(path.as_str()) else {
            continue;
        };
        let (asks, defines): Names = (asks.collect(), defines.collect());
        let (old, new): (FxHashSet<Key>, FxHashSet<Key>) =
            (asks.iter().copied().collect(), asks_now.iter().copied().collect());
        // Asked for in another order, any may load its input sooner.
        if asks.iter().filter(|key| new.contains(key)).eq(asks_now.iter().filter(|key| old.contains(key))) {
            asked.extend(old.symmetric_difference(&new));
        } else {
            asked.extend(old.union(&new));
        }
        provided.extend(defines.symmetric_difference(&defines_now));
    }
    // Objects the full link did not have.
    for (asks, defines) in now.into_values() {
        asked.extend(asks);
        provided.extend(defines);
    }
    lazy.is_disjoint(&asked) && !provided.iter().any(|name| lazy.contains(name) && requested.contains(name))
}
