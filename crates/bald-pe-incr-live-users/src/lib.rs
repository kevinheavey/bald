//! Enumerate only a requested binding's current users, retiring old edges
//! after a module has been replayed. No input read is needed for unrelated names.
pub mod source;
use bald_pe_incr_dependencies::Users;
use bald_pe_incr_state::state::{PATCHED, State};

/// The names the image defines in `ranges` (sorted, disjoint RVA ranges):
/// the full link's and those patches added, with their
/// place, which `rva_of` tells.
pub fn defined_in(
    par: &bald_par::Par,
    state: &State<'_>,
    ranges: &[(u64, u64)],
    rva_of: impl Fn(u128) -> Option<u64> + Sync,
) -> Vec<(u128, u64)> {
    use rayon::prelude::*;
    if ranges.is_empty() {
        return Vec::new();
    }
    let inside = |rva: u64| {
        let at = ranges.partition_point(|range| range.0 <= rva);
        at.checked_sub(1).is_some_and(|at| rva < ranges[at].1)
    };
    let found = |key: u128| rva_of(key).filter(|&rva| inside(rva)).map(|rva| (key, rva));
    let mut names: Vec<_> = par.into_iter(0..state.names.len()).filter_map(|at| found(state.names.at(at).0)).collect();
    names.extend(
        state.added.to_vec().iter().filter(|b| state.names.search(b.key).is_err()).filter_map(|b| found(b.key)),
    );
    names
}

struct View<'a> {
    inline: &'a [(u32, u32)],
    objects: &'a [u32],
    overflow: &'a [u8],
    current: &'a [(u128, u32)],
    count: usize,
}
impl View<'_> {
    fn lookup(&self, key: u128, snapshot: Option<u32>) -> Option<Users> {
        let first = self.current.partition_point(|row| row.0 < key);
        let end = first + self.current[first..].partition_point(|row| row.0 == key);
        let mut objects: Vec<_> = self.current[first..end].iter().map(|row| row.1).collect();
        let mut rooted = false;
        if let Some(name) = snapshot {
            let saved = match self.inline.binary_search_by_key(&name, |row| row.0) {
                Ok(at) => {
                    let start = self.inline[at].1 as usize;
                    let end = self.inline.get(at + 1).map_or(self.objects.len(), |row| row.1 as usize);
                    Users { rooted: false, objects: self.objects.get(start..end)?.to_vec() }
                }
                Err(_) => bald_pe_incr_dependencies::users(self.overflow, name, self.count)?,
            };
            rooted = saved.rooted;
            objects.extend(
                saved.objects.into_iter().filter(|&object| self.current.binary_search(&(PATCHED, object)).is_err()),
            );
        }
        if objects.iter().any(|&object| object as usize >= self.count) {
            return None;
        }
        objects.sort_unstable();
        objects.dedup();
        Some(Users { rooted, objects })
    }

    /// `lookup`'s answer about one object: whether it is among the users,
    /// without gathering and sorting them all.
    fn contains(&self, key: u128, snapshot: Option<u32>, object: u32) -> Option<bool> {
        let first = self.current.partition_point(|row| row.0 < key);
        let end = first + self.current[first..].partition_point(|row| row.0 == key);
        let current = &self.current[first..end];
        let count = self.count;
        if current.iter().any(|row| row.1 as usize >= count) {
            return None;
        }
        let mut found = current.iter().any(|row| row.1 == object);
        if let Some(name) = snapshot {
            let overflow;
            let saved: &[u32] = match self.inline.binary_search_by_key(&name, |row| row.0) {
                Ok(at) => {
                    let start = self.inline[at].1 as usize;
                    let end = self.inline.get(at + 1).map_or(self.objects.len(), |row| row.1 as usize);
                    self.objects.get(start..end)?
                }
                Err(_) => {
                    overflow = bald_pe_incr_dependencies::users(self.overflow, name, count)?;
                    &overflow.objects
                }
            };
            let live = |object: u32| self.current.binary_search(&(PATCHED, object)).is_err();
            if saved.iter().any(|&saved| saved as usize >= count && live(saved)) {
                return None;
            }
            found |= saved.contains(&object) && live(object);
        }
        Some(found)
    }
}

/// A missing old owner group cannot prove that a binding has no callers.
/// Rooted users remain explicit; callers must implement their root semantics.
pub fn users(state: &State, key: u128) -> Option<Users> {
    if let Some(objects) = numeric(state, key) {
        return Some(Users { rooted: true, objects: objects.to_vec() });
    }
    let (view, snapshot) = view(state, key)?;
    view.lookup(key, snapshot)
}

/// Whether `object` is among `users(state, key)`, as cheaply as a patch of
/// many objects needs to ask it of each name they refer to.
pub fn uses(state: &State, key: u128, object: u32) -> Option<bool> {
    if let Some(objects) = numeric(state, key) {
        return Some(objects.contains(&object));
    }
    let (view, snapshot) = view(state, key)?;
    view.contains(key, snapshot, object)
}

fn numeric<'a>(state: &'a State<'_>, key: u128) -> Option<&'a [u32]> {
    let map = state.roots.as_ref().and_then(|roots| roots.numeric_users.as_ref())?;
    map.get(&key).map(Vec::as_slice)
}

fn view<'a>(state: &'a State<'_>, key: u128) -> Option<(View<'a>, Option<u32>)> {
    if key == PATCHED {
        return None;
    }
    let at = state.names.search(key).ok();
    if at.is_none() && !state.added.contains(key) {
        return None;
    }
    let snapshot = match at.filter(|&at| state.used.get(at / 64).is_none_or(|word| word >> (at % 64) & 1 != 0)) {
        Some(at) => Some(u32::try_from(at).ok()?),
        None => None,
    };
    let view = View {
        inline: &state.referencers,
        objects: &state.referencer_objects,
        overflow: &state.overflow_users,
        current: &state.referenced,
        count: state.objects.len(),
    };
    Some((view, snapshot))
}

#[cfg(test)]
mod tests;
