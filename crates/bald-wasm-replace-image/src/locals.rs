/// Record `value` for `key`, or that `key` has no one value.
pub fn unique<K: std::hash::Hash + Eq, V: PartialEq>(map: &mut HashMap<K, Option<V>>, key: K, value: V) {
    map.entry(key).and_modify(|old| *old = old.take().filter(|old| *old == value)).or_insert(Some(value));
}

/// A function local to an input may have a namesake in any other unit.
/// Use the same identity to reserve its slot and to track its move.
pub type LocalFunctions<'s> = HashMap<(&'s str, &'s str), Option<u32>>;

#[inline(always)]
fn local_key<'s>(unit: &'s str, name: &'s str) -> (&'s str, &'s str) {
    (unit, name)
}

#[inline(always)]
pub fn record_local<'s>(locals: &mut LocalFunctions<'s>, unit: &'s str, name: &'s str, body: u32) {
    unique(locals, local_key(unit, name), body);
}

#[inline(always)]
pub fn find_local(locals: &LocalFunctions<'_>, unit: &str, name: &str) -> Option<u32> {
    locals.get(&local_key(unit, name)).copied().flatten()
}
