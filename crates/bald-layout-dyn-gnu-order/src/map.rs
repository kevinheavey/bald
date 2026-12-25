use bald_layout_types::DynsymMap;

/// Dense symbol IDs use four bytes per global instead of a hashed key/value.
/// Keep sparse global namespaces and tiny tables in the hash map.
pub fn reserve_map(map: &mut DynsymMap, entries: usize, globals: usize) {
    if entries >= 64 && globals <= entries.saturating_mul(2) {
        map.make_dense(globals);
    } else {
        map.reserve(entries);
    }
}
