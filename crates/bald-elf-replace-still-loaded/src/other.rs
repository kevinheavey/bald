//! What the link loads for a name that an object loses.
use crate::archives;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_old::stable;
use bald_input_name::name_confirm;
use rustc_hash::{FxHashMap, FxHashSet};

/// Those of `names` (hashes) that members define that are not `loaded` (stable keys), and no member that is. The link
/// loads such a member for a name that is asked for and not defined any more. `None` if that is not all that such names
/// can do: another kind of input defines one, or may.
pub fn loads(
    par: &bald_par::Par,
    shelf: &Shelf<'_, '_, '_>,
    names: &FxHashSet<u64>,
    loaded: &FxHashSet<String>,
) -> Result<Option<FxHashSet<Vec<u8>>>, String> {
    let bits = names.iter().fold(0u64, |bits, hash| bits | 1 << (hash % 64));
    let sought = |name: &[u8]| {
        let hash = name_confirm(shelf.keys, name);
        (bits >> (hash % 64) & 1 != 0 && names.contains(&hash)).then_some(hash)
    };
    let mut held: FxHashSet<u64> = FxHashSet::default();
    let mut found: FxHashMap<Vec<u8>, u64> = FxHashMap::default();
    for path in archives(shelf) {
        let Some(data) = shelf.others.mapped(shelf.others.now(path)).1 else { return Ok(None) };
        let Some(symbols) = index(data, sought) else { return Ok(None) };
        if symbols.is_empty() {
            continue;
        }
        let Some(members) = bald_elf_archive_patch::regular_members(data) else { return Ok(None) };
        let mut same: FxHashMap<String, usize> = FxHashMap::default();
        let mut keys: FxHashMap<usize, String> = FxHashMap::default();
        for (name, body) in members {
            let key = stable(&format!("{path}({name})"));
            *same.entry(key.clone()).or_default() += 1;
            // (A member's bytes follow its header.)
            keys.insert((body.as_ptr() as usize).wrapping_sub(data.as_ptr() as usize + 60), key);
        }
        for (name, hash, at) in symbols {
            match keys.get(&at).filter(|key| same[*key] == 1) {
                Some(key) if loaded.contains(key) => {
                    held.insert(hash);
                }
                Some(_) => {
                    found.insert(name.to_vec(), hash);
                }
                None => return Ok(None),
            }
        }
    }
    for (path, data) in shelf.others.all(par)? {
        let data = data.ok_or_else(|| format!("{path} is unreadable"))?;
        if data.starts_with(b"!<arch>\n") && index(data, sought).is_none_or(|symbols| !symbols.is_empty()) {
            return Ok(None);
        }
    }
    let named = |name: &[u8]| sought(name).is_some();
    let hash = |name: &[u8]| name_confirm(shelf.keys, name);
    let other = !shelf.library_names(par, hash)?.is_disjoint(names)
        || shelf.others.script_names(par)?.iter().any(|name| named(name))
        || shelf.others.lazy_defines(par, &named)?;
    Ok((!other && !found.values().any(|hash| held.contains(hash))).then(|| found.into_keys().collect()))
}

/// The names of an archive's index that are `sought`, with their hashes and where their members are. `None` without a
/// whole index, unless the archive is empty, as the C library's `libdl.a` is.
fn index(data: &[u8], sought: impl Fn(&[u8]) -> Option<u64>) -> Option<Vec<(&[u8], u64, usize)>> {
    if bald_elf_archive_patch::regular_members(data).is_some_and(|members| members.is_empty()) {
        return Some(Vec::new());
    }
    let (count, symbols) = bald_ar::gnu_index(data)?;
    let mut read = 0;
    let symbols = symbols.inspect(|_| read += 1).filter_map(|(name, at)| Some((name, sought(name)?, at)));
    let symbols: Vec<(&[u8], u64, usize)> = symbols.collect();
    (read == count).then_some(symbols)
}
