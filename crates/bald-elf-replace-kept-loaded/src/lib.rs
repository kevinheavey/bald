//! Which inputs a link loads when asked (between `--start-lib` and
//! `--end-lib`, or thin archives' members) a full link would still load
//! after an edit.
//!
//! An edit that no longer asks for a name may leave the input that defines
//! it unloaded by a full link, which a patch cannot follow. But an input
//! stays loaded while anything that stays loaded still asks for one of its
//! names: Firedancer links its objects so, every one of them calls
//! `fd_log`'s functions, and removing one such call was refused.
//!
//! What is proven here is at most what a full link loads: an input counts
//! as loaded only through a name nothing else defines, that no shared
//! library may define instead, asked for by one that counts as loaded.
use bald_input_cache_format::EntryView;
use bald_input_types::GsymMeta;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// What a definition is in a cache's records: a definition (bit 20), or a
/// tentative one (bit 8), which loads an input as any other does.
const DEFINES: u32 = 1 << 20 | GsymMeta::REPLACE_FULL_LINK;
/// What a strong reference is not: a definition, or weak (bit 19).
const NOT_ASKED: u32 = DEFINES | 1 << 19;

/// A changed input: its strong references and definitions now, and what it
/// defined in the image, where the link's own record may be older.
pub struct Edited {
    pub asks: Vec<Key>,
    pub defines: Vec<Key>,
    pub defined: Vec<Key>,
}

/// How each recorded input asks now: a changed one as it is (`current`, by
/// stable key), one a patch placed as the patches recorded it, the rest as
/// the link recorded them; and the stable key of a path.
pub type Now<'n> =
    (&'n FxHashMap<&'n str, Edited>, &'n dyn Fn(&str) -> Option<Vec<Key>>, &'n (dyn Fn(&str) -> String + Sync));

/// Fail if a name the edit asks for no longer (`dropped`) is defined by a
/// recorded input loaded when asked (`lazy`) that a full link may no
/// longer load: none that stays loaded asks for one of its names. `others`
/// tells which of some names a shared library may define, or an input that
/// the link did not load.
pub fn dropped(
    par: &bald_par::Par,
    recorded: &[(&[u8], &EntryView<'_>)],
    dropped: &FxHashSet<Key>,
    lazy: &(dyn Fn(&[u8]) -> bool + Sync),
    (current, patched, stable): Now<'_>,
    others: impl FnOnce(&FxHashSet<Key>) -> Result<FxHashSet<Key>, String>,
) -> Result<(), String> {
    let keys = |entry: &EntryView<'_>, wanted: fn(u32) -> bool| -> Vec<Key> {
        entry.meta().iter().filter(|m| wanted(m.flags)).map(|m| (m.len, m.h, m.c)).collect()
    };
    let drops = |path: &[u8], entry: &EntryView<'_>| {
        let edited = || current.get(stable(std::str::from_utf8(path).ok()?).as_str());
        entry.meta().iter().any(|m| m.flags & DEFINES != 0 && dropped.contains(&(m.len, m.h, m.c)))
            || edited().is_some_and(|edited| edited.defined.iter().any(|name| dropped.contains(name)))
    };
    if dropped.is_empty() || !par.iter(recorded).any(|&(path, entry)| lazy(path) && drops(path, entry)) {
        return Ok(());
    }
    let inputs: Vec<Input<'_>> = (recorded.iter())
        .filter_map(|&(path, entry)| {
            let key = std::str::from_utf8(path).ok()?;
            let stable_key = stable(key);
            let (asks, defines) = match current.get(stable_key.as_str()) {
                Some(now) => (now.asks.clone(), now.defines.clone()),
                None => (
                    patched(&stable_key).unwrap_or_else(|| keys(entry, |flags| flags & NOT_ASKED == 0)),
                    keys(entry, |flags| flags & DEFINES != 0),
                ),
            };
            // (A regular archive's member and a lazy input can keep only each other.)
            Some(Input { key, lazy: path.ends_with(b")") || lazy(path), defines, asks })
        })
        .collect();
    let loaded_when_asked = inputs.iter().filter(|input| input.lazy).flat_map(|input| &input.defines);
    let offered: FxHashSet<Key> = loaded_when_asked.copied().collect();
    let asked = inputs.iter().flat_map(|input| &input.asks).filter(|name| offered.contains(name));
    let kept = kept(&inputs, &others(&asked.copied().collect())?);
    let gone = |&(path, entry): &(&[u8], &EntryView<'_>)| {
        lazy(path) && drops(path, entry) && std::str::from_utf8(path).is_ok_and(|key| !kept.contains(key))
    };
    if recorded.iter().any(gone) {
        return Err("the edit no longer asks for a name that may have had an input loaded".into());
    }
    Ok(())
}

/// A name as the cache keeps it: its length and two hashes.
pub type Key = (u32, u64, u64);

/// A loaded input as the link recorded it, with what it asks for now.
pub struct Input<'a> {
    pub key: &'a str,
    /// Loaded only when asked: the inputs whose loading is in question.
    pub lazy: bool,
    pub defines: Vec<Key>,
    /// Its strong references: weak ones load nothing.
    pub asks: Vec<Key>,
}

/// The lazy inputs among `inputs` that a full link still loads: every
/// other input is loaded, and each loaded one's requests load the one
/// input that alone defines what it asks for, unless a shared library may,
/// or an input that the link did not load (`others`).
pub fn kept<'a>(inputs: &[Input<'a>], others: &FxHashSet<Key>) -> FxHashSet<&'a str> {
    let mut definers: FxHashMap<Key, Vec<usize>> = FxHashMap::default();
    for (at, input) in inputs.iter().enumerate() {
        for &name in &input.defines {
            definers.entry(name).or_default().push(at);
        }
    }
    let mut loaded: Vec<bool> = inputs.iter().map(|input| !input.lazy).collect();
    let mut pending: Vec<usize> = (0..inputs.len()).filter(|&at| loaded[at]).collect();
    while let Some(at) = pending.pop() {
        for name in inputs[at].asks.iter().filter(|name| !others.contains(name)) {
            if let Some(&[only]) = definers.get(name).map(Vec::as_slice)
                && !loaded[only]
            {
                loaded[only] = true;
                pending.push(only);
            }
        }
    }
    inputs.iter().zip(loaded).filter(|(input, loaded)| input.lazy && *loaded).map(|(input, _)| input.key).collect()
}

#[cfg(test)]
mod tests {
    use super::{Input, Key, kept};
    use rustc_hash::FxHashSet;

    fn name(n: u64) -> Key {
        (1, n, n)
    }

    fn input<'a>(key: &'a str, lazy: bool, defines: &[u64], asks: &[u64]) -> Input<'a> {
        Input {
            key,
            lazy,
            defines: defines.iter().map(|&n| name(n)).collect(),
            asks: asks.iter().map(|&n| name(n)).collect(),
        }
    }

    #[test]
    fn a_chain_from_an_eager_input_keeps_what_it_reaches() {
        let inputs = [
            input("main.o", false, &[1], &[2]),
            input("a.o", true, &[2], &[3]),
            input("b.o", true, &[3], &[]),
            input("unasked.o", true, &[4], &[5]),
            input("asked_by_unasked.o", true, &[5], &[]),
        ];
        let kept = kept(&inputs, &FxHashSet::default());
        assert_eq!(kept, ["a.o", "b.o"].into_iter().collect());
    }

    #[test]
    fn a_name_defined_twice_or_imported_proves_nothing() {
        let inputs = [
            input("main.o", false, &[], &[1, 2]),
            input("one.o", true, &[1], &[]),
            input("other.o", true, &[1], &[]),
            input("libc_too.o", true, &[2], &[]),
        ];
        assert!(kept(&inputs, &[name(2)].into_iter().collect()).is_empty());
    }

    #[test]
    fn an_input_asking_for_its_own_name_does_not_keep_itself() {
        let inputs = [input("main.o", false, &[], &[]), input("self.o", true, &[1], &[1])];
        assert!(kept(&inputs, &FxHashSet::default()).is_empty());
    }
}
