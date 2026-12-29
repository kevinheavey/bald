//! A newly defined name can only rebind unchanged code the image retained.
use crate::Shelf;
use bald_elf_replace_filter::Wanted;
use bald_elf_replace_inputs_tables::Kept;
use bald_elf_replace_old::stable;
use bald_input_name::name_key;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

impl Shelf<'_, '_, '_> {
    /// Those of `names` that a kept section of an unchanged object refers
    /// to (from another section, where the object defines the name), but
    /// for the objects of `skip` and `keys`: read a few objects at a time,
    /// a replaced one answering by its record for the sections kept then. `None` if one is unreadable.
    pub fn live_users(
        &self,
        par: &bald_par::Par,
        names: &FxHashSet<Vec<u8>>,
        (skip, keys, kept): (&FxHashSet<usize>, &FxHashSet<&str>, &Kept<'_>),
    ) -> Option<FxHashSet<Vec<u8>>> {
        let wanted = Wanted::new(names.iter().map(|name| (name_key(self.keys, name), name)));
        let replaced = |object: &&bald_elf_replace_state::Object| object.present.is_none();
        let records = || self.state.iter().flat_map(|state| &state.objects).filter(replaced);
        let stale: FxHashMap<&str, _> = records().map(|object| (object.key.as_str(), object)).collect();
        // Each name with the files of the objects whose records name it.
        let entries: Vec<_> = self.loaded.index.iter().collect();
        let mut users: Vec<(&Vec<u8>, &str)> = (par.iter(&entries))
            .filter_map(|&(key, entry)| {
                let key = std::str::from_utf8(key).ok()?;
                let file = key.rsplit_once('(').filter(|_| key.ends_with(')')).map_or(key, |(archive, _)| archive);
                // One that a patch laid out names what it does now. What the sections use that were kept then is told below.
                // Others can be used again.
                if let Some(object) = stale.get(stable(key).as_str()) {
                    if keys.contains(object.key.as_str()) {
                        return None;
                    }
                    let all = object.undefined.iter().chain(object.names.iter().map(|name| &name.name));
                    let rest = all.filter(|&name| !object.used.contains(name)).filter_map(|name| names.get(name));
                    return Some(rest.map(|name| (name, file)).collect());
                }
                Some(entry.meta().iter().filter_map(|m| Some((*wanted.get(m)?, file))).collect::<Vec<_>>())
            })
            .flatten_iter()
            .collect();
        // Those of them that are the link's inputs now. A changed archive
        // still holds unchanged members: every read takes in the changed
        // inputs as they are now (`objects`), and the changed objects of
        // them are `skip`.
        let files: FxHashSet<&str> = users.iter().map(|&(_, file)| file).collect();
        let changed: FxHashSet<&str> = (self.changes.files.iter()).map(|input| input.cache_path.as_str()).collect();
        let linked: FxHashSet<String> =
            self.listed(par, &|key, _| files.contains(key)).into_iter().map(|p| p.0).collect();
        let mut live = {
            users.retain(|&(_, file)| linked.contains(file) || changed.contains(file));
            par.sort_unstable(&mut users);
            users.dedup();
            let (mut live, mut read, mut most): (FxHashSet<_>, _, _) = (FxHashSet::default(), FxHashSet::default(), 4);
            loop {
                let pending = users.chunk_by(|a, b| a.0 == b.0).filter(|group| !live.contains(group[0].0));
                let files: FxHashSet<_> = pending
                    .flat_map(|group| {
                        group.iter().map(|&(_, file)| file).filter(|file| !read.contains(file)).take(most)
                    })
                    .collect();
                if files.is_empty() {
                    break;
                }
                let unchanged = files.iter().filter(|file| !changed.contains(*file));
                let maps = self.read(par, unchanged.map(|file| ((*file).to_owned(), false)).collect());
                let tables = self.tables_of(par, &maps, &|_, _| true);
                live.extend(tables.live_references(
                    par,
                    names,
                    skip,
                    (self.state, self.loaded, Some((kept, self.folded))),
                )?);
                read.extend(files);
                most *= 4;
            }
            live
        };
        for object in records().filter(|object| !keys.contains(object.key.as_str())) {
            let used = object.used.iter().filter(|name| names.contains(*name)).map(Vec::as_slice).collect();
            live.extend(self.kept_by(par, object, used).into_iter().map(<[u8]>::to_vec));
        }
        Some(live)
    }
}
