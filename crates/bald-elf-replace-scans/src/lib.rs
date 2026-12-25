//! Names that GNU ld takes from the same archive whenever members load.
//!
//! A static program's `libc.a` and `libgcc.a` are in one group, which GNU ld scans again until none of its archives gives
//! anything more, and each has a table `__clz_tab`. An edit can have members loaded sooner or later, and with them what
//! asks for the table. But a scan goes on until the archive has nothing more that is asked for. So what a member of
//! `libc.a` asks for comes from there if it can. A member of `libgcc.a` finds the table there already if only members of
//! `libc.a` have the link load it, and they need the table themselves.
use bald_elf_replace::Changed;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_old::stable;
use bald_elf_types::{SHN_UNDEF, STB_LOCAL};
use bald_input_name::name_confirm;
use bald_input_types::GsymMeta;
use rustc_hash::{FxHashMap, FxHashSet};

/// What an input asks for and defines, by the hashes of the names.
#[derive(Default)]
struct Names {
    /// The archive that it is a member of.
    archive: Option<String>,
    asks: Vec<u64>,
    defines: Vec<u64>,
}

fn names(shelf: &Shelf<'_, '_, '_>, changed: &[Changed<'_>]) -> Vec<Names> {
    let hash = |name: &[u8]| name_confirm(shelf.keys, name);
    let archive = |key: &str| Some(key.strip_suffix(')')?.rsplit_once('(')?.0.to_owned());
    let mut newer: FxHashSet<&str> = FxHashSet::default();
    let mut inputs = Vec::new();
    for c in changed {
        newer.insert(&c.key);
        let globals = c.object.symbols.iter().enumerate();
        let defined = globals.filter(|(_, s)| s.binding() != STB_LOCAL && s.shndx != u32::from(SHN_UNDEF));
        let defines = defined.map(|(i, _)| hash(c.object.symbol_name(i))).collect();
        // A codegen unit that went has no bytes.
        if c.hash != 0 {
            let asks = bald_elf_replace_demand::requests(&c.object).map(hash).collect();
            inputs.push(Names { archive: archive(&c.key), asks, defines });
        }
    }
    for object in shelf.state.iter().flat_map(|state| &state.objects) {
        if newer.insert(&object.key) {
            let defines = object.names.iter().map(|name| &name.name).chain(&object.spare).map(|name| hash(name));
            let asks = bald_elf_replace_demand::strong_requests(object).map(hash).collect();
            inputs.push(Names { archive: archive(&object.key), asks, defines: defines.collect() });
        }
    }
    for (path, entry) in shelf.loaded.index.iter().filter(|(_, entry)| entry.nsyms != 0) {
        let key = stable(std::str::from_utf8(path).unwrap_or_default());
        if newer.contains(key.as_str()) {
            continue;
        }
        let mut names = Names { archive: archive(&key), ..Names::default() };
        for m in entry.meta() {
            if bald_elf_replace_demand::archive::strong_reference(m) {
                names.asks.push(m.c);
            } else if m.flags & (1 << 20 | GsymMeta::REPLACE_FULL_LINK) != 0 {
                names.defines.push(m.c);
            }
        }
        inputs.push(names);
    }
    inputs
}

/// Whether the link takes each of the `contested` names from an archive that it took it from before, in whatever order an
/// edit has it load its members. Not told for a program with shared libraries, which can ask for names as well.
pub fn settled(
    par: &bald_par::Par,
    shelf: &Shelf<'_, '_, '_>,
    changed: &[Changed<'_>],
    contested: &[(u64, &[u8])],
) -> bool {
    let shared = |data: Option<&[u8]>| data.is_none_or(|data| data.starts_with(b"\x7fELF"));
    if shelf.others.all(par).map_or(true, |all| all.iter().any(|(_, data)| shared(*data))) {
        return false;
    }
    let inputs = names(shelf, changed);
    let mut definers: FxHashMap<u64, Vec<usize>> = FxHashMap::default();
    for (i, input) in inputs.iter().enumerate() {
        for &name in &input.defines {
            definers.entry(name).or_default().push(i);
        }
    }
    // The archives that each name comes from, sorted, one for each member that defines it.
    let mut taken: FxHashMap<u64, Vec<&str>> = FxHashMap::default();
    for (hash, _) in contested {
        let providers = definers.get(hash).map_or(&[][..], Vec::as_slice);
        let takes = providers.iter().map(|&i| inputs[i].archive.as_deref()).collect::<Option<Vec<&str>>>();
        let Some(mut takes) = takes.filter(|takes| !takes.is_empty()) else { return false };
        takes.sort_unstable();
        taken.insert(*hash, takes);
    }
    let mut archives: FxHashMap<&str, Option<&str>> = taken.values().flatten().map(|&path| (path, None)).collect();
    for key in shelf.loaded.index.keys().filter_map(|key| std::str::from_utf8(key).ok()) {
        if let Some(found @ None) = archives.get_mut(stable(key).as_str()) {
            *found = Some(key);
        }
    }
    // How often the index of each of them has each contested name.
    let names: FxHashSet<&[u8]> = contested.iter().map(|&(_, name)| name).collect();
    let mut listed: FxHashMap<(&str, &[u8]), usize> = FxHashMap::default();
    for (path, key) in archives {
        let data = key.and_then(|key| shelf.others.mapped(shelf.others.now(key)).1);
        let Some(symbols) = data.and_then(bald_ar::gnu_symbols) else { return false };
        for (name, _) in symbols.filter(|(name, _)| names.contains(name)) {
            *listed.entry((path, name)).or_default() += 1;
        }
    }
    // A member that the link left out of such an archive could be the first there.
    let whole = |(hash, name): &(u64, &[u8])| {
        taken[hash].chunk_by(|a, b| a == b).all(|same| listed.get(&(same[0], *name)) == Some(&same.len()))
    };
    if !contested.iter().all(whole) {
        return false;
    }
    // The inputs that ask for each of `names`.
    let asking = |names: &FxHashSet<u64>| {
        let mut users: FxHashMap<u64, Vec<usize>> = FxHashMap::default();
        for (i, input) in inputs.iter().enumerate() {
            for &name in input.asks.iter().filter(|name| names.contains(name)) {
                users.entry(name).or_default().push(i);
            }
        }
        users
    };
    // Those that ask for a name and are not in an archive that it comes from must be alone in what they define.
    let mut outside: FxHashMap<usize, Vec<u64>> = FxHashMap::default();
    for (hash, users) in asking(&taken.keys().copied().collect()) {
        for user in users {
            let Some(archive) = inputs[user].archive.as_deref() else { return false };
            if taken[&hash].binary_search(&archive).is_err() {
                outside.entry(user).or_default().push(hash);
            }
        }
    }
    let alone = |user: usize| {
        let mut defines = inputs[user].defines.iter();
        defines.all(|name| definers.get(name).is_some_and(|all| all.as_slice() == [user]))
    };
    if !outside.keys().all(|&user| alone(user)) {
        return false;
    }
    if outside.is_empty() {
        return true;
    }
    let loaders = asking(&outside.keys().flat_map(|&user| &inputs[user].defines).copied().collect());
    outside.iter().all(|(&user, hashes)| {
        let defines = inputs[user].defines.iter();
        let asked: FxHashSet<usize> =
            defines.filter_map(|name| loaders.get(name)).flatten().copied().filter(|&loader| loader != user).collect();
        asked.into_iter().all(|loader| {
            let Some(path) = inputs[loader].archive.as_deref() else { return false };
            hashes
                .iter()
                .all(|hash| taken[hash].binary_search(&path).is_ok() && needs(&inputs, &definers, loader, path, *hash))
        })
    })
}

/// Whether a scan of the archive at `path` that loads its member `from` also loads one that asks for `name`.
fn needs(inputs: &[Names], definers: &FxHashMap<u64, Vec<usize>>, from: usize, path: &str, name: u64) -> bool {
    let (mut seen, mut queue) = (FxHashSet::from_iter([from]), vec![from]);
    while let Some(i) = queue.pop() {
        if inputs[i].asks.contains(&name) || inputs[i].defines.contains(&name) {
            return true;
        }
        for asked in &inputs[i].asks {
            // One that another input defines too may be there without this member.
            if let Some(&[next]) = definers.get(asked).map(Vec::as_slice)
                && inputs[next].archive.as_deref() == Some(path)
                && seen.insert(next)
            {
                queue.push(next);
            }
        }
    }
    false
}
