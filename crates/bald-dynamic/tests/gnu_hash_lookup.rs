//! `.gnu.hash` lookups answer as the eager `defs` map does, for every key of
//! every shared library on this host, and find nothing the map lacks.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_dynamic::SharedObject;
use bald_input_storage::LinkStorage;
use std::path::PathBuf;

fn host_libraries() -> Vec<PathBuf> {
    let mut found = Vec::new();
    for directory in ["/lib/x86_64-linux-gnu", "/usr/lib/x86_64-linux-gnu", "/usr/lib/gcc/x86_64-linux-gnu/13"] {
        let Ok(entries) = std::fs::read_dir(directory) else { continue };
        for entry in entries.flatten() {
            let path = entry.path();
            let name = path.file_name().and_then(|name| name.to_str()).unwrap_or_default();
            if name.contains(".so") && path.is_file() {
                found.push(path);
            }
        }
    }
    found.sort();
    found
}

/// The names that a tool has changed after the link: the hash which the table keeps for the symbol is not theirs.
/// The loader does not find them either, and Bald scans the symbols if a link needs one.
fn renamed(data: &[u8]) -> Vec<&[u8]> {
    let word = |at: usize| Le::read::<u32>(data, at).unwrap() as usize;
    let long = |at: usize| Le::read::<u64>(data, at).unwrap() as usize;
    let count = usize::from(Le::read::<u16>(data, 60).unwrap());
    let header = |index: usize| long(40) + 64 * index;
    let of_type = |kind| (0..count).map(header).find(|at| word(at + 4) == kind).unwrap();
    let (table, symbols) = (of_type(0x6fff_fff6), of_type(11));
    let names = long(header(word(symbols + 40)) + 24);
    let (table, first) = (long(table + 24), word(long(table + 24) + 4));
    let chains = table + 16 + 8 * word(table + 8) + 4 * word(table);
    let symbol = |index| {
        let name = &data[names + word(long(symbols + 24) + 24 * index)..];
        let name = &name[..name.iter().position(|&byte| byte == 0).unwrap()];
        (name, word(chains + 4 * (index - first)))
    };
    (first..long(symbols + 32) / 24)
        .map(symbol)
        .filter(|&(name, hash)| hash | 1 != bald_dso_definitions::name_hash(name) as usize | 1)
        .map(|(name, _)| name)
        .collect()
}

#[test]
fn hashed_lookups_match_the_eager_map() {
    let (mut libraries, mut covered, mut keys, mut ordered) = (0, 0, 0, 0);
    for path in host_libraries() {
        let storage = LinkStorage::new();
        let Ok(data) = std::fs::read(&path) else { continue };
        let data: &[u8] = storage.retain(data);
        let name = path.display().to_string();
        let Ok(dso) = bald_test_support_par::par(|par| {
            SharedObject::parse_with_policy(par, &storage, name.clone(), name.as_bytes(), data, false, true)
        }) else {
            continue;
        };
        libraries += 1;
        if dso.hashed_definition(b"").is_none() {
            continue;
        }
        covered += 1;
        ordered += usize::from(dso.defs.in_symbol_order());
        // A walk yields the map's keys and records, each once, without building it.
        let walked: Vec<(&[u8], *const bald_dso_definitions::DsoSym<'_>)> =
            bald_test_support_par::par(|par| dso.defs.iter(par))
                .map(|(&key, &symbol)| (key, std::ptr::from_ref(symbol)))
                .collect();
        assert_eq!(walked.len(), dso.defs.len(), "{name}");
        let map = dso.defs.map();
        assert_eq!(walked.len(), map.len(), "{name}");
        for (key, symbol) in &walked {
            assert_eq!(map.get(key).map(|&found| std::ptr::from_ref(found)), Some(*symbol), "{name}: {key:?}");
        }
        let renamed = renamed(data);
        let found = |key: &[u8]| !renamed.contains(&key.split(|&byte| byte == b'@').next().unwrap());
        for (&key, &symbol) in map.iter().filter(|(key, _)| found(key)) {
            keys += 1;
            assert_eq!(dso.hashed_definition(key), Some(Some(dso.definition_index(symbol))), "{name}: {key:?}");
        }
        for reference in &dso.refs {
            if !dso.defs.contains_key(reference.name) {
                assert_eq!(dso.hashed_definition(reference.name), Some(None), "{name}: {:?}", reference.name);
            }
        }
    }
    eprintln!(
        "{covered} of {libraries} libraries covered by .gnu.hash, {ordered} walked in symbol order, {keys} keys checked"
    );
    if libraries > 0 {
        assert!(covered * 2 > libraries, "most host libraries should be covered");
    }
}
