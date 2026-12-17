//! Exhaustive positional-rename check over small ordered direct-input graphs.
//! Exercise the actual rename and rustc stable-name rules. Cursor, hash
//! tables, index offsets and checksum production are test collaborators.
use std::borrow::Cow;
use std::collections::HashMap;
use std::num::NonZeroU64;
mod rustc_hash {
    pub type FxHashMap<K, V> = std::collections::HashMap<K, V>;
    pub type FxHashSet<K> = std::collections::HashSet<K>;
}
mod bald_rustc_unit_name {
    use std::borrow::Cow;
    include!("unit.rs");
}
mod bald_input_name {
    use super::bald_rustc_unit_name;
    include!("stable.rs");
}
struct CacheNotesCursor<'a> {
    paths: &'a [&'a str],
    at: usize,
}
struct Field<'a> {
    path: &'a str,
    field_offset: usize,
}
impl<'a> CacheNotesCursor<'a> {
    fn next_path(&mut self) -> Option<Field<'a>> {
        let field_offset = self.at;
        self.at += 1;
        Some(Field { path: *self.paths.get(field_offset)?, field_offset })
    }
    fn is_finished(&self) -> bool {
        self.at == self.paths.len()
    }
}
struct Entry {
    path_len: usize,
    path_off: usize,
}
struct Loaded<'a> {
    index: HashMap<&'a [u8], Entry>,
    intact: bool,
}
impl Loaded<'_> {
    fn renamed_key_check(&self, entry: &Entry, old: &[u8], new: &[u8]) -> Option<usize> {
        assert!(old != new && old.len() == new.len());
        self.intact.then_some(entry.path_off)
    }
}
struct FileCheck<'a> {
    cache_path: &'a str,
    path: &'a str,
    size: u64,
    chash: u64,
    renamed: bool,
    path_field_off: usize,
}
struct CacheRenamePlan {
    key_checks: Vec<usize>,
    writes: Vec<(usize, String)>,
    renamed: Vec<(String, String)>,
    args_hash: u64,
    rename_args_hash: u64,
}
include!("rename.rs");

fn stable(path: &str) -> Option<&str> {
    // Independent labels for the codegen-unit paths in these cases.
    match path {
        "c.x.1234567.rcgu.o" | "c.x.7654321.rcgu.o" => Some("x"),
        "c.y.1234567.rcgu.o" => Some("y"),
        _ => None,
    }
}

fn check(
    old: &[&str],
    new: &[&str],
    record: fn(&str) -> (u64, u64),
    count: usize,
    index_ok: bool,
    intact: bool,
) -> bool {
    let mut paths = old.to_vec();
    paths.sort();
    paths.dedup();
    let mut files: Vec<_> = paths
        .iter()
        .enumerate()
        .map(|(i, &path)| {
            let (size, chash) = record(path);
            FileCheck { cache_path: path, path, size, chash, renamed: false, path_field_off: 10 + i }
        })
        .collect();
    let index = paths
        .iter()
        .enumerate()
        .map(|(i, path)| {
            let path_len = if index_ok { path.len() } else { 0 };
            (path.as_bytes(), Entry { path_off: 20 + i, path_len })
        })
        .collect();
    let loaded = Loaded { index, intact };
    let mut cursor = CacheNotesCursor { paths: old, at: 0 };
    let strict = NonZeroU64::new(11).unwrap();
    let rename = NonZeroU64::new(22).unwrap();
    let plan = decode_rename(&loaded, &mut files, &mut cursor, count, strict, rename, &|| new.to_vec());

    // Pairwise equality of the incidence relations is the declarative
    // one-to-one criterion, independent of the two hash maps in production.
    let expected = old.len() == new.len()
        && count == old.len()
        && old != new
        && index_ok
        && intact
        && (0..old.len()).all(|i| {
            let (a, b) = (old[i], new[i]);
            let positions = (0..old.len()).all(|j| (old[j] == a) == (new[j] == b));
            let compatible = a == b || !old.contains(&b) || (record(a).1 != 0 && record(a) == record(b));
            let unit = stable(a).zip(stable(b)).is_none_or(|(x, y)| x == y);
            positions && compatible && unit && a.len() == b.len()
        });
    assert_eq!(plan.is_some(), expected, "{old:?} -> {new:?}");
    let Some(mut plan) = plan else {
        return false;
    };
    assert_eq!((plan.args_hash, plan.rename_args_hash), (11, 22));
    let mut writes = Vec::new();
    let mut renamed = Vec::new();
    for (i, (&a, &b)) in old.iter().zip(new).enumerate() {
        if a != b {
            writes.push((i, b.to_owned()));
            renamed.push((a.to_owned(), b.to_owned()));
        }
    }
    let mut keys = Vec::new();
    for (i, file) in files.iter().enumerate() {
        let a = paths[i];
        let b = new[old.iter().position(|&p| p == a).unwrap()];
        assert_eq!((file.cache_path, file.path, file.renamed), (a, b, a != b));
        if a != b {
            writes.push((10 + i, b.to_owned()));
            writes.push((20 + i, b.to_owned()));
            keys.push(20 + i);
        }
    }
    writes.sort();
    plan.writes.sort();
    assert_eq!(plan.writes, writes);
    assert_eq!(plan.renamed, renamed);
    assert_eq!(plan.key_checks, keys);
    true
}

fn main() {
    type Record = fn(&str) -> (u64, u64);
    let records: [Record; 4] =
        [|s| (4, s.as_bytes()[0] as u64), |_| (4, 18), |_| (4, 0), |s| (s.as_bytes()[0] as u64, 18)];
    let mut cases = 0;
    let mut accepted = 0;
    for paths in [["a", "b", "c", "xx"], ["c.x.1234567.rcgu.o", "c.x.7654321.rcgu.o", "c.y.1234567.rcgu.o", "a"]] {
        let lists: Vec<Vec<_>> = (0..=3)
            .flat_map(|len| {
                (0..4usize.pow(len)).map(move |code| (0..len).map(|i| paths[(code >> (2 * i)) & 3]).collect())
            })
            .collect();
        for a in &lists {
            for b in &lists {
                for record in records {
                    for (count, index_ok, intact) in [
                        (a.len(), true, true),
                        (a.len() + 1, true, true),
                        (a.len().saturating_sub(1), true, true),
                        (a.len(), false, true),
                        (a.len(), true, false),
                    ] {
                        accepted += usize::from(check(a, b, record, count, index_ok, intact));
                        cases += 1;
                    }
                }
            }
        }
    }
    assert!(accepted > 0 && accepted < cases);
    println!("{cases} direct-input rename graphs, {accepted} accepted with exact repairs");
}
