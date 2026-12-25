//! The names of text stubs that a link's objects import.
use bald_macho_dylib::MachoDylib;
use bald_macho_input::MachoObject;
use bald_par::{Par, ParIteratorExt};
use bald_symbol_pattern::bytes::BytePattern;
use rayon::prelude::*;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};

/// Trim each stub's exports to the names some object imports, less, for
/// large stubs, the ones some object defines. Stubs export a few thousand
/// names and a debug Rust link imports millions, so the stubs' names are
/// the table and each object's references probe it, with the hashes
/// computed when the objects were parsed. Trims the lists that several stubs
/// `shared` alike, and returns each.
pub fn keep_imported_exports(
    par: &Par,
    dylibs: &mut [MachoDylib],
    (is_stub, aliases): (&[bool], &[Option<usize>]),
    shared: &[Arc<MachoDylib>],
    (objects, roots): (&[MachoObject], &[&[u8]]),
    subtract_definitions: bool,
    patterns: &[BytePattern],
) -> Vec<Vec<Vec<u8>>> {
    const IMPORTED: u8 = 1;
    const DEFINED: u8 = 2;
    // The names of each stub, none of another dylib, then of each shared list.
    let lists: Vec<&[Vec<u8>]> = (dylibs.iter().enumerate())
        .map(|(index, dylib)| if is_stub.get(index) == Some(&true) { &dylib.exports[..] } else { &[] })
        .chain(shared.iter().map(|library| &library.exports[..]))
        .collect();
    let hashes: Vec<Vec<u64>> = (par.iter(&lists))
        .map_par(|par, names| {
            par.iter(*names).with_min_len(1 << 9).map(|name| bald_name_table::hash_bytes(name)).collect()
        })
        .collect();
    // Each distinct stub export, and each stub export's distinct id.
    let mut table: hashbrown::HashTable<(u64, usize, usize)> =
        hashbrown::HashTable::with_capacity(hashes.iter().map(Vec::len).sum());
    let mut ids: Vec<Vec<u32>> = Vec::with_capacity(lists.len());
    let mut distinct = 0u32;
    // An alias of an earlier stub's file, given no exports of its own,
    // narrows to exactly that stub's list, so it is narrowed by copying.
    let mut same: Vec<Option<usize>> = vec![None; dylibs.len()];
    for (index, names) in lists.iter().enumerate() {
        if let Some(same) = same.get_mut(index) {
            *same = aliases.get(index).copied().flatten().filter(|&earlier| !ids[earlier].is_empty());
            if same.is_some() {
                ids.push(Vec::new());
                continue;
            }
        }
        let mut row = Vec::with_capacity(names.len());
        for (export, name) in names.iter().enumerate() {
            let hash = hashes[index][export];
            let found = table.find(hash, |&(_, d, e)| lists[d][e] == *name);
            let id = match found {
                // A stub may list a name twice; its row is still being built.
                Some(&(_, d, e)) if d == index => row[e],
                Some(&(_, d, e)) => ids[d][e],
                None => {
                    table.insert_unique(hash, (hash, index, export), |&(hash, _, _)| hash);
                    distinct += 1;
                    distinct - 1
                }
            };
            row.push(id);
        }
        ids.push(row);
    }
    let marks: Vec<AtomicU8> = (0..distinct).map(|_| AtomicU8::new(0)).collect();
    let find = |name: &[u8], hash: u64| {
        table.find(hash, |&(_, d, e)| lists[d][e] == name).map(|&(_, d, e)| ids[d][e] as usize)
    };
    // Selector stubs call the dispatcher itself, which no object names. Only
    // a stub that exports it needs the objects' names read for selector stubs.
    let dispatcher = find(b"_objc_msgSend", bald_name_table::hash_bytes(b"_objc_msgSend"));
    let objc_stubs = AtomicBool::new(false);
    par.iter(objects).for_each(|object| {
        for (index, symbol) in object.symbols.iter().enumerate() {
            if symbol.is_stab() || !symbol.is_ext() {
                continue;
            }
            let undefined = symbol.is_undef() && !symbol.is_common();
            let defined = subtract_definitions && symbol.is_defined_sect();
            if !undefined && !defined {
                continue;
            }
            if undefined
                && dispatcher.is_some()
                && !objc_stubs.load(Ordering::Relaxed)
                && object.sym_name(symbol).starts_with(b"_objc_msgSend$")
            {
                objc_stubs.store(true, Ordering::Relaxed);
            }
            // Most names are no stub's export: read one only on a hash match.
            let hash = object.symbol_hash(index);
            let found = table.find(hash, |&(stored, d, e)| stored == hash && lists[d][e] == object.sym_name(symbol));
            if let Some(id) = found.map(|&(_, d, e)| ids[d][e] as usize) {
                let mark = if undefined { IMPORTED } else { DEFINED };
                marks[id].fetch_or(mark, Ordering::Relaxed);
            }
        }
    });
    for root in roots {
        if let Some(id) = find(root, bald_name_table::hash_bytes(root)) {
            marks[id].fetch_or(IMPORTED, Ordering::Relaxed);
        }
    }
    if !patterns.is_empty() {
        let patterns = bald_symbol_pattern::bytes::PatternSet::new(patterns);
        for &(hash, d, e) in &table {
            let name = &lists[d][e];
            if patterns.matches(name)
                && let Some(id) = find(name, hash)
            {
                marks[id].fetch_or(IMPORTED, Ordering::Relaxed);
            }
        }
    }
    let dispatcher = dispatcher.filter(|_| objc_stubs.load(Ordering::Relaxed));
    let keep: Vec<bool> = (marks.iter().enumerate())
        .map(|(id, mark)| Some(id) == dispatcher || mark.load(Ordering::Relaxed) == IMPORTED)
        .collect();
    let narrowed = (shared.iter().zip(&ids[dylibs.len()..]))
        .map(|(library, row)| {
            (library.exports.iter().zip(row))
                .filter(|&(_, &id)| keep[id as usize])
                .map(|(name, _)| name.clone())
                .collect()
        })
        .collect();
    for (dylib, row) in dylibs.iter_mut().zip(&ids) {
        if row.is_empty() {
            continue;
        }
        let own = dylib.own_exports;
        dylib.own_exports = (row[..own.min(row.len())].iter()).filter(|&&id| keep[id as usize]).count();
        let mut position = 0;
        dylib.exports.retain(|_| {
            position += 1;
            keep[row[position - 1] as usize]
        });
    }
    for (index, earlier) in same.into_iter().enumerate() {
        if let Some(earlier) = earlier {
            let (narrowed, own) = (dylibs[earlier].exports.clone(), dylibs[earlier].own_exports);
            (dylibs[index].exports, dylibs[index].own_exports) = (narrowed, own);
        }
    }
    narrowed
}

#[cfg(test)]
mod tests {
    use super::*;

    fn stub(exports: &[&[u8]]) -> MachoDylib {
        MachoDylib {
            exports: exports.iter().map(|name| name.to_vec()).collect(),
            own_exports: exports.len(),
            ..MachoDylib::default()
        }
    }

    /// A stub may list a name twice, and two stubs may share one; with no
    /// object importing anything, every stub export is dropped, while a
    /// binary dylib's are left alone.
    #[test]
    fn repeated_names_and_binary_dylibs() {
        let mut dylibs = vec![stub(&[b"_a", b"_b", b"_a"]), stub(&[b"_b", b"_c"]), stub(&[b"_d"])];
        bald_test_support_par::par(|par| {
            _ = keep_imported_exports(par, &mut dylibs, (&[true, true, false], &[]), &[], (&[], &[]), false, &[])
        });
        assert!(dylibs[0].exports.is_empty());
        assert!(dylibs[1].exports.is_empty());
        assert_eq!(dylibs[2].exports, [b"_d".to_vec()]);
    }

    /// A shared list keeps what each of its stubs would, in its order.
    #[test]
    fn a_shared_list_is_trimmed_as_a_stubs_own_names_are() {
        let names: &[&[u8]] = &[b"_b", b"_e", b"_a", b"_c", b"_b", b"_d"];
        let mut dylibs = vec![stub(&[b"_a", b"_x", b"_c"]), stub(names)];
        let shared = [Arc::new(stub(names))];
        let roots: &[&[u8]] = &[b"_b", b"_c", b"_missing"];
        let patterns = [BytePattern::from("_[de]")];
        let mut kept = Vec::new();
        bald_test_support_par::par(|par| {
            let stubs = (&[true, true][..], &[][..]);
            kept = keep_imported_exports(par, &mut dylibs, stubs, &shared, (&[], roots), false, &patterns);
        });
        let expected = [b"_b", b"_e", b"_c", b"_b", b"_d"].map(|name| name.to_vec());
        assert_eq!(dylibs[0].exports, [b"_c".to_vec()]);
        assert_eq!(dylibs[1].exports, expected);
        assert_eq!(kept, [expected.to_vec()]);
    }
}
