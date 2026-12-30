//! What a link's storage keeps, which Blood's arena keeps here.
use bald_input_storage::LinkStorage;

#[derive(Clone, Copy, PartialEq, Debug)]
struct Row {
    at: u64,
    len: u32,
}

#[derive(Clone, Copy)]
struct Named<'a> {
    name: &'a [u8],
    id: u32,
}

struct Owned {
    parts: Vec<String>,
    count: usize,
}

struct Table<'link> {
    storage: &'link LinkStorage,
    rows: &'link [Row],
}

impl<'link> Table<'link> {
    fn total(&self) -> u64 {
        self.rows.iter().map(|r| r.at + u64::from(r.len)).sum()
    }
}

fn sum(rows: &[u32]) -> u32 {
    rows.iter().sum()
}

fn bump(rows: &mut [u32]) {
    for row in rows {
        *row += 1;
    }
}

fn joined<'link>(storage: &'link LinkStorage, a: &str, b: &str) -> &'link [u8] {
    storage.retain(format!("{a}/{b}").into_bytes())
}

// The value of one round is no longer that of the round before.
fn in_a_loop<'link>(storage: &'link LinkStorage, names: &[String]) -> Vec<&'link [u8]> {
    let mut kept: Vec<&'link [u8]> = Vec::new();
    for name in names {
        kept.push(storage.retain(name.clone().into_bytes()));
    }
    kept
}

fn in_an_iterator<'link>(storage: &'link LinkStorage, names: &[Vec<u8>]) -> Vec<&'link [u8]> {
    names.iter().map(|n| &*storage.with_arena(|arena| arena.copy_slice(n))).collect()
}

fn the_last<'link>(storage: &'link LinkStorage, names: &[Vec<u8>]) -> &'link [u8] {
    let mut last: &'link [u8] = b"none";
    for name in names {
        if name.len() > 1 {
            last = storage.with_arena(|arena| arena.copy_slice(name));
        }
    }
    last
}

fn address(storage: &LinkStorage) -> usize {
    storage.aligned_copy(&[1, 2, 3]).as_ptr() as usize % 8
}

fn a_cell(storage: &LinkStorage) -> u32 {
    let cell = storage.retain(std::sync::atomic::AtomicU32::new(1));
    cell.store(2, std::sync::atomic::Ordering::Relaxed);
    cell.load(std::sync::atomic::Ordering::Relaxed)
}

fn hashed(storage: &LinkStorage) -> bool {
    std::ptr::eq(storage.name_hash(), storage.name_hash())
}

// The storage and its clone have the same settings.
fn shared(storage: &LinkStorage) -> bool {
    let other = storage.clone();
    other.note_ifunc_definition();
    storage.has_ifunc_definitions()
}

// These are refused in the storage's own crate.
fn a_weak_owner(storage: LinkStorage) -> bool {
    let weak = storage.downgrade();
    drop(storage);
    weak.upgrade().is_none()
}

fn without_a_value(storage: &LinkStorage) -> usize {
    storage.slice_uninit::<u32>(3).len()
}

fn made_for_the_call() -> usize {
    LinkStorage::new().copy_slice(&[1u8, 2]).len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_copy_stays_when_its_source_changes() {
        let storage = LinkStorage::new();
        let mut source = vec![1u32, 2, 3];
        let kept: &[u32] = storage.copy_slice(&source);
        source[0] = 9;
        source.push(4);
        assert_eq!(kept, [1, 2, 3]);
        assert_eq!(sum(kept) + sum(&source), 24);
        let none: &[u32] = storage.copy_slice(&source[4..]);
        assert!(none.is_empty());
    }

    #[test]
    fn a_kept_slice_can_change() {
        let storage = LinkStorage::default();
        let rows = storage.slice(3, 5u32);
        rows[1] = 7;
        bump(rows);
        let rows: &[u32] = rows;
        assert_eq!(rows, [6, 8, 6]);
        let other = storage.with_arena(|arena| arena.slice_with(4, |i| i as u32 * 2));
        other[0] = 1;
        assert_eq!(sum(other), 13);
        assert_eq!(rows, [6, 8, 6]);
    }

    #[test]
    fn two_at_once() {
        let storage = LinkStorage::new();
        let base = [Row { at: 1, len: 2 }];
        let (rows, ids) = storage.with_arena(|arena| {
            let rows: &[Row] = arena.copy_slice(&base);
            let ids: &[u32] = arena.slice(2, 3);
            (rows, ids)
        });
        assert_eq!(rows, base);
        assert_eq!(ids, [3, 3]);
        let table = Table { storage: &storage, rows };
        assert_eq!(table.total(), 3);
        assert!(!table.storage.is_one_shot());
    }

    #[test]
    fn zeros() {
        let storage = LinkStorage::new();
        let words = storage.slice_zeroed::<u64>(3);
        words[2] = 1;
        assert_eq!(*words, [0, 0, 1]);
        let pairs = storage.slice_sparse_prefault::<[u16; 2]>(2);
        assert_eq!(*pairs, [[0, 0], [0, 0]]);
        assert!(storage.with_arena(|arena| arena.alloc(0)).is_empty());
    }

    #[test]
    fn owned_values() {
        let storage = LinkStorage::new();
        let parts = vec!["a".to_string(), "bc".to_string()];
        let count = parts.len();
        let owned = storage.retain(Owned { parts, count });
        assert_eq!(owned.parts[1].len() + owned.count, 4);
        let name = joined(&storage, "x", "y");
        assert_eq!(name, b"x/y");
        let rows = storage.retain_copy_slice(vec![Named { name, id: 4 }]);
        assert_eq!(rows[0].name.len() + rows[0].id as usize, 7);
        let one = storage.retain_no_drop(Named { name: rows[0].name, id: 1 });
        assert_eq!((one.name, one.id), (&b"x/y"[..], 1));
    }

    #[test]
    fn one_value() {
        let storage = LinkStorage::new();
        let row = storage.boxed_no_drop(Row { at: 1, len: 1 });
        row.at += 4;
        assert_eq!(*row, Row { at: 5, len: 1 });
        let number = storage.with_arena(|arena| arena.boxed(7u32));
        *number += 1;
        assert_eq!(*number, 8);
    }

    #[test]
    fn what_is_set_for_parsing() {
        let storage = LinkStorage::new_one_shot();
        assert!(storage.is_one_shot());
        assert!(!storage.gc_names_enabled() && !storage.defer_debug());
        storage.set_section_policy(true, false);
        assert!(storage.gc_names_enabled() && !storage.defer_debug());
        storage.note_ifunc_definition();
        assert!(storage.has_ifunc_definitions());
    }

    #[test]
    fn only_in_one_round() {
        let storage = LinkStorage::new();
        let (mut total, mut all) = (0, Vec::new());
        for size in 1..4usize {
            let rows = storage.slice(size, 2u32);
            rows[size - 1] = size as u32;
            let copy: &[u32] = storage.copy_slice(rows);
            rows[0] = 9;
            total += sum(copy) + sum(rows);
            all.extend_from_slice(copy);
        }
        assert_eq!(total, 1 + 9 + 4 + 11 + 7 + 14);
        assert_eq!(all, [1, 2, 2, 2, 2, 3]);
        assert_eq!(the_last(&storage, &[vec![1, 2], vec![3, 4], vec![2]]), [3, 4]);
        assert_eq!(the_last(&storage, &[]), b"none");
    }

    #[test]
    fn made_for_a_call() {
        assert_eq!(made_for_the_call(), 2);
    }

    #[test]
    fn refused() {
        let storage = LinkStorage::new();
        assert_eq!(in_a_loop(&storage, &["a".into(), "b".into()]), [b"a", b"b"]);
        assert_eq!(in_an_iterator(&storage, &[vec![1], vec![2]]), [[1], [2]]);
        assert_eq!(address(&storage), 0);
        assert_eq!(a_cell(&storage), 2);
        assert!(a_weak_owner(LinkStorage::new()));
        assert!(hashed(&storage));
        assert_eq!(without_a_value(&storage), 3);
        assert!(shared(&storage));
    }
}
