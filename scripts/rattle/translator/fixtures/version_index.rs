//! Exact version names have two distinct owners after a node insertion.
//! Check the original Arc-backed snapshot as well as both shifted indexes.
use bald_symbol_pattern::Pattern;
use bald_version_script_exact::{Entry, ExactIndex};

fn spell<'a>(e: &Entry, front: u32, first: &'a [Pattern], last: &'a [Pattern]) -> &'a [u8] {
    assert_eq!(e.owner, e.node);
    let patterns = match e.node - front {
        17 => first,
        3 => last,
        _ => panic!("unexpected exact-name node"),
    };
    patterns[e.pattern as usize].exact_name().unwrap()
}

fn exercise(total: usize, lld: bool) {
    // Index order wins, independently of node number, hash and shard.
    let mut first = Vec::new();
    let mut last = Vec::new();
    let names: &[&[u8]] = &[b"", b"\xff\x80", b"a\0b", b"same", b"wild*", b"q?", b"left"];
    for name in names {
        first.push(Pattern::parse_bytes(name, lld).unwrap());
    }
    for name in [b"right".as_slice(), b"same", b"a\0b", b"\xff\x80", b"*"] {
        last.push(Pattern::parse_bytes(name, lld).unwrap());
    }
    let extra = total - first.len() - last.len();
    for n in 0..extra {
        let name = format!("key{n}");
        let pattern = Pattern::parse_bytes(name.as_bytes(), lld).unwrap();
        if n % 2 == 0 {
            first.push(pattern);
        } else {
            last.push(pattern);
        }
    }
    let lists = [(17, first.as_slice()), (8, &[]), (3, last.as_slice())];
    let original = ExactIndex::build(&lists, |e| spell(e, 0, &first, &last));
    let mut once = original.clone();
    once.shift_nodes();
    let mut twice = once.clone();
    twice.shift_nodes();
    let mut hits = 0;
    for (index, front) in [(&twice, 2), (&original, 0), (&once, 1)] {
        assert!(!index.is_empty());
        let find = |name: &[u8]| index.get(name, |e| spell(e, front, &first, &last));
        for &name in &[b"".as_slice(), b"\xff\x80", b"a\0b", b"same", b"left"] {
            assert_eq!(find(name), Some(17 + front as usize));
        }
        assert_eq!(find(b"right"), Some(3 + front as usize));
        for &missing in &[b"wild".as_slice(), b"wild*", b"qa", b"a", b"\xff", b"longer than any exact name"] {
            assert_eq!(find(missing), None);
        }
        for n in 0..extra {
            let name = format!("key{n}");
            let owner = if n % 2 == 0 { 17 } else { 3 };
            assert_eq!(find(name.as_bytes()), Some(owner + front as usize));
            hits += 1;
        }
    }
    println!("index {lld} {total} {} {} {hits}", first.len(), last.len());
}

fn main() {
    let mut empty = ExactIndex::default();
    let untouched = empty.clone();
    empty.shift_nodes();
    for index in [&empty, &untouched] {
        assert!(index.is_empty());
        assert_eq!(index.get(b"", |_| unreachable!()), None);
    }
    for lld in [false, true] {
        for total in [12, 13, 257, 65535, 65536, 65537] {
            exercise(total, lld);
        }
    }
}
