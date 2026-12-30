//! A `&mut` to a value in a map, from `entry`.

macro_rules! say { ($o:expr, $($t:tt)*) => { $o.push_str(&format!($($t)*)) } }
use std::collections::{BTreeMap, HashMap};
#[derive(Debug, Clone, PartialEq, Default)]
pub struct P {
    kids: BTreeMap<u8, usize>,
    n: u8,
}

#[derive(Debug, Clone, PartialEq)]
pub struct G {
    v: Vec<u32>,
    by: HashMap<String, usize>,
    ks: Vec<Vec<u8>>,
}

impl G {
    fn group(&mut self, k: &str) -> usize {
        *self.by.entry(k.to_owned()).or_insert_with(|| {
            self.v.push(k.len() as u32);
            self.v.len() - 1
        })
    }
}

#[test]
fn count() {
    let mut out = String::new();
    let mut m = HashMap::new();
    for w in ["a", "b", "a", "a"] {
        *m.entry(w).or_insert(0u32) += 1;
    }
    say!(out, "{} {} {}", m["a"], m["b"], m.len());
    assert_eq!(out, "3 1 2");
}

#[test]
fn tree_count() {
    let mut out = String::new();
    let mut m = BTreeMap::new();
    for w in [3u8, 1, 3, 3] {
        *m.entry(w).or_insert(0u32) += 1;
    }
    say!(out, "{m:?}");
    assert_eq!(out, "{1: 1, 3: 3}");
}

#[test]
fn push() {
    let mut out = String::new();
    let mut m: HashMap<u32, Vec<u32>> = HashMap::new();
    for w in [3, 1, 3, 5] {
        m.entry(w).or_default().push(w * 2);
    }
    say!(out, "{:?} {:?} {}", m[&3], m[&1], m.len());
    assert_eq!(out, "[6, 6] [2] 3");
}

#[test]
fn tree_push() {
    let mut out = String::new();
    let mut m: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for w in [3, 1, 3, 5] {
        m.entry(w).or_default().push(w * 2);
    }
    say!(out, "{m:?}");
    assert_eq!(out, "{1: [2], 3: [6, 6], 5: [10]}");
}

#[test]
fn trie() {
    let mut out = String::new();
    let mut model = vec![P::default()];
    for name in ["ab", "ac", "ab", "b"] {
        let mut prefix = 0;
        for byte in name.bytes() {
            let new = model.len();
            prefix = *model[prefix].kids.entry(byte).or_insert(new);
            if prefix == new {
                model.push(P::default());
            }
        }
        model[prefix].n += 1;
    }
    say!(out, "{model:?}");
    assert_eq!(
        out,
        "[P { kids: {97: 1, 98: 4}, n: 0 }, P { kids: {98: 2, 99: 3}, n: 0 }, P { kids: {}, n: 2 }, P { kids: {}, n: 1 }, P { kids: {}, n: 1 }]"
    );
}

#[test]
fn with() {
    let mut out = String::new();
    let mut g = G { v: vec![], by: HashMap::new(), ks: vec![] };
    let r = [g.group("x"), g.group("yy"), g.group("x"), g.group("zzz")];
    say!(out, "{r:?} {:?}", g.v);
    assert_eq!(out, "[0, 1, 0, 2] [1, 2, 3]");
}

#[test]
fn nested() {
    let mut out = String::new();
    let mut a = HashMap::new();
    let mut b = HashMap::new();
    let mut v = vec![];
    let mut r = vec![];
    for k in [1u32, 11, 2, 1, 12] {
        r.push(*a.entry(k).or_insert_with(|| {
            let m = k % 10;
            *b.entry(m).or_insert_with(|| {
                v.push(m);
                v.len() - 1
            })
        }));
    }
    say!(out, "{r:?} {v:?}");
    assert_eq!(out, "[0, 0, 1, 0, 1] [1, 2]");
}

#[test]
fn kept() {
    let mut out = String::new();
    let mut m: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    let e = m.entry(1).or_default();
    e.push(1);
    e.push(2);
    let n = e.len();
    m.entry(2).or_default().push(9);
    say!(out, "{n} {m:?}");
    assert_eq!(out, "2 {1: [1, 2], 2: [9]}");
}

#[test]
fn kept_hash() {
    let mut out = String::new();
    let mut m: HashMap<u32, Vec<u32>> = HashMap::new();
    let e = m.entry(1).or_default();
    e.push(1);
    e.push(2);
    let n = e.len();
    m.entry(2).or_default().push(9);
    say!(out, "{n} {:?} {:?}", m[&1], m[&2]);
    assert_eq!(out, "2 [1, 2] [9]");
}

#[test]
fn early() {
    let mut out = String::new();
    fn f(m: &mut BTreeMap<u32, Vec<u32>>, k: u32) -> Option<u32> {
        let e = m.entry(k).or_insert_with(|| vec![7]);
        e.push(k);
        if k > 5 {
            return None;
        }
        let x = e.pop()?;
        e.push(x + 1);
        e.first().copied()
    }
    let mut m = BTreeMap::new();
    say!(out, "{:?} {:?} {:?} {m:?}", f(&mut m, 1), f(&mut m, 9), f(&mut m, 1));
    assert_eq!(out, "Some(7) None Some(7) {1: [7, 2, 2], 9: [7, 9]}");
}

#[test]
fn eager() {
    let mut out = String::new();
    let mut m = BTreeMap::new();
    let mut n = 0;
    let mut next = || {
        n += 1;
        n
    };
    for k in [1, 1, 2] {
        m.entry(k).or_insert(next());
    }
    say!(out, "{m:?} {n}");
    assert_eq!(out, "{1: 1, 2: 3} 3");
}

#[test]
fn statement() {
    let mut out = String::new();
    let mut m: HashMap<String, u32> = HashMap::new();
    m.entry("k".to_string()).or_insert(4);
    m.entry("k".to_string()).or_insert(5);
    m.entry("z".to_string()).or_default();
    say!(out, "{} {}", m["k"], m["z"]);
    assert_eq!(out, "4 0");
}

#[test]
fn index_key() {
    let mut out = String::new();
    let mut m: Vec<HashMap<u32, u32>> = vec![HashMap::new(), HashMap::new()];
    let mut i = 0;
    let e = m[i].entry(3).or_insert(1);
    i = 1;
    *e += i as u32;
    say!(out, "{} {}", m[0][&3], m[1].len());
    assert_eq!(out, "2 0");
}

#[test]
fn struct_value() {
    let mut out = String::new();
    let mut m: BTreeMap<String, P> = BTreeMap::new();
    m.entry("a".into()).or_default().n += 1;
    let p = m.entry("a".into()).or_default();
    p.n += 1;
    p.kids.insert(1, 2);
    say!(out, "{m:?}");
    assert_eq!(out, "{\"a\": P { kids: {1: 2}, n: 2 }}");
}

#[test]
fn swap_two() {
    let mut out = String::new();
    let mut m: BTreeMap<u32, u32> = BTreeMap::new();
    let mut x = 5;
    std::mem::swap(m.entry(1).or_insert(2), &mut x);
    say!(out, "{x} {m:?}");
    assert_eq!(out, "2 {1: 5}");
}

#[test]
fn kept_loop() {
    let mut out = String::new();
    let mut m: BTreeMap<u32, u32> = BTreeMap::new();
    for i in 0..4u32 {
        let e = m.entry(i % 2).or_insert(0);
        if i == 2 {
            *e += 100;
            continue;
        }
        if i == 3 {
            *e += 7;
            break;
        }
        *e += 1;
    }
    say!(out, "{m:?}");
    assert_eq!(out, "{0: 101, 1: 8}");
}

#[test]
fn by_text() {
    let mut out = String::new();
    let mut m: BTreeMap<&str, u32> = BTreeMap::new();
    *m.entry("a").or_insert(0) += 1;
    say!(out, "{m:?}");
    assert_eq!(out, "{\"a\": 1}");
}

#[test]
fn stored_words() {
    let mut out = String::new();
    const W: [&str; 3] = ["-o", "", "b"];
    fn fill(to: &mut Vec<&'static str>, n: usize) {
        for w in W {
            to.push(w);
            if n > 0 {
                fill(to, n - 1);
            }
            to.pop();
            if n == 1 {
                to.push(w);
            }
        }
    }
    let mut v = vec!["a"];
    fill(&mut v, 2);
    say!(out, "{v:?}");
    assert_eq!(out, "[\"a\", \"-o\", \"-o\", \"\", \"\", \"-o\", \"\", \"b\", \"-o\", \"\"]");
}

#[test]
fn temp_views() {
    let mut out = String::new();
    struct It<'a> {
        v: &'a [&'a str],
        at: usize,
    }
    impl<'a> Iterator for It<'a> {
        type Item = &'a str;
        fn next(&mut self) -> Option<&'a str> {
            let x = self.v.get(self.at)?;
            self.at += 1;
            Some(x)
        }
    }
    fn f<'a>(v: &'a [&'a str], at: Option<usize>) -> Option<&'a str> {
        let r = It { v, at: at? }.next()?;
        Some(r)
    }
    let v = ["x", "y"];
    say!(out, "{:?} {:?} {:?}", f(&v, Some(1)), f(&v, Some(2)), f(&v, None));
    assert_eq!(out, "Some(\"y\") None None");
}

/// The number of each path, by its first use.
fn numbered(paths: &[&str]) -> (Vec<usize>, Vec<String>) {
    let mut names = Vec::new();
    let mut seen = HashMap::new();
    let ids = paths.iter().map(|path| {
        *seen.entry(path.trim_matches('/').to_owned()).or_insert_with_key(|name: &String| {
            names.push(name.clone());
            names.len() - 1
        })
    });
    let ids = ids.collect();
    drop(seen);
    (ids, names)
}

#[test]
fn by_key() {
    let (ids, names) = numbered(&["b", "a", "/b", "c", "a/"]);
    assert_eq!(ids, [0, 1, 0, 2, 1]);
    assert_eq!(names, ["b", "a", "c"]);
}
