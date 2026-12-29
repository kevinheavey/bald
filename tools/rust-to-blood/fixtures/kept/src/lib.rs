//! Texts and views that outlive what they were read from.
macro_rules! say { ($o:expr, $($t:tt)*) => { $o.push_str(&format!($($t)*)) } }

#[test]
fn a_text_that_is_kept_beside_one_that_is_not() {
    let mut out = String::new();
    struct T<'a> {
        i: Vec<&'a str>,
        n: usize,
    }
    impl<'a> T<'a> {
        fn keep(&mut self, x: &'a str, y: &str) {
            self.i.push(x);
            self.n += y.len();
        }
        fn both(&mut self, x: &'a str, k: usize) {
            let s = format!("{k}!");
            self.keep(x, &s);
            let t = s.clone() + "a";
            self.keep(&x[1..], &t);
        }
        fn elided(&mut self, s: &[u8]) {
            self.n += s.len();
        }
        fn e2(&mut self) {
            let v = vec![1u8; self.n];
            self.elided(&v);
        }
    }
    let mut t = T { i: vec![], n: 0 };
    t.both("abc", 10);
    t.e2();
    say!(out, "{:?} {}", t.i, t.n);
    assert_eq!(out, "[\"abc\", \"bc\"] 14");
}

#[test]
fn a_text_only_looked_at() {
    let mut out = String::new();
    struct T<'a> {
        i: Vec<&'a str>,
        n: usize,
    }
    impl<'a> T<'a> {
        fn find(&mut self, x: &str) -> bool {
            let (a, b) = x.split_once('=').unwrap_or((x, ""));
            self.n += b.len();
            let w = if a.len() > 1 { a } else { b };
            let mut v: Vec<&str> = vec![w];
            v.push(a);
            self.i.iter().any(|&i| i == w) || v.len() > 3
        }
        fn go(&mut self) -> [bool; 2] {
            let s = format!("{}={}", "ab", self.n);
            let q = self.find(&s);
            [q, self.find("zz")]
        }
    }
    let mut t = T { i: vec!["ab"], n: 5 };
    say!(out, "{:?} {}", t.go(), t.n);
    assert_eq!(out, "[true, false] 6");
}

#[test]
fn a_guard_that_is_given_a_function_holder() {
    let mut out = String::new();
    struct H {
        f: fn(&mut P) -> u8,
    }
    struct P {
        b: Vec<u8>,
        p: usize,
        l: bool,
        h: H,
    }
    fn two(p: &mut P) -> u8 {
        p.p += 1;
        7
    }
    impl P {
        fn next(&self) -> u8 {
            self.b.get(self.p + 1).copied().unwrap_or(0)
        }
        fn go(&mut self) -> Option<u8> {
            let c = self.b[self.p];
            Some(match c {
                b'T' if self.l && matches!(self.next(), b's' | b'u') => {
                    self.p += 1;
                    1
                }
                b'T' if matches!(self.next(), b'x' | b'o') => {
                    if self.p > 100 {
                        return None;
                    }
                    (self.h.f)(self)
                }
                b'z' => return None,
                n if n > self.next() && n != b'T' => n,
                _ => {
                    self.p = 0;
                    4
                }
            })
        }
    }
    let mut p = P { b: b"TsTxTqz".to_vec(), p: 0, l: true, h: H { f: two } };
    let mut r = vec![];
    for _ in 0..3 {
        r.push(p.go());
        p.p += 1;
    }
    p.p = 6;
    r.push(p.go());
    p.p = 5;
    r.push(p.go());
    say!(out, "{r:?} {}", p.p);
    assert_eq!(out, "[Some(1), Some(7), Some(4), None, Some(4)] 0");
}

#[test]
fn a_text_of_its_own_changed() {
    let mut out = String::new();
    fn f(k: u8) -> String {
        let text = vec![b'a', b' ', b'>', k];
        if k < 5 {
            String::from_utf8_lossy(&text).replace(" >", ">")
        } else {
            String::from_utf8_lossy(&text).trim().to_owned()
        }
    }
    say!(out, "{:?} {:?}", f(1), f(b'Q'));
    assert_eq!(out, "\"a>\\u{1}\" \"a >Q\"");
}

#[test]
fn a_constant_text_out_of_a_node() {
    let mut out = String::new();
    #[derive(Clone, Copy)]
    enum X {
        None,
        In(u32),
        St(&'static str),
    }
    struct N {
        x: X,
        k: u8,
    }
    struct Tr {
        v: Vec<N>,
    }
    impl Tr {
        fn node(&self, i: usize) -> &N {
            &self.v[i]
        }
        fn add(&mut self, x: &'static str) -> usize {
            self.v.push(N { x: X::St(x), k: 1 });
            self.v.len() - 1
        }
    }
    fn base(t: &mut Tr, i: usize) -> Option<usize> {
        let X::St(text) = t.node(i).x else { return None };
        let last = text.rsplit("::").next()?;
        Some(t.add(last))
    }
    fn m(t: &mut Tr, i: usize) -> usize {
        match t.node(i).x {
            X::St(s) if s.len() > 3 => t.add(&s[1..]),
            X::St(s) => t.add(s),
            X::In(n) => {
                t.v[0].k += n as u8;
                0
            }
            X::None => 9,
        }
    }
    fn l(t: &mut Tr) -> usize {
        if let X::St(s) = t.v[0].x {
            t.v.clear();
            t.add(s)
        } else {
            7
        }
    }
    let mut t = Tr { v: vec![N { x: X::St("std::foo::bar"), k: 0 }, N { x: X::In(3), k: 0 }, N { x: X::None, k: 0 }] };
    let r = [base(&mut t, 0), base(&mut t, 1)];
    let q = [m(&mut t, 0), m(&mut t, 1), m(&mut t, 2), m(&mut t, 3)];
    let z = l(&mut t);
    say!(out, "{r:?} {q:?} {z} {}", {
        let mut o = String::new();
        for n in &t.v {
            if let X::St(s) = n.x {
                o.push_str(s);
            }
            o.push(44 as char);
        }
        o
    });
    assert_eq!(out, "[Some(3), None] [4, 0, 9, 5] 0 std::foo::bar,");
}

#[test]
fn a_constant_text_from_what_changes() {
    let mut out = String::new();
    struct Q {
        v: Vec<u8>,
    }
    fn name(q: &Q, i: usize) -> Option<&'static str> {
        match q.v.get(i)? {
            1 => Some("one"),
            2 => Some("two"),
            _ => None,
        }
    }
    fn all(q: &Q) -> &'static str {
        if q.v.len() > 2 { "many" } else { "few" }
    }
    fn go(q: &mut Q, i: usize) -> String {
        let c = name(q, i);
        let a = all(q);
        let d = name(q, 0).unwrap_or("");
        q.v.push(7);
        if c == Some("one") {
            q.v.clear();
            return format!("1{a}{d}");
        }
        match c {
            Some("two" | "x") => {
                q.v.push(2);
                format!("2{a}{d}")
            }
            Some(o) => o.to_string(),
            None => {
                q.v.pop();
                format!("-{a}{d}")
            }
        }
    }
    let mut q = Q { v: vec![1, 2, 3] };
    let r = [go(&mut q, 1), go(&mut q, 2), go(&mut q, 0), go(&mut q, 0)];
    say!(out, "{r:?} {:?}", q.v);
    assert_eq!(out, "[\"2manyone\", \"-manyone\", \"1manyone\", \"-few\"] []");
}

#[test]
fn constant_texts_in_a_list() {
    let mut out = String::new();
    struct Tr<'a> {
        i: &'a str,
        v: Vec<&'static str>,
    }
    impl Tr<'_> {
        fn add(&mut self, x: &'static str) -> usize {
            self.v.push(x);
            self.v.len() + self.i.len()
        }
    }
    fn f(t: &mut Tr<'_>, k: u8) -> usize {
        let s = if k == 0 { "zero::a" } else { "b" };
        let l = s.rsplit("::").next().unwrap();
        t.add(l) + t.add(s) + t.add("lit")
    }
    let mut t = Tr { i: "in", v: vec![] };
    let r = f(&mut t, 0) + f(&mut t, 1);
    say!(out, "{r} {:?}", t.v);
    assert_eq!(out, "33 [\"a\", \"zero::a\", \"lit\", \"b\", \"b\", \"lit\"]");
}

#[test]
fn no_bytes_at_all() {
    let mut out = String::new();
    struct N {
        i: Vec<u8>,
    }
    #[derive(Clone, Copy)]
    enum X {
        None,
        In(u32, u32),
        St(&'static str),
    }
    impl N {
        fn text(&self, x: X) -> &[u8] {
            match x {
                X::None => b"",
                X::In(a, l) => &self.i[a as usize..(a + l) as usize],
                X::St(s) => s.as_bytes(),
            }
        }
    }
    let n = N { i: vec![1, 2, 3] };
    say!(out, "{:?} {:?} {:?}", n.text(X::None), n.text(X::In(1, 2)), n.text(X::St("ab")));
    assert_eq!(out, "[] [2, 3] [97, 98]");
}

/// Bytes looked at, and a table with bytes of its own.
struct Piece<'a> {
    bytes: &'a [u8],
    at: usize,
}
struct Parts<'a> {
    pieces: Vec<Piece<'a>>,
    known: Vec<Option<u8>>,
}
#[derive(Default)]
struct Bytes {
    all: Vec<u8>,
}

fn cut(raw: &[u8]) -> Vec<Piece<'_>> {
    raw.chunks(2).enumerate().map(|(at, bytes)| Piece { bytes, at }).collect()
}

fn known<'a>(pieces: Vec<Piece<'a>>, table: &Bytes, most: usize) -> Result<Parts<'a>, String> {
    if table.all.len() > most {
        return Err(format!("{} are too many", table.all.len()));
    }
    let known = pieces.iter().map(|p| table.all.get(p.at).copied()).collect();
    Ok(Parts { pieces, known })
}

fn add(parts: Parts<'_>, table: &mut Bytes) -> usize {
    for (piece, known) in parts.pieces.iter().zip(&parts.known) {
        table.all.push(piece.bytes[0] + known.unwrap_or(100));
    }
    table.all.len()
}

#[test]
fn a_table_looked_at_and_then_changed() {
    let raw = [1, 2, 3, 4, 5];
    let mut table = Bytes::default();
    let first = known(cut(&raw), &table, 9).unwrap();
    // It looks at the bytes, and not at the table that changes below.
    assert_eq!(add(first, &mut table), 3);
    assert_eq!(table.all, [101, 103, 105]);
    let mut calls = 0;
    let mut most = || {
        calls += 1;
        calls + 2
    };
    let second = known(cut(&raw[1..]), &table, most()).unwrap();
    assert_eq!(second.pieces[1].bytes, [4, 5]);
    assert_eq!(add(second, &mut table), 5);
    assert_eq!(table.all, [101, 103, 105, 103, 107]);
    assert_eq!(known(cut(&raw), &table, most()).err().unwrap(), "5 are too many");
    assert_eq!(calls, 2);
}

#[test]
fn a_table_looked_at_and_changed_by_a_closure() {
    let mut table = Bytes::default();
    let mut check = |raws: [&[u8]; 2]| {
        let both = raws.map(|raw| known(cut(raw), &table, 9).unwrap());
        let mut lens = vec![];
        for parts in both {
            lens.push(add(parts, &mut table));
        }
        lens
    };
    assert_eq!(check([&[1, 2, 3], &[4]]), [2, 3]);
    assert_eq!(check([&[5], &[6, 7, 8]]), [4, 6]);
    assert_eq!(table.all, [101, 103, 104, 106, 107, 111]);
}

struct Seen<'a> {
    own: &'a Bytes,
    names: &'a [String],
}
impl<'a> From<&'a Bytes> for Seen<'a> {
    fn from(own: &'a Bytes) -> Self {
        Self { own, names: &[] }
    }
}
impl<'a> Seen<'a> {
    fn new(own: &'a Bytes, lists: &'a [Vec<String>], at: usize) -> Self {
        Self { own, names: lists.get(at).map_or(&[][..], Vec::as_slice) }
    }
    fn size(&self) -> usize {
        self.own.all.len() + self.names.iter().map(String::len).sum::<usize>()
    }
}

fn size_of(own: &Bytes) -> usize {
    Seen::from(own).size()
}

fn size_into(own: &Bytes) -> usize {
    let seen: Seen<'_> = own.into();
    seen.names.len() * 10 + seen.size()
}

#[test]
fn an_empty_list_kept_in_what_a_conversion_makes() {
    let own = Bytes { all: vec![1, 2] };
    assert_eq!((size_of(&own), size_into(&own)), (2, 2));
    let lists = [vec!["ab".to_owned(), "c".to_owned()], vec![]];
    let sizes: Vec<_> = (0..3).map(|at| Seen::new(&own, &lists, at).size()).collect();
    assert_eq!(sizes, [5, 2, 2]);
    let seen = Seen::new(&own, &lists, 7);
    assert!(seen.names.is_empty());
}
