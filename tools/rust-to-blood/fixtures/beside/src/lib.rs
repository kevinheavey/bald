//! More structs with `&mut` fields: which place each one refers to, and texts
//! of constants that are kept in a struct.

#[derive(Default)]
struct State {
    n: u32,
    list: Vec<u32>,
}
struct Two<'a> {
    a: &'a mut u32,
    b: &'a mut State,
    own: u32,
}
struct Cells<'a> {
    row: &'a mut [u32],
    at: usize,
}
struct Wrap<'a>(&'a mut Vec<u32>);
#[derive(Clone, Copy, PartialEq, Debug)]
enum Word {
    Fixed(&'static str),
    Num(u32),
}
#[derive(Clone, Copy, PartialEq, Debug)]
struct Label {
    word: Word,
    tag: &'static str,
    n: u32,
}
struct Words {
    list: Vec<Label>,
    text: String,
}

impl<'a> Two<'a> {
    fn new(a: &'a mut u32, b: &'a mut State) -> Self {
        *a += 1;
        Two { a, b, own: 0 }
    }
    fn with(mut self, own: u32) -> Self {
        self.own = own;
        self.b.n += own;
        self
    }
    fn go(&mut self, k: u32) -> u32 {
        *self.a += k;
        self.b.list.push(*self.a);
        self.own += 1;
        self.look()
    }
    fn look(&self) -> u32 {
        *self.a * 1000 + self.b.n * 10 + self.own
    }
    fn done(self) -> u32 {
        self.b.n = 77;
        *self.a + self.own
    }
}
trait Bump {
    fn bump(&mut self) -> u32;
    fn twice(&mut self) -> u32 {
        self.bump();
        self.bump()
    }
}
impl Bump for Two<'_> {
    fn bump(&mut self) -> u32 {
        *self.a += 10;
        *self.a
    }
}
impl Cells<'_> {
    fn set(&mut self, v: u32) -> bool {
        if self.at >= self.row.len() {
            return false;
        }
        self.row[self.at] = v;
        self.at += 1;
        true
    }
}
impl Wrap<'_> {
    fn add(&mut self, v: u32) {
        self.0.push(v);
    }
}
impl Words {
    fn word(&mut self, k: u32) -> &'static str {
        self.text.push('w');
        if k == 0 { "zero" } else { "some" }
    }
    fn copy(&mut self, i: usize) -> usize {
        let l = self.list[i];
        self.list.push(Label { n: l.n + 1, ..l });
        self.list.len() - 1
    }
    fn name(&self, w: Word) -> &str {
        match w {
            Word::Fixed(s) => s,
            Word::Num(_) => &self.text,
        }
    }
}
fn drive<T: Bump>(t: &mut T) -> u32 {
    t.twice()
}

#[test]
fn two_fields() {
    let (mut a, mut b) = (1, State::default());
    let mut t = Two::new(&mut a, &mut b).with(3);
    assert_eq!(t.go(5), 7034);
    assert_eq!(drive(&mut t), 27);
    let r = &mut t;
    r.own = 9;
    assert_eq!(r.look(), 27039);
    assert_eq!(t.done(), 36);
    assert_eq!((a, b.n, b.list), (27, 77, vec![7]));
}
#[test]
fn in_turn() {
    let (mut a, mut x, mut y) = (0, State::default(), State::default());
    {
        let mut t = Two::new(&mut a, &mut x);
        t.go(1);
    }
    let mut t = Two::new(&mut a, &mut y);
    t.go(2);
    assert_eq!((x.list, y.list, a), (vec![2], vec![5], 5));
}
#[test]
fn in_a_loop() {
    let mut states = vec![State::default(), State::default(), State::default()];
    let mut total = 0;
    let mut i = 0;
    while i < 3 {
        let mut t = Two::new(&mut total, &mut states[i]);
        i += 1;
        if i == 2 {
            continue;
        }
        t.go(i as u32);
        t.b.n = i as u32;
    }
    for (k, s) in states.iter_mut().enumerate() {
        let mut t = Two { a: &mut total, b: s, own: 0 };
        t.go(k as u32);
    }
    assert_eq!(states.iter().map(|s| s.n).collect::<Vec<_>>(), [1, 0, 3]);
    assert_eq!(states.iter().map(|s| s.list.clone()).collect::<Vec<_>>(), [vec![2, 7], vec![8], vec![7, 10]]);
}
#[test]
fn kept_in_an_option() {
    let (mut a, mut b) = (4, State::default());
    let mut kept = if a > 2 { Some(Two { a: &mut a, b: &mut b, own: 1 }) } else { None };
    if let Some(t) = &mut kept {
        t.go(1);
    }
    if let Some(mut t) = kept {
        t.go(1);
    }
    assert_eq!((a, b.list), (6, vec![5, 6]));
}
#[test]
fn slices() {
    let mut v = [0; 6];
    let (lo, hi) = (1, 4);
    let mut c = Cells { row: &mut v[lo..hi], at: 0 };
    let mut n = 1;
    while c.set(n) {
        n += 1;
    }
    assert_eq!(v, [0, 1, 2, 3, 0, 0]);
    let mut list = vec![];
    let mut w = Wrap(&mut list);
    w.add(1);
    w.0.push(2);
    [3, 4].iter().for_each(|&x| w.0.push(x));
    assert_eq!(list, [1, 2, 3, 4]);
}
#[test]
fn static_texts() {
    let mut w = Words { list: vec![Label { word: Word::Fixed("a"), tag: "t", n: 0 }], text: String::new() };
    let word = w.word(0);
    let other = w.word(1);
    let i = w.copy(0);
    let last = w.list[i];
    w.list[i].tag = word;
    w.list[0] = w.list[i];
    assert_eq!((word, other, i, last.tag), ("zero", "some", 1, "t"));
    assert_eq!(w.list[0], Label { word: Word::Fixed("a"), tag: "zero", n: 1 });
    assert_eq!(w.name(last.word), "a");
    assert_eq!(w.name(Word::Num(1)), "ww");
    assert_eq!(format!("{:?}", w.list[0]), "Label { word: Fixed(\"a\"), tag: \"zero\", n: 1 }");
    let many = [last; 3];
    assert_eq!(many[2], last);
}

struct Steps<'a> {
    list: &'a mut Vec<u32>,
    step: fn(&mut Steps<'a>, u32),
    made: u32,
}
impl<'a> Steps<'a> {
    fn new(list: &'a mut Vec<u32>, step: fn(&mut Steps<'a>, u32)) -> Self {
        Steps { list, step, made: 0 }
    }
    /// Set a part aside while `f` runs.
    fn apart<T>(&mut self, f: impl FnOnce(&mut Steps<'a>) -> T) -> (T, u32) {
        let made = std::mem::take(&mut self.made);
        let value = f(self);
        (value, std::mem::replace(&mut self.made, made))
    }
}
fn down(s: &mut Steps<'_>, n: u32) {
    s.list.push(n);
    s.made += 1;
    if n > 0 {
        (s.step)(s, n - 1);
    }
}
#[test]
fn function_pointers() {
    let mut list = vec![];
    let mut s = Steps::new(&mut list, down);
    (s.step)(&mut s, 2);
    let inner = s.apart(|s| {
        down(s, 1);
        s.list.len()
    });
    assert_eq!((inner, s.made), ((5, 2), 3));
    assert_eq!(list, [2, 1, 0, 1, 0]);
}
