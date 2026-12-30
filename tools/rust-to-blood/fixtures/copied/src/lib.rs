//! Values that Rust copies into an argument, while another argument changes the place they are in.

use std::cell::Cell;

#[derive(Clone, Copy, Debug, PartialEq, Default)]
pub struct Point {
    x: u32,
    y: u32,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Kind {
    Small(u32),
    Large { size: u32 },
}
#[derive(Clone, Copy, Debug)]
pub struct Reader<'a> {
    text: &'a str,
    at: usize,
}
#[derive(Debug, Clone)]
pub struct World {
    here: Point,
    all: Vec<Point>,
    kind: Kind,
    last: Option<Point>,
    pair: (u32, u32),
    list: [u32; 2],
}

const START: Point = Point { x: 3, y: 4 };

fn world() -> World {
    World { here: START, all: vec![START; 2], kind: Kind::Small(1), last: Some(START), pair: (1, 2), list: [3, 4] }
}
fn next(x: &mut u32) -> u32 {
    *x += 1;
    *x
}

impl Point {
    fn step(&mut self) -> u32 {
        self.x += 1;
        self.x
    }
    fn plus(self, k: u32) -> u32 {
        self.x + k
    }
    fn clears(self, world: &mut World) -> u32 {
        world.here.x = 0;
        self.x
    }
}
impl<'a> Reader<'a> {
    fn skip(&mut self) -> usize {
        self.at += 1;
        self.at
    }
    fn until(self, end: usize) -> &'a str {
        &self.text[self.at..end]
    }
    fn restart(&mut self, old: Reader<'a>) -> &'a str {
        self.at = 0;
        old.until(4)
    }
}

// A later argument changes it before the call.

fn point(p: Point, k: u32) -> u32 {
    p.x * 100 + k
}
fn list(p: [u32; 2], k: u32) -> u32 {
    p[0] * 100 + k
}
fn pair(p: (u32, u32), k: u32) -> u32 {
    p.0 * 100 + k
}
fn kind(p: Kind, k: u32) -> u32 {
    match p {
        Kind::Small(x) => x * 100 + k,
        Kind::Large { size } => size * 1000 + k,
    }
}
fn maybe(p: Option<Point>, k: u32) -> u32 {
    p.map_or(0, |p| p.x * 100) + k
}
fn enlarge(kind: &mut Kind) -> u32 {
    *kind = Kind::Large { size: 7 };
    2
}
fn forget(p: &mut Option<Point>) -> u32 {
    *p = None;
    3
}
fn move_first(all: &mut [Point]) -> u32 {
    all[0].x += 5;
    1
}

#[test]
fn changed_by_a_later_argument() {
    let mut p = START;
    assert_eq!(point(p, next(&mut p.x)), 304);
    assert_eq!(point(p, p.step()), 405);
    assert_eq!(p.plus(p.step()), 11);
    let (mut l, mut two, mut k, mut m) = ([3, 4], (3, 4), Kind::Small(3), Some(START));
    assert_eq!(list(l, next(&mut l[0])), 304);
    assert_eq!(pair(two, next(&mut two.0)), 304);
    assert_eq!(kind(k, enlarge(&mut k)), 302);
    assert_eq!(maybe(m, forget(&mut m)), 303);
    let mut all = vec![START; 2];
    let i = 0;
    assert_eq!(point(all[i * 2], move_first(&mut all)), 301);
    assert_eq!(all[i].plus(move_first(&mut all)), 9);
}

// The function that takes it changes the place that it was in.

impl World {
    fn put(&mut self, p: Point) -> u32 {
        self.here.x += 1;
        self.all[0].x += 2;
        p.x * 10 + self.here.x
    }
    fn set_list(&mut self, l: [u32; 2]) -> u32 {
        self.list[0] = 9;
        l[0]
    }
    fn set_pair(&mut self, p: (u32, u32)) -> u32 {
        self.pair = (8, 8);
        p.0 + p.1
    }
    fn set_kind(&mut self, k: Kind) -> u32 {
        self.kind = Kind::Large { size: 6 };
        kind(k, 0)
    }
    fn set_last(&mut self, p: Option<Point>) -> u32 {
        self.last = None;
        p.map_or(0, |p| p.x)
    }
    fn clear(&mut self, p: Point) -> u32 {
        self.all.clear();
        p.x
    }
    fn reset(&mut self, p: Point) -> Point {
        self.here = Point::default();
        p
    }
    fn swap(&mut self, a: Point, b: Point) {
        self.here = b;
        self.all[1] = a;
    }
}

#[test]
fn changed_by_a_method() {
    let mut w = world();
    assert_eq!(w.put(w.here), 34);
    assert_eq!(w.put(w.all[0]), 55);
    assert_eq!(w.set_list(w.list), 3);
    assert_eq!(w.set_pair(w.pair), 3);
    assert_eq!(w.set_kind(w.kind), 100);
    assert_eq!(w.set_last(w.last), 3);
    assert_eq!(w.reset(w.here), Point { x: 5, y: 4 });
    w.swap(w.here, w.all[0]);
    assert_eq!((w.here.x, w.all[1].x), (7, 0));
    assert_eq!(w.here.clears(&mut w), 7);
    assert_eq!(w.clear(w.all[0]), 7);
    assert_eq!((w.list, w.pair, w.last, w.all.len()), ([9, 4], (8, 8), None, 0));
}

fn far(p: Point, to: &mut Point) -> u32 {
    to.x = 70;
    p.x
}
fn ends(l: [u32; 2], to: &mut [u32; 2]) -> u32 {
    to[1] = 70;
    l[1]
}
fn kept(p: Point, all: &mut Vec<Point>) -> u32 {
    all[0].x = 70;
    all.push(p);
    p.x
}
fn shared(p: Point, to: &Cell<Point>) -> u32 {
    to.set(Point { x: 9, y: 9 });
    p.x
}
fn then(p: Point, mut f: impl FnMut()) -> u32 {
    f();
    p.x
}
fn then_dyn(p: Point, f: &mut dyn FnMut()) -> u32 {
    f();
    p.x
}

#[test]
fn changed_by_a_function() {
    let mut p = START;
    assert_eq!(far(p, &mut p), 3);
    let r = &mut p;
    assert_eq!(far(*r, r), 70);
    let mut l = [1, 2];
    assert_eq!(ends(l, &mut l), 2);
    let mut all = vec![START; 2];
    assert_eq!((kept(all[0], &mut all), all[2]), (3, START));
    let cell = Cell::new(START);
    assert_eq!(shared(cell.get(), &cell), 3);
    p = START;
    assert_eq!((then(p, || p.x += 6), p.x), (3, 9));
    assert_eq!((then_dyn(p, &mut || p.x += 6), p.x), (9, 15));
    let through: fn(Point, &mut Point) -> u32 = far;
    assert_eq!(through(p, &mut p), 15);
}

pub trait Moves {
    fn go(&self, p: Point, to: &mut Point) -> u32;
}
impl Moves for Point {
    fn go(&self, p: Point, to: &mut Point) -> u32 {
        to.x = 5;
        p.x * self.y
    }
}
fn by_dyn(m: &dyn Moves, w: &mut World) -> u32 {
    m.go(w.here, &mut w.here) + m.go(w.here, &mut w.all[0])
}
fn by_type<M: Moves>(m: &M, w: &mut World) -> u32 {
    m.go(w.here, &mut w.here)
}

#[test]
fn changed_through_a_trait() {
    let mut w = world();
    assert_eq!(by_dyn(&START, &mut w), 32);
    assert_eq!(by_type(&START, &mut w), 20);
}

fn part<'a>(r: Reader<'a>, end: usize) -> &'a str {
    &r.text[r.at..end]
}

#[test]
fn with_a_reference() {
    let text = String::from("abcdef");
    let mut r = Reader { text: &text, at: 1 };
    assert_eq!(part(r, r.skip() + 2), "bcd");
    assert_eq!(r.until(r.skip() + 1), "cd");
    assert_eq!(r.restart(r), "d");
}

// An array that an iterator takes is a copy too.

fn numbered(w: &mut World) -> usize {
    let mut sum = 0;
    for (i, x) in w.list.into_iter().enumerate() {
        w.list[1] = 50;
        sum = sum * 10 + x as usize + i;
    }
    sum
}
fn over_all(w: &mut World) -> u32 {
    let mut sum = 0;
    for x in w.list {
        w.set_list([0, 0]);
        w.list = [x, 60];
        sum = sum * 10 + x;
    }
    sum
}
fn kept_items(w: &mut World) -> [Option<u32>; 2] {
    let mut items = w.list.into_iter().rev();
    w.list = [70, 80];
    [items.next(), items.next()]
}
fn mapped(w: &mut World) -> [u32; 2] {
    w.list.map(|x| {
        w.list[1] += 7;
        x + 1
    })
}
fn both_changed(mut list: Vec<u32>) -> (u32, Vec<u32>) {
    let mut sum = 0;
    for x in list {
        list = vec![x, 4];
        sum = sum * 10 + list.iter().sum::<u32>();
    }
    list = vec![sum];
    (sum, list)
}
/// Nothing changes the array while it is looked at.
fn only_beside(w: &mut World) -> u32 {
    for x in w.list {
        w.pair.0 += x;
    }
    w.pair.0
}

#[test]
fn items_of_an_array() {
    let mut w = world();
    assert_eq!((numbered(&mut w), w.list), (35, [3, 50]));
    w.list = [3, 4];
    assert_eq!((over_all(&mut w), w.list), (34, [4, 60]));
    assert_eq!(kept_items(&mut w), [Some(60), Some(4)]);
    assert_eq!((mapped(&mut w), w.list), ([71, 81], [70, 94]));
    assert_eq!(both_changed(vec![1, 2, 3]), (567, vec![567]));
    assert_eq!(only_beside(&mut w), 165);
}

// A copy that is changed leaves the place it came from as it was.

fn below(list: &mut [u32; 2]) -> u32 {
    list[0] -= 1;
    list[0]
}

#[test]
fn a_block_gives_a_copy() {
    let mut w = world();
    assert_eq!((below(&mut { w.list }), w.list), (2, [3, 4]));
    let here = &mut { w.here };
    here.x = 70;
    assert_eq!((here.x, w.here.x), (70, 3));
    assert_eq!(({ w.here }.step(), w.here.x), (4, 3));
    for x in &mut { w.list } {
        *x = 0;
    }
    assert_eq!(({ w.last }.take(), w.last), (Some(START), Some(START)));
    let list = &{ w.list };
    w.list[0] = 80;
    assert_eq!((list[0], w.list), (3, [80, 4]));
}

#[test]
fn a_closure_changes_its_own() {
    let mut p = START;
    let mut steps = move || {
        p.x += 2;
        p.x
    };
    assert_eq!((steps(), steps(), p.x), (5, 7, 3));
    let mut pair = (1, 2, [3, 4]);
    let sum = move || pair.0 + pair.2[1];
    pair.0 = 90;
    pair.2[1] = 90;
    assert_eq!((sum(), pair.0), (5, 90));
}

/// The rest of it can't be copied.
pub fn part_of_more() -> (u32, u32) {
    let mut w = world();
    let mut steps = move || {
        w.here.x += 1;
        w.here.x
    };
    (steps(), steps())
}

#[test]
fn a_closure_keeps_what_it_borrows() {
    let (one, two) = (vec![1u32, 2], vec![3u32, 4, 5]);
    let mut list = &one;
    let sum = || list.iter().sum::<u32>();
    list = &two;
    assert_eq!((sum(), list.len()), (3, 3));
    let mut all = Vec::new();
    for _ in 0..2 {
        let last = |by: u32| list[list.len() - 1] * by;
        list = if list.len() == 3 { &one } else { &two };
        all.push(last(10));
    }
    assert_eq!(all, [50, 20]);
}

pub struct Seen<'a> {
    list: &'a [u32],
    turns: u32,
}

pub fn through_a_part(other: &[u32]) -> usize {
    let list = [1, 2, 3];
    let mut seen = Seen { list: &list, turns: 1 };
    let len = || seen.list.len();
    seen.list = other;
    seen.turns += 1;
    len() + seen.turns as usize
}

pub fn beside_a_part() -> u32 {
    let list = [1, 2, 3];
    let mut seen = Seen { list: &list, turns: 1 };
    let sum = || seen.list.iter().sum::<u32>();
    seen.turns += 1;
    sum() + seen.turns
}

#[test]
fn a_part_beside_a_reference() {
    assert_eq!(beside_a_part(), 8);
}

impl Seen<'_> {
    /// The closure is gone before the list changes.
    fn turn(&mut self) -> bool {
        let ends = [1u32, 3].iter().any(|x| self.list.last() == Some(x));
        self.list = &self.list[1..];
        self.turns += 1;
        ends
    }
}

#[test]
fn a_closure_that_is_used_up() {
    let mut seen = Seen { list: &[1, 2, 3], turns: 0 };
    assert_eq!((seen.turn(), seen.turn(), seen.list, seen.turns), (true, true, &[3][..], 2));
}

#[test]
fn a_kept_look_ahead() {
    let (one, two) = (vec![1u32, 2], vec![3u32, 4, 5]);
    let mut list = &one;
    let mut items = list.iter().map(|x| x * 10).peekable();
    assert_eq!(items.peek(), Some(&10));
    list = &two;
    assert_eq!((items.sum::<u32>(), list.len()), (30, 3));
}
