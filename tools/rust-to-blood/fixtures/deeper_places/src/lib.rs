//! Structs with a `&mut` field inside other values, where a write could reach the wrong place.
pub struct Writer<'a> {
    log: &'a mut Vec<u32>,
    n: u32,
}

pub struct Pair<'a> {
    first: Writer<'a>,
    n: u32,
}

pub enum Found<'a> {
    One(Writer<'a>),
    Two(Writer<'a>, u32),
}

fn put(pair: &mut Pair<'_>) {
    pair.first.log.push(pair.n);
    pair.first.n += 1;
}

fn find(found: &mut Found<'_>) {
    match found {
        Found::One(w) => w.log.push(1),
        Found::Two(w, n) => w.log.push(*n),
    }
}

pub fn either(a: &mut Vec<u32>, b: &mut Vec<u32>, left: bool) {
    let mut found = if left { Found::One(Writer { log: a, n: 1 }) } else { Found::Two(Writer { log: b, n: 1 }, 2) };
    find(&mut found);
}

pub fn replaced<'a>(pair: &mut Pair<'a>, other: Writer<'a>) {
    pair.first = other;
    put(pair);
}

pub fn swapped<'a>(one: &mut Pair<'a>, two: &mut Pair<'a>) {
    std::mem::swap(one, two);
    put(one);
}

pub fn of_two(writers: &mut [Writer<'_>]) {
    for w in writers {
        w.log.push(w.n);
    }
}

pub fn two(a: &mut Vec<u32>, b: &mut Vec<u32>) {
    of_two(&mut [Writer { log: a, n: 1 }, Writer { log: b, n: 2 }]);
}

pub fn pushed<'a>(list: &mut Vec<Writer<'a>>, one: Writer<'a>) {
    list.push(one);
}

pub fn chosen<'a>(mut a: Pair<'a>, mut b: Pair<'a>, left: bool) {
    let pair = if left { &mut a } else { &mut b };
    put(pair);
}

pub fn chosen_itself<'a>(mut a: Writer<'a>, mut b: Writer<'a>, left: bool) {
    let writer = match left {
        true => &mut a,
        false => &mut b,
    };
    writer.log.push(1);
}

pub fn chosen_look<'a>(a: Pair<'a>, b: Pair<'a>, left: bool) -> usize {
    let pair = if left { &a } else { &b };
    pair.first.log.len()
}

pub fn given<'a, 'b>(a: &'b mut Pair<'a>, b: &'b mut Pair<'a>, left: bool) -> &'b mut Pair<'a> {
    if left { a } else { b }
}

pub fn from_a_function<'a>(mut a: Pair<'a>, mut b: Pair<'a>, left: bool) {
    put(given(&mut a, &mut b, left));
}

/// The call is written for each of the two.
pub fn by_an_argument<'a>(mut a: Pair<'a>, mut b: Pair<'a>, left: bool) {
    put(if left { &mut a } else { &mut b });
}

pub fn one_after_the_other<'a>(mut a: Pair<'a>, b: Pair<'a>) {
    put(&mut a);
    a = b;
    put(&mut a);
}

pub fn in_a_loop(logs: &mut [Vec<u32>]) {
    let mut list = Vec::new();
    for log in logs {
        list.push(Writer { log, n: 1 });
    }
    of_two(&mut list);
}

pub fn collected(logs: &mut [Vec<u32>]) {
    let mut list: Vec<_> = logs.iter_mut().map(|log| Writer { log, n: 1 }).collect();
    of_two(&mut list);
}

pub fn out_of_an_arm(found: &mut Found<'_>) {
    let mut writer = match found {
        Found::One(w) => Writer { log: &mut *w.log, n: 1 },
        Found::Two(w, n) => Writer { log: &mut *w.log, n: *n },
    };
    of_two(std::slice::from_mut(&mut writer));
}

pub fn last_of(logs: &mut [Vec<u32>]) {
    let mut last = None;
    for log in logs {
        last = Some(Found::One(Writer { log, n: 1 }));
    }
    if let Some(found) = &mut last {
        find(found);
    }
}

pub fn found_in(logs: &mut [Vec<u32>]) {
    if let Some(mut found) = logs.iter_mut().map(|log| Found::One(Writer { log, n: 1 })).last() {
        find(&mut found);
    }
}

pub fn exchanged<'a>(pair: &mut Pair<'a>, other: &'a mut Vec<u32>) {
    pair.first.log = other;
    put(pair);
}

pub fn kept<'a>(pair: &mut Pair<'a>, other: Writer<'a>) -> u32 {
    let old = std::mem::replace(&mut pair.first, other);
    put(pair);
    old.log.push(2);
    old.n
}

pub fn by_a_closure(pair: &mut Pair<'_>) {
    let mut f = |p: &mut Pair<'_>| put(p);
    f(pair);
}

pub struct Two<'a> {
    left: Writer<'a>,
    right: Writer<'a>,
}

fn both(two: &mut Two<'_>) {
    two.left.log.push(1);
    two.right.log.push(2);
}

pub fn side_by_side(a: &mut Vec<u32>, b: &mut Vec<u32>) {
    both(&mut Two { left: Writer { log: a, n: 1 }, right: Writer { log: b, n: 1 } });
}

pub fn side_later(a: &mut Vec<u32>, b: &mut Vec<u32>) {
    let left = Writer { log: a, n: 1 };
    let right = Writer { log: b, n: 1 };
    let mut two = Two { left, right };
    both(&mut two);
}

pub fn in_a_tuple(a: &mut Vec<u32>, b: &mut Vec<u32>) {
    let mut pair = (Writer { log: a, n: 1 }, Writer { log: b, n: 1 });
    of_pair(&mut pair);
}

fn of_pair(pair: &mut (Writer<'_>, Writer<'_>)) {
    pair.0.log.push(1);
    pair.1.log.push(2);
}

pub fn taken_apart(two: Two<'_>) {
    let Two { left, right } = two;
    left.log.push(1);
    right.log.push(2);
}

pub fn calls_it(a: &mut Vec<u32>, b: &mut Vec<u32>) {
    taken_apart(Two { left: Writer { log: a, n: 1 }, right: Writer { log: b, n: 1 } });
}

pub fn put_in<'a>(found: &mut Found<'a>, w: Writer<'a>) {
    *found = Found::One(w);
    find(found);
}

pub fn a_field_first<'a>(a: &mut Vec<u32>, b: &mut Vec<u32>) {
    let mut found = Found::One(Writer { log: a, n: 1 });
    find(&mut found);
    found = Found::One(Writer { log: b, n: 1 });
    find(&mut found);
}

enum Maybe<'a> {
    Without(u32),
    With(Writer<'a>),
}

fn count(m: &mut Maybe<'_>) -> u32 {
    match m {
        Maybe::Without(n) => *n,
        Maybe::With(w) => {
            w.log.push(1);
            w.n
        }
    }
}

pub fn without() -> u32 {
    count(&mut Maybe::Without(3))
}

pub fn named_by_a_pattern(two: &mut Two<'_>, first: bool) {
    let Two { left, right } = two;
    let one = if first { left } else { right };
    one.log.push(9);
}

/// The index changes after the struct was made.
fn at_an_index(logs: &mut [Vec<u32>]) {
    let mut i = 0;
    while i < logs.len() {
        let mut pair = Pair { first: Writer { log: &mut logs[i], n: 0 }, n: i as u32 };
        i += 1;
        put(&mut pair);
        pair.n = 7;
        put(&mut pair);
    }
}

fn early(pair: &mut Pair<'_>, x: Option<u32>) -> Option<u32> {
    put(pair);
    let x = x?;
    pair.n = x;
    put(pair);
    if x == 3 { return None } else { x.checked_sub(1).map(Some) }.and_then(|x| down(pair, x))
}

/// Calls itself.
fn down(pair: &mut Pair<'_>, x: Option<u32>) -> Option<u32> {
    let x = x?;
    pair.first.log.push(x * 100);
    if x == 0 { Some(pair.first.n) } else { down(pair, Some(x - 1)) }
}

fn taken(mut found: Option<Writer<'_>>) -> usize {
    let Some(w) = found.take() else { return 0 };
    w.log.push(w.n);
    w.log.len() + usize::from(found.is_none())
}

#[test]
fn indices() {
    let mut logs = vec![vec![], vec![5]];
    at_an_index(&mut logs);
    assert_eq!(logs, [vec![0, 7], vec![5, 1, 7]]);
}

#[test]
fn ways_out() {
    let mut log = vec![];
    let mut pair = Pair { first: Writer { log: &mut log, n: 0 }, n: 1 };
    assert_eq!(early(&mut pair, None), None);
    assert_eq!(early(&mut pair, Some(3)), None);
    assert_eq!(early(&mut pair, Some(2)), Some(5));
    assert_eq!(early(&mut pair, Some(0)), None);
    assert_eq!(log, [1, 1, 3, 3, 2, 100, 0, 2, 0]);
}

#[test]
fn an_option() {
    let mut log = vec![4];
    assert_eq!(taken(Some(Writer { log: &mut log, n: 9 })), 3);
    assert_eq!(log, [4, 9]);
}

fn put_and_count(pair: &mut Pair<'_>, more: u32) -> u32 {
    pair.first.log.push(pair.n + more);
    pair.first.n += more;
    pair.first.n
}

pub fn by_an_argument_twice<'a>(mut a: Pair<'a>, mut b: Pair<'a>, left: bool) -> (u32, u32, u32) {
    let one = put_and_count(if left { &mut a } else { &mut b }, 5);
    let two = put_and_count(if left { &mut b } else { &mut a }, one);
    put(&mut a);
    (one, two, a.first.n * 100 + b.first.n)
}

#[test]
fn each_call_reaches_its_own() {
    for (left, x, y) in [(true, vec![9, 3], vec![9]), (false, vec![9], vec![9, 4])] {
        let (mut a, mut b) = (vec![9], vec![9]);
        let pair = |log, n| Pair { first: Writer { log, n }, n };
        by_an_argument(pair(&mut a, 3), pair(&mut b, 4), left);
        assert_eq!((a, b), (x, y));
    }
    for (left, x, y, found) in [
        (true, vec![8, 3], vec![12], (8, 12, 912)),
        (false, vec![12, 3], vec![9], (9, 12, 1309)),
    ] {
        let (mut a, mut b) = (vec![], vec![]);
        let one = Pair { first: Writer { log: &mut a, n: 3 }, n: 3 };
        let two = Pair { first: Writer { log: &mut b, n: 4 }, n: 4 };
        let got = by_an_argument_twice(one, two, left);
        assert_eq!((a, b, got), (x, y, found));
    }
}
