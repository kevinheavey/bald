//! Iterators inside a `Result`, an `Option` or a tuple.
use std::cell::Cell;

#[derive(Debug, PartialEq)]
pub enum Bad {
    Short(usize),
    Zero { at: usize },
    Text(String),
}
impl From<String> for Bad {
    fn from(text: String) -> Self {
        Bad::Text(text)
    }
}

fn byte(data: &[u8], at: usize) -> Result<usize, Bad> {
    data.get(at).map(|&b| b as usize).ok_or(Bad::Short(at))
}

/// Each command is its length, with itself, and its bytes.
fn commands(data: &[u8]) -> Result<impl Iterator<Item = (usize, &[u8])>, Bad> {
    let count = byte(data, 0)?;
    let mut at = 1;
    for _ in 0..count {
        let size = byte(data, at)?;
        if size == 0 {
            return Err(Bad::Zero { at });
        }
        byte(data, at + size - 1)?;
        at += size;
    }
    let (mut left, mut from) = (count, 1);
    Ok(std::iter::from_fn(move || {
        if left == 0 {
            return None;
        }
        left -= 1;
        let start = from;
        from += data[from] as usize;
        Some((start, &data[start + 1..from]))
    }))
}

fn sizes(data: &[u8], least: usize) -> Option<impl Iterator<Item = usize> + '_> {
    let limit = data.len();
    Some(commands(data).ok()?.filter_map(move |(at, bytes)| {
        if at >= limit {
            return None;
        }
        (bytes.len() >= least).then_some(bytes.len())
    }))
}

/// One of two iterators, as `Option`s of which one is `None`.
struct Marked {
    all: Vec<u32>,
    odd: Vec<usize>,
    even: Vec<usize>,
    whole: bool,
}

impl Marked {
    fn rest(&self) -> impl ExactSizeIterator<Item = (u32, bool)> + '_ {
        self.all[1..].iter().map(|&x| (x, self.whole))
    }
    fn items(&self) -> impl Iterator<Item = u32> + '_ {
        (0..self.all.len()).map(|at| self.all[at])
    }
    fn marked(&self) -> impl Iterator<Item = u32> + '_ {
        let named = self.odd.iter().filter(|&&at| at < 9).map(|at| *at).chain(self.even.iter().copied());
        let (all, named) = if self.whole { (Some(self.items()), None) } else { (None, Some(named)) };
        let named = named.into_iter().flatten().map(|at| self.all[at] + 100);
        all.into_iter().flatten().chain(named).filter(|x| x % 5 != 0)
    }
}

#[test]
fn one_of_two() {
    let mut marked = Marked { all: vec![1, 2, 5, 6], odd: vec![1, 20, 3], even: vec![0, 2], whole: true };
    assert_eq!(marked.marked().collect::<Vec<_>>(), [1, 2, 6]);
    assert!(marked.marked().any(|x| x == 6) && !marked.marked().any(|x| x > 100));
    assert_eq!((marked.rest().len(), marked.rest().next()), (3, Some((2, true))));
    marked.whole = false;
    assert_eq!(marked.marked().collect::<Vec<_>>(), [102, 106, 101]);
    assert_eq!((marked.marked().next(), marked.marked().count()), (Some(102), 3));
}

struct Word<'a> {
    text: &'a [u8],
}

impl<'a> Word<'a> {
    fn first(&self) -> Option<&'a u8> {
        self.text.first()
    }
}

#[test]
fn iterators_of_parts() {
    let words = |start: usize| -> (Vec<u8>, usize) {
        let mut words = Vec::new();
        words.extend([b"ab".as_slice(), b"", b"cd"].map(|text| Word { text }));
        let mut left = words[start..].iter();
        let mut firsts = Vec::new();
        while let Some(word) = left.next() {
            firsts.extend(word.first());
        }
        (firsts, words[start..].iter().filter_map(|w| w.first()).peekable().count())
    };
    assert_eq!((words(0), words(1), words(3)), ((b"ac".to_vec(), 2), (b"c".to_vec(), 1), (vec![], 0)));
}

const GOOD: [u8; 8] = [3, 3, 7, 8, 1, 3, 9, 9];
const SHORT: [u8; 4] = [2, 1, 4, 0];
const ZERO: [u8; 4] = [2, 1, 0, 0];

fn total(data: &[u8]) -> Result<usize, Bad> {
    let mut sum = 0;
    for (at, bytes) in commands(data)? {
        sum += at * 100 + bytes.iter().map(|&b| b as usize).sum::<usize>();
    }
    Ok(sum)
}

fn first_long(data: &[u8]) -> Option<usize> {
    let (at, _) = commands(data).ok()?.find(|(_, bytes)| bytes.len() > 1)?;
    Some(at)
}

fn two(data: &[u8]) -> Result<(usize, usize), Bad> {
    let mut all = commands(data)?;
    let first = all.next().map_or(0, |c| c.0);
    let second = all.next().map_or(0, |c| c.0);
    Ok((first + all.count() * 10, second))
}

#[test]
fn asked() {
    assert_eq!(total(&GOOD), Ok(100 + 15 + 400 + 500 + 18));
    assert_eq!(
        (total(&SHORT), total(&ZERO), total(&[])),
        (Err(Bad::Short(5)), Err(Bad::Zero { at: 2 }), Err(Bad::Short(0)))
    );
    assert_eq!((first_long(&GOOD), first_long(&[1, 1]), first_long(&ZERO)), (Some(1), None, None));
    assert_eq!((two(&GOOD), two(&ZERO)), (Ok((11, 4)), Err(Bad::Zero { at: 2 })));
}

/// The error of each way to turn it into another, and what is written down on the way.
fn told(data: &[u8], seen: &Cell<u32>) -> Result<usize, String> {
    let all = commands(data).map_err(|bad| {
        seen.set(seen.get() + 1);
        format!("{bad:?}")
    })?;
    seen.set(seen.get() + 10);
    Ok(all.count())
}
fn into(data: &[u8]) -> Result<usize, Bad> {
    let all = commands(data).map_err(|_| "no commands".to_string())?;
    Ok(all.count())
}
fn missing(data: &[u8]) -> Result<Vec<usize>, String> {
    Ok(sizes(data, 1).ok_or("no sizes")?.collect())
}
fn later(data: &[u8], seen: &Cell<u32>) -> Result<Vec<usize>, String> {
    let all = sizes(data, 0).ok_or_else(|| {
        seen.set(seen.get() + 100);
        format!("{} bytes", data.len())
    })?;
    Ok(all.map(|n| n * 2).collect())
}
#[test]
fn other_errors() {
    let seen = Cell::new(0);
    assert_eq!((told(&GOOD, &seen), told(&ZERO, &seen)), (Ok(3), Err("Zero { at: 2 }".to_string())));
    assert_eq!((into(&GOOD), into(&ZERO)), (Ok(3), Err(Bad::Text("no commands".to_string()))));
    assert_eq!((missing(&GOOD), missing(&SHORT)), (Ok(vec![2, 2]), Err("no sizes".to_string())));
    assert_eq!((later(&GOOD, &seen), later(&SHORT, &seen)), (Ok(vec![4, 0, 4]), Err("4 bytes".to_string())));
    assert_eq!(seen.get(), 111);
}

/// The jump out of the `else` leaves the loop in `commands` too.
fn counted(files: &[&[u8]]) -> (usize, usize) {
    let (mut all, mut bad) = (0, 0);
    for file in files {
        let Ok(commands) = commands(file) else {
            bad += 1;
            continue;
        };
        all += commands.count();
        if bad == 2 {
            break;
        }
    }
    (all, bad)
}
fn or_zero(data: &[u8]) -> usize {
    let Some(mut all) = sizes(data, 0) else { return 0 };
    all.next().unwrap_or(77) + all.sum::<usize>() * 10
}
#[test]
fn let_else() {
    assert_eq!(counted(&[&GOOD, &ZERO, &[1, 1], &SHORT, &GOOD, &GOOD]), (7, 2));
    assert_eq!((or_zero(&GOOD), or_zero(&SHORT), or_zero(&[0])), (22, 0, 77));
}

fn picked(data: &[u8]) -> Result<u32, u32> {
    let mut n = 1;
    if let Some(all) = sizes(data, 1) {
        for size in all {
            n += size as u32;
        }
        if n > 4 {
            return Ok(n);
        }
    } else {
        n = 50;
    }
    Err(n)
}
fn plain(data: &[u8]) -> usize {
    match sizes(data, 0) {
        Some(all) => all.count(),
        None => 9,
    }
}
#[test]
fn matched() {
    assert_eq!((plain(&GOOD), plain(&ZERO)), (3, 9));
    assert_eq!((picked(&GOOD), picked(&ZERO), picked(&[1, 2, 5])), (Ok(5), Err(50), Err(2)));
}

fn has_long(data: &[u8], limits: &[usize]) -> bool {
    sizes(data, 1).is_some_and(|mut all| all.any(|n| limits.iter().any(|&limit| n >= limit)))
}
#[test]
fn asked_whether() {
    assert!(has_long(&GOOD, &[5, 2]) && !has_long(&GOOD, &[3]) && !has_long(&ZERO, &[0]));
    assert!(commands(&GOOD).is_ok() && commands(&ZERO).is_err() && sizes(&SHORT, 0).is_none());
    assert_eq!(sizes(&GOOD, 0).map(|all| all.collect::<Vec<_>>()), Some(vec![2, 0, 2]));
    assert_eq!(sizes(&ZERO, 0).map(|all| all.count()), None);
    assert_eq!(commands(&GOOD).unwrap().last(), Some((5, &[9, 9][..])));
}
#[test]
#[should_panic(expected = "called `Result::unwrap()` on an `Err` value: Zero { at: 2 }")]
fn unwrapped() {
    assert_eq!(commands(&ZERO).unwrap().count(), 0);
}
#[test]
#[should_panic(expected = "sizes of a short one")]
fn expected() {
    assert_eq!(sizes(&SHORT, 1).expect("sizes of a short one").count(), 0);
}

struct Table {
    name: String,
    rows: Vec<(u32, String)>,
}
impl Table {
    fn into_rows(self) -> (String, impl Iterator<Item = (u32, String)>) {
        (self.name, self.rows.into_iter().map(|(n, text)| (n + 1, text)))
    }
}
fn indexed(data: &[u8]) -> Option<(usize, impl Iterator<Item = usize>)> {
    let count = byte(data, 0).ok()?;
    let mut last = 0;
    let items = (0..count).map_while(move |i| {
        last += *data.get(i + 1)? as usize;
        Some(last)
    });
    Some((count, items))
}
fn items(data: &[u8]) -> Option<impl Iterator<Item = usize>> {
    indexed(data).map(|(_, items)| items)
}
fn complete(data: &[u8]) -> Option<bool> {
    let (count, items) = indexed(data)?;
    Some(items.count() == count)
}
#[test]
fn in_tuples() {
    let table = Table { name: "t".into(), rows: vec![(1, "a".into()), (2, "b".into())] };
    let (name, rows) = table.into_rows();
    let rows: Vec<_> = rows.collect();
    assert_eq!((name.as_str(), rows), ("t", vec![(2, "a".to_string()), (3, "b".to_string())]));
    let (_, rows) = Table { name: "u".into(), rows: vec![(8, "c".into())] }.into_rows();
    assert_eq!(rows.map(|r| r.0).sum::<u32>(), 9);
    assert_eq!((complete(&[2, 1, 1]), complete(&[3, 1, 1]), complete(&[])), (Some(true), Some(false), None));
    assert_eq!(items(&[3, 5, 6]).unwrap().collect::<Vec<_>>(), [5, 11]);
    assert!(items(&[]).is_none());
}

fn listed(files: &[&[u8]], stop: usize) -> Vec<usize> {
    let mut all = Vec::new();
    for file in files {
        for size in sizes(file, 1).into_iter().flatten() {
            if size == stop {
                break;
            }
            if size == stop + 1 {
                return all;
            }
            all.push(size);
        }
        all.push(100);
    }
    all
}
#[test]
fn if_it_is_there() {
    let files: [&[u8]; 4] = [&GOOD, &ZERO, &[2, 2, 1, 4, 1, 1, 1], &GOOD];
    assert_eq!(listed(&files, 9), [2, 2, 100, 100, 1, 3, 100, 2, 2, 100]);
    assert_eq!(listed(&files, 3), [2, 2, 100, 100, 1, 100, 2, 2, 100]);
    assert_eq!(listed(&files, 2), [100, 100, 1]);
}

/// The one command, whose bytes are kept in a pair.
fn only(data: &[u8]) -> Option<(usize, &[u8])> {
    let mut found = None;
    for (at, bytes) in commands(data).ok()? {
        if found.replace((at, bytes)).is_some() {
            return None;
        }
    }
    found
}
#[test]
fn replaced() {
    assert_eq!((only(&[1, 2, 6]), only(&GOOD), only(&ZERO)), (Some((1, &[6][..])), None, None));
    let (one, two) = ([1u8, 2], [3u8]);
    let mut kept = (1, &one[..]);
    let old = std::mem::replace(&mut kept, (2, &two[..]));
    assert_eq!((old, kept), ((1, &one[..]), (2, &two[..])));
    let mut perhaps = Some(kept);
    let taken = perhaps.take();
    assert_eq!((taken, perhaps), (Some((2, &two[..])), None));
}

// Refused.
pub fn chosen(data: &[u8]) -> String {
    match commands(data) {
        Ok(all) => {
            let ats: Vec<String> = all.map(|(at, _)| at.to_string()).collect();
            ats.join("+")
        }
        Err(Bad::Text(text)) => text,
        Err(bad) => format!("{bad:?}"),
    }
}
pub fn either(data: &[u8]) -> usize {
    let all = commands(data);
    match all {
        Ok(all) => all.count(),
        Err(_) => 0,
    }
}
fn sooner(data: &[u8]) -> Result<impl Iterator<Item = &u8>, Bad> {
    if data.is_empty() {
        return Ok(data.iter().skip(0));
    }
    byte(data, 1)?;
    Ok(data.iter().skip(1))
}
pub fn early(data: &[u8]) -> Result<usize, Bad> {
    Ok(sooner(data)?.count())
}

fn noted(trace: &std::cell::Cell<u32>, n: u32) -> u32 {
    trace.set(trace.get() * 10 + n);
    n
}
fn some<'a>(trace: &std::cell::Cell<u32>, v: &'a [u32]) -> Result<impl Iterator<Item = u32> + 'a, u32> {
    if v.is_empty() {
        return Err(noted(trace, 1));
    }
    Ok(v.iter().copied())
}

#[test]
fn errors_that_nobody_reads() {
    let trace = std::cell::Cell::new(0);
    if let Ok(items) = some(&trace, &[]) {
        assert_eq!(items.count(), 1);
    } else {
        noted(&trace, 2);
    }
    assert!(some(&trace, &[]).is_err());
    for _ in some(&trace, &[]).into_iter().flatten() {}
    let Ok(items) = some(&trace, &[]) else {
        assert_eq!(trace.get(), 12111);
        return;
    };
    assert_eq!(items.count(), 1);
}
