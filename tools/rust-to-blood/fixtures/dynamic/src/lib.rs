//! Values whose type is known only when the program runs.
use std::fmt;

#[derive(Debug, PartialEq)]
pub struct Refused(String);

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "refused: {}", self.0)
    }
}

pub fn count(list: &[u32], keep: &dyn Fn(u32) -> bool) -> usize {
    list.iter().filter(|&&x| keep(x)).count()
}

/// `Sync`, and an answer that may be missing.
pub fn total(names: &[&str], size: &(dyn Fn(&str) -> Option<u64> + Sync)) -> Option<u64> {
    let mut sum = 0u64;
    for name in names {
        sum = sum.wrapping_add(size(name)?);
    }
    Some(sum)
}

pub fn read(name: &str, refuse: &dyn Fn(&str) -> Refused) -> Result<u8, Refused> {
    if name.is_empty() {
        return Err(refuse("no name"));
    }
    name.parse().map_err(|_| refuse(name))
}

/// Passes it on, to itself, to a generic function and in a closure of its own.
pub fn depth(n: u32, step: &dyn Fn(u32) -> u32) -> u32 {
    if n == 0 {
        return apply(step, 100);
    }
    let twice = |x| step(step(x));
    apply(twice, n) + depth(n - 1, step)
}

fn apply(f: impl Fn(u32) -> u32, x: u32) -> u32 {
    f(x)
}

pub fn each(text: &str, run: &mut dyn FnMut(&str)) {
    for word in text.split(' ') {
        run(word);
    }
    more(run);
}

fn more(run: &mut dyn FnMut(&str)) {
    run("more");
}

pub fn fill(out: &mut Vec<u8>, write: &mut dyn FnMut(&mut Vec<u8>) -> Result<(), String>) -> Result<(), String> {
    write(out)?;
    out.push(0);
    write(out)
}

pub fn longest<'a>(words: &[&'a str], cut: &dyn for<'b> Fn(&'b str) -> &'b str) -> &'a str {
    let mut best = "";
    for word in words {
        let word = cut(word);
        if word.len() > best.len() {
            best = word;
        }
    }
    best
}

fn is_even(x: u32) -> bool {
    x % 2 == 0
}

pub fn chosen(big: bool, list: &[u32]) -> usize {
    let even: &dyn Fn(u32) -> bool = &is_even;
    if big { count(list, &|x| x > 10 && even(x)) } else { count(list, even) }
}

/// A trait with a method that not every type writes.
pub trait Names: Send + Sync {
    fn table(&self) -> u64;
    fn lookup(&self, name: &[u8]) -> Option<usize>;
    fn name(&self, id: usize) -> Option<&[u8]>;
    fn hash(&self, id: usize) -> Option<u64> {
        self.name(id).map(|name| name.len() as u64 + self.table())
    }
    fn each(&self, run: &mut dyn FnMut(&[u8]));
}

impl fmt::Debug for dyn Names + '_ {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Names({})", self.table())
    }
}

pub struct Lent<'a> {
    names: &'a [Vec<u8>],
}

impl Names for Lent<'_> {
    fn table(&self) -> u64 {
        1
    }
    fn lookup(&self, name: &[u8]) -> Option<usize> {
        self.names.iter().position(|n| n == name)
    }
    fn name(&self, id: usize) -> Option<&[u8]> {
        self.names.get(id).map(|n| &n[..])
    }
    fn each(&self, run: &mut dyn FnMut(&[u8])) {
        for name in self.names {
            run(name);
        }
    }
}

#[derive(Clone, Copy)]
pub struct Small(u64);

impl Names for Small {
    fn table(&self) -> u64 {
        self.0
    }
    fn lookup(&self, _: &[u8]) -> Option<usize> {
        None
    }
    fn name(&self, id: usize) -> Option<&[u8]> {
        (id == 0).then_some(b"small")
    }
    fn hash(&self, _: usize) -> Option<u64> {
        None
    }
    fn each(&self, run: &mut dyn FnMut(&[u8])) {
        run(b"small")
    }
}

/// One of its own that holds another.
pub struct Outer<'a> {
    inner: &'a (dyn Names + 'a),
    more: Option<&'a dyn Names>,
}

impl Names for Outer<'_> {
    fn table(&self) -> u64 {
        100 + self.inner.table() + self.more.map_or(0, |n| n.table())
    }
    fn lookup(&self, name: &[u8]) -> Option<usize> {
        self.inner.lookup(name).or_else(|| self.more?.lookup(name))
    }
    fn name(&self, id: usize) -> Option<&[u8]> {
        self.inner.name(id)
    }
    fn each(&self, run: &mut dyn FnMut(&[u8])) {
        self.inner.each(run);
        if let Some(more) = self.more {
            more.each(run);
        }
    }
}

pub fn longest_name<'a>(names: &'a dyn Names, count: usize) -> &'a [u8] {
    let mut best: &[u8] = &[];
    for id in 0..count {
        if let Some(name) = names.name(id)
            && name.len() > best.len()
        {
            best = name;
        }
    }
    best
}

pub fn optional(names: Option<&dyn Names>, name: &[u8]) -> Option<usize> {
    names.and_then(|names| names.lookup(name))
}

/// Functions in a struct.
pub struct Plan<'a> {
    pub sizes: &'a [usize],
    pub has: &'a dyn Fn(usize) -> bool,
    pub spelled: &'a (dyn Fn(&str, usize) -> String + Sync),
    /// Asks for more, on what it is given.
    pub uses: &'a dyn Fn(usize, &mut dyn FnMut(usize, usize)),
}

#[derive(Clone, Copy)]
pub struct OnlyOne<'a> {
    test: &'a dyn Fn(u32) -> bool,
}

impl Plan<'_> {
    fn kept(&self) -> usize {
        self.sizes.iter().filter(|&&s| (self.has)(s)).count()
    }
}

pub fn planned(plan: &Plan<'_>, only: OnlyOne<'_>) -> (usize, usize, String) {
    let mut asked = 0;
    for (i, &size) in plan.sizes.iter().enumerate() {
        (plan.uses)(i, &mut |a, b| asked += a * 10 + b + size);
    }
    let has = plan.has;
    let last = plan.sizes.last().copied().filter(|&s| has(s) && (only.test)(3)).unwrap_or(0);
    (plan.kept(), asked, (plan.spelled)("n", last))
}

fn made<'a>(sizes: &'a [usize], has: &'a dyn Fn(usize) -> bool) -> Plan<'a> {
    Plan { sizes, has, spelled: &|name, n| format!("{name}={n}"), uses: &|i, ask| ask(i, 1) }
}

/// A function that may be missing.
pub fn sum_of(items: &[u32], keep: Option<&dyn Fn(u32) -> bool>) -> u32 {
    let mut sum = 0;
    for &item in items {
        if keep.is_some_and(|keep| !keep(item)) {
            continue;
        }
        sum += item;
    }
    sum
}

pub fn told(text: &str, warning: Option<&(dyn Fn(&str) + Sync)>) -> usize {
    if let Some(warning) = warning {
        warning(text);
        warning("again");
    }
    text.len()
}

type Place<'a> = Option<&'a dyn Fn(usize, usize) -> Option<u64>>;

pub fn placed(at: Place<'_>, order: &std::cell::Cell<u32>) -> u64 {
    order.set(order.get() + 1);
    let first = match at {
        Some(at) if at(0, 0).is_some() => 1,
        Some(_) => 2,
        None => 3,
    };
    let Some(call) = at else { return first };
    first * 100 + call(1, 2).unwrap_or(9) + at.and_then(|at| at(3, 4)).unwrap_or(70)
}

pub struct Inputs<'a> {
    pub base: u64,
    pub end: Option<&'a (dyn Fn(u32) -> Option<u64> + Sync)>,
    pub names: &'a [&'a str],
}

pub fn ends(inputs: &Inputs<'_>, count: u32) -> Vec<u64> {
    (0..count)
        .map(|i| match inputs.end {
            Some(end) => end(i).map_or(inputs.base, |e| e + inputs.names.len() as u64),
            None => u64::from(i),
        })
        .collect()
}

fn passed(inputs: &Inputs<'_>, more: Option<&dyn Fn(u32) -> bool>) -> u64 {
    let picked = if inputs.end.is_none() { 1 } else { 2 };
    ends(inputs, 3).iter().sum::<u64>() * picked + u64::from(sum_of(&[1, 2, 3], more))
}

/// Stops at the first error, and leaves the rest to the caller.
pub fn firsts(base: u64, items: &mut dyn Iterator<Item = Result<(u32, u64), String>>) -> Result<Vec<u64>, String> {
    let mut out = Vec::new();
    for item in items {
        let (kind, value) = item?;
        if kind == 9 {
            break;
        }
        out.push(base.wrapping_add(value) ^ u64::from(kind));
    }
    Ok(out)
}

fn through(items: &mut dyn Iterator<Item = Result<(u32, u64), String>>) -> usize {
    firsts(1, items).map_or(0, |list| list.len())
}

pub fn noted(lists: &[(&str, Vec<u32>)]) -> Vec<(String, u32)> {
    let mut found = Vec::new();
    let mut note = |key: &str, items: &mut dyn Iterator<Item = u32>| {
        for item in items.filter(|item| item % 2 == 1) {
            found.push((key.to_owned(), item));
        }
    };
    for (key, list) in lists {
        note(key, &mut list.iter().copied());
        note(key, &mut list.iter().map(|x| x * 10 + 1).take(1));
    }
    found
}

type Asked<'r, 'a> = (&'r Inputs<'a>, &'r dyn Fn(&[u8]) -> Option<u64>);

pub fn asked(name: &[u8], (inputs, address): Asked<'_, '_>, kept: (&dyn Fn(usize) -> bool, bool)) -> u64 {
    let more = if kept.1 { slots(name.len(), kept) } else { 0 };
    inputs.base + address(name).unwrap_or(1000) + more
}

fn slots(count: usize, (kept, all): (&dyn Fn(usize) -> bool, bool)) -> u64 {
    (0..count).filter(|&i| kept(i) && all).count() as u64
}

fn digest((bytes, digest): (&[u8], Option<&dyn Fn() -> u64>)) -> u64 {
    digest.map_or_else(|| bytes.iter().map(|&b| u64::from(b)).sum(), |digest| digest())
}

pub struct Image<'a> {
    pub size: u64,
    pub data_end: Option<&'a (dyn Fn(u64) + Sync)>,
}

pub struct Options<'a> {
    pub image: Image<'a>,
    pub inputs: &'a Inputs<'a>,
    pub name: &'a dyn Fn(u64) -> String,
}

pub struct Link<'a, 'b> {
    options: &'b Options<'a>,
    more: u64,
}

impl Link<'_, '_> {
    fn end(&self, at: u64) -> String {
        if let Some(told) = self.options.image.data_end {
            told(at + self.options.image.size);
        }
        (self.options.name)(at + self.more)
    }

    fn sizes(&self) -> Vec<u64> {
        ends(self.options.inputs, 2)
    }
}

pub fn laid_out(options: &Options<'_>, more: u64) -> String {
    let link = Link { options, more };
    let mut out = link.end(1);
    out.push_str(&link.end(2));
    let Options { image, name, .. } = options;
    if image.data_end.is_none() {
        out.push_str(&name(link.sizes().iter().sum()));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    #[test]
    fn a_closure_or_a_function() {
        let least = 3;
        assert_eq!(count(&[1, 2, 3, 4], &|x| x >= least), 2);
        assert_eq!(count(&[1, 2, 3, 4], &is_even), 2);
        assert_eq!(chosen(true, &[2, 11, 12, 14]), 2);
        assert_eq!(chosen(false, &[2, 11, 12, 14]), 3);
    }

    #[test]
    fn it_is_not_called_more_than_in_rust() {
        let calls = Cell::new(0);
        let keep = |x: u32| {
            calls.set(calls.get() + 1);
            x > 1
        };
        assert_eq!(count(&[1, 2, 3], &keep), 2);
        assert_eq!(calls.get(), 3);
        let size = |name: &str| if name == "b" { None } else { Some(name.len() as u64) };
        assert_eq!(total(&["a", "b", "c"], &size), None);
        assert_eq!(total(&["a", "cc"], &size), Some(3));
    }

    #[test]
    fn errors() {
        let at = 7;
        let refuse = |why: &str| Refused(format!("{why} at {at}"));
        assert_eq!(read("12", &refuse), Ok(12));
        assert_eq!(read("", &refuse).unwrap_err().to_string(), "refused: no name at 7");
        assert_eq!(read("300", &refuse), Err(Refused("300 at 7".into())));
    }

    #[test]
    fn passed_on() {
        assert_eq!(depth(3, &|x| x * 2 + 1), 7 + 11 + 15 + 201);
    }

    #[test]
    fn changes_what_it_captures() {
        let mut seen = Vec::new();
        each("a bc d", &mut |word| seen.push(word.to_owned()));
        assert_eq!(seen, ["a", "bc", "d", "more"]);
        let mut out = vec![9];
        let mut turns = 0;
        let done = fill(&mut out, &mut |to| {
            turns += 1;
            to.push(turns);
            if turns == 2 { Err("twice".to_owned()) } else { Ok(()) }
        });
        assert_eq!((done, turns), (Err("twice".to_owned()), 2));
        assert_eq!(out, [9, 1, 0, 2]);
    }

    #[test]
    fn a_view_of_what_it_was_given() {
        let (one, two) = (String::from("ab  "), String::from("abc"));
        assert_eq!(longest(&[&one, &two], &|w| w.trim_end()), "abc");
    }

    #[test]
    #[should_panic(expected = "never this")]
    fn a_panic_in_it() {
        count(&[1], &|_| panic!("never this"));
    }

    #[test]
    fn one_of_several_types() {
        let list = [b"ab".to_vec(), b"abc".to_vec()];
        let lent = Lent { names: &list };
        assert_eq!(longest_name(&lent, 4), b"abc");
        assert_eq!(longest_name(&Small(3), 4), b"small");
        assert_eq!(optional(Some(&lent), b"abc"), Some(1));
        assert_eq!(optional(Some(&Small(3)), b"abc"), None);
        assert_eq!(optional(None, b"abc"), None);
        for (names, hash) in [(&lent as &dyn Names, Some(3)), (&Small(3), None)] {
            assert_eq!(names.hash(0), hash);
        }
    }

    #[test]
    fn one_in_another() {
        let list = [b"ab".to_vec(), b"abc".to_vec()];
        let (small, lent) = (Small(7), Lent { names: &list });
        let outer = Outer { inner: &small, more: Some(&lent) };
        let both = Outer { inner: &outer, more: None };
        assert_eq!(both.table(), 208);
        assert_eq!(both.lookup(b"ab"), Some(0));
        assert_eq!(Names::hash(&both, 0), Some(213));
        let mut all = Vec::new();
        both.each(&mut |name| all.extend_from_slice(name));
        assert_eq!(all, b"smallababc");
        assert_eq!(format!("{:?}", &both as &dyn Names), "Names(208)");
    }

    #[test]
    fn functions_in_a_struct() {
        let least = 2;
        let plan = Plan {
            sizes: &[1, 2, 3],
            has: &|s| s >= least,
            spelled: &|name, n| format!("{name}{n}"),
            uses: &|i, ask| {
                ask(i, 0);
                if i == 1 {
                    ask(4, 5);
                }
            },
        };
        assert_eq!(plan.kept(), 2);
        assert!((plan.has)(2));
        let only = OnlyOne { test: &is_even };
        assert_eq!(planned(&plan, only), (2, 10 + 20 + 45 + 6 + 2, "n0".to_owned()));
        let odd = OnlyOne { test: &|x| x % 2 == 1 };
        assert_eq!(planned(&made(&[5], plan.has), odd), (1, 6, "n=5".to_owned()));
    }

    #[test]
    fn functions_that_may_be_missing() {
        assert_eq!(sum_of(&[1, 2, 3, 4], None), 10);
        let low = 2;
        assert_eq!(sum_of(&[1, 2, 3, 4], Some(&|i| i > low)), 7);
        let even = |i: u32| i % 2 == 0;
        let keep: Option<&dyn Fn(u32) -> bool> = Some(&even);
        assert_eq!(sum_of(&[1, 2, 3, 4], keep), 6);
        assert_eq!(sum_of(&[1, 2, 3, 4], (low == 2).then_some(&even)), 6);
        assert_eq!(sum_of(&[1, 2, 3, 4], (low == 3).then_some(&even as &dyn Fn(u32) -> bool)), 10);
        let seen = std::sync::atomic::AtomicUsize::new(0);
        let warn = |text: &str| {
            seen.fetch_add(text.len(), std::sync::atomic::Ordering::Relaxed);
        };
        assert_eq!(told("abc", Some(&warn)), 3);
        assert_eq!(told("abcd", None), 4);
        assert_eq!(seen.load(std::sync::atomic::Ordering::Relaxed), 8);
    }

    #[test]
    fn missing_functions_in_patterns() {
        let order = std::cell::Cell::new(0);
        assert_eq!(placed(None, &order), 3);
        assert_eq!(placed(Some(&|a, b| Some((a * 10 + b) as u64)), &order), 100 + 12 + 34);
        assert_eq!(placed(Some(&|a, b| (a > 1).then_some(b as u64)), &order), 200 + 9 + 4);
        assert_eq!(order.get(), 3);
    }

    #[test]
    fn missing_functions_in_structs() {
        let names = ["a", "b"];
        let limit = 1;
        let end = |i: u32| (i > limit).then_some(100 + u64::from(i));
        let with = Inputs { base: 7, end: Some(&end), names: &names };
        assert_eq!(ends(&with, 4), [7, 7, 104, 105]);
        let without = Inputs { base: 7, end: None, names: &names };
        assert_eq!(ends(&without, 3), [0, 1, 2]);
        assert_eq!(passed(&with, None), (7 + 7 + 104) * 2 + 6);
        assert_eq!(passed(&without, Some(&|i| i == 3)), 3 + 3);
    }

    #[test]
    fn iterators() {
        let list = [Ok((1, 10)), Ok((2, 20)), Ok((9, 0)), Ok((3, 30)), Err("bad".to_owned()), Ok((4, 40))];
        let mut items = list.iter().cloned();
        assert_eq!(firsts(5, &mut items), Ok(vec![15 ^ 1, 25 ^ 2]));
        assert_eq!(firsts(5, &mut items), Err("bad".to_owned()));
        assert_eq!(items.next(), Some(Ok((4, 40))));
        assert_eq!(through(&mut list.iter().cloned()), 2);
        assert_eq!(
            noted(&[("a", vec![1, 2, 3]), ("b", vec![4])]),
            [("a".to_owned(), 1), ("a".to_owned(), 3), ("a".to_owned(), 11), ("b".to_owned(), 41)]
        );
    }

    #[test]
    fn functions_in_tuples() {
        let inputs = Inputs { base: 5, end: None, names: &[] };
        let address = |name: &[u8]| (name.len() > 2).then_some(name.len() as u64 * 100);
        assert_eq!(asked(b"abc", (&inputs, &address), (&|i| i != 1, true)), 305 + 2);
        assert_eq!(asked(b"ab", (&inputs, &address), (&|i| i != 1, false)), 1005);
        let kept: (&dyn Fn(usize) -> bool, bool) = (&|i| i > 0, true);
        assert_eq!(slots(4, kept), 3);
        assert_eq!(digest((&[1, 2], None)), 3);
        assert_eq!(digest((&[1, 2], Some(&|| 77))), 77);
    }

    #[test]
    fn functions_deeper_in_structs() {
        let name = |x: u64| format!("<{x}>");
        let inputs = Inputs { base: 7, end: Some(&|i| Some(u64::from(i))), names: &["a"] };
        let mut options = Options { image: Image { size: 10, data_end: None }, inputs: &inputs, name: &name };
        assert_eq!(laid_out(&options, 3), "<4><5><3>");
        let last = std::sync::atomic::AtomicU64::new(0);
        let told = |x: u64| last.store(x, std::sync::atomic::Ordering::Relaxed);
        if inputs.base == 7 {
            options.image.data_end = Some(&told);
        }
        assert_eq!(laid_out(&options, 4), "<5><6>");
        assert_eq!(last.load(std::sync::atomic::Ordering::Relaxed), 12);
        options.image.data_end = None;
        assert_eq!(laid_out(&options, 0), "<1><2><3>");
    }
}

mod any {
    use std::any::Any;

    #[derive(Debug, Clone, PartialEq)]
    struct Facts {
        names: Vec<u32>,
    }

    #[derive(Default)]
    struct Kept(Option<Box<dyn Any + Send>>);

    impl Kept {
        fn keep(&mut self, facts: impl Any + Send) {
            self.0 = Some(Box::new(facts));
        }
        fn take<T: Any + Send>(&mut self) -> Option<T> {
            let kept = self.0.take()?;
            kept.downcast().ok().map(|facts| *facts)
        }
    }

    fn shown(x: &dyn Any) -> String {
        if let Some(n) = x.downcast_ref::<u32>() {
            format!("u32 {n}")
        } else if let Some(s) = x.downcast_ref::<String>() {
            format!("text {s}")
        } else {
            "other".to_owned()
        }
    }

    #[test]
    fn taken_once() {
        let mut kept = Kept::default();
        kept.keep(7u32);
        assert_eq!((kept.take::<u32>(), kept.take::<u32>()), (Some(7), None));
    }

    #[test]
    fn another_type_is_lost() {
        let mut kept = Kept::default();
        kept.keep(Facts { names: vec![1, 2] });
        assert_eq!(kept.take::<u32>(), None);
        assert_eq!(kept.take::<Facts>(), None);
        kept.keep(Facts { names: vec![3] });
        assert_eq!(kept.take::<Facts>(), Some(Facts { names: vec![3] }));
    }

    #[test]
    fn seen_in_a_box() {
        let list: Vec<Box<dyn Any>> = vec![Box::new(5u32), Box::new("five".to_owned()), Box::new(5u8)];
        let all: Vec<String> = list.iter().map(|x| shown(&**x)).collect();
        assert_eq!(all, ["u32 5", "text five", "other"]);
        assert!(list[2].is::<u8>());
    }
}

mod early {
    fn first(at: &dyn Fn(usize) -> usize) -> usize {
        at(1) + at(3)
    }

    fn ends_early(at: &dyn Fn(usize) -> Option<usize>, list: &[usize]) -> Vec<usize> {
        let mut found = Vec::new();
        for &n in list {
            let shown = || -> Option<usize> {
                let start = at(n)?;
                let known = |x: usize| {
                    let more = || Some(at(x)? + n);
                    more().unwrap_or(0)
                };
                Some(first(&known) + start)
            };
            found.push(shown().unwrap_or(100));
        }
        found
    }

    #[test]
    fn an_early_end_in_a_function_made_in_a_loop() {
        let at = |n: usize| if n > 2 { Some(10 - n) } else { None };
        assert_eq!(ends_early(&at, &[5, 2, 4, 1]), [17, 100, 17, 100]);
    }
}

/// `deref` gives one field of a struct that has a function too.
pub struct Lens<'a> {
    plain: Plain,
    find: Option<&'a dyn Fn(u32) -> u32>,
}
pub struct Plain {
    rows: Vec<u32>,
    last: Option<Vec<u8>>,
}
impl std::ops::Deref for Lens<'_> {
    type Target = Plain;
    fn deref(&self) -> &Plain {
        &self.plain
    }
}
fn seen(lens: &Lens<'_>, of: &[u32]) -> (u32, usize) {
    let mut sum = lens.last.as_ref().map_or(0, |last| last.len() as u32);
    for (i, x) in of.iter().enumerate() {
        sum += lens.rows.get(i).copied().unwrap_or(100) * x;
        if let Some(find) = lens.find {
            sum += find(*x);
        }
    }
    (sum, lens.rows.len())
}
#[test]
fn a_field_beside_a_function() {
    let plain = || Plain { rows: vec![2, 3], last: Some(vec![1, 2, 3]) };
    assert_eq!(seen(&Lens { plain: plain(), find: None }, &[1, 1, 1]), (108, 2));
    let twice = |x| x * 2;
    assert_eq!(seen(&Lens { plain: plain(), find: Some(&twice) }, &[1, 4]), (27, 2));
}

/// Functions that leave a function on several ways.
pub struct Picture<'a> {
    find: Option<&'a dyn Fn(u32) -> u32>,
    base: u32,
}
impl Picture<'_> {
    fn has(&self, x: u32) -> bool {
        self.find.map_or(self.base, |f| f(x)) == x
    }
}
fn some_picture(base: u32) -> Option<Picture<'static>> {
    Some(Picture { find: None, base })
}
fn early_picture(base: u32) -> Option<Picture<'static>> {
    if base == 0 {
        return None;
    }
    Some(Picture { find: None, base })
}
fn plain_picture(base: u32) -> Picture<'static> {
    Picture { find: None, base }
}
#[test]
fn from_a_plain_call() {
    let i = plain_picture(3);
    assert!(i.has(3));
}
#[test]
fn lent_from_unwrap() {
    let i = some_picture(3);
    assert!(i.unwrap().has(3));
}
#[test]
fn from_unwrap() {
    let i = some_picture(3).unwrap();
    assert!(i.has(3));
}
#[test]
fn from_if_let() {
    if let Some(i) = some_picture(3) {
        assert!(i.has(3));
    }
}
#[test]
fn from_an_early_way_out() {
    let i = early_picture(3).unwrap();
    assert!(i.has(3));
}
#[test]
fn from_let_else() {
    let Some(i) = early_picture(3) else { return };
    assert!(i.has(3));
}
fn checked(base: u32) -> Result<Picture<'static>, String> {
    let b = base.checked_sub(1).ok_or("low")?;
    if b > 9 {
        return Err("high".into());
    }
    Ok(Picture { find: None, base })
}
fn over(base: u32) -> Result<Picture<'static>, String> {
    let i = checked(base)?;
    if i.has(5) {
        return Err("five".into());
    }
    Ok(i)
}
#[test]
fn from_a_result() {
    let i = checked(3).unwrap();
    assert!(i.has(3) && !i.has(4));
    assert!(checked(0).is_err() && checked(11).is_err());
}
#[test]
fn through_two_functions() {
    let i = over(4).unwrap();
    assert!(i.has(4));
    assert!(matches!(over(5), Err(e) if e == "five"));
}
fn with<'a>(base: u32, f: &'a dyn Fn(u32) -> u32) -> Option<Picture<'a>> {
    if base == 7 {
        return Some(Picture { find: None, base });
    }
    if base == 0 {
        return None;
    }
    Some(Picture { find: Some(f), base })
}
fn both(base: u32, f: &dyn Fn(u32) -> u32) -> bool {
    let i = with(base, f).unwrap();
    i.has(base)
}
#[test]
fn the_same_function_or_none() {
    let k = 1;
    let f = |x: u32| x + k;
    assert!(both(7, &f));
    assert!(!both(3, &f));
}

struct Cut<'a> {
    all: &'a [u8],
    rest: &'a [u8],
    find: Option<&'a dyn Fn(u8) -> u8>,
}
fn cut(data: &[u8]) -> Option<Cut<'_>> {
    if data.len() < 2 {
        return None;
    }
    let rest = data.get(1..)?;
    Some(Cut { all: data, rest, find: None })
}
fn ends_of_cut(cut: &Cut<'_>) -> (usize, u8) {
    let last = cut.rest[cut.rest.len() - 1];
    (cut.all.len(), cut.find.map_or(last, |f| f(last)))
}
fn change(data: &mut [u8]) -> (usize, u8) {
    data[1] = 9;
    let cut = cut(data).unwrap();
    ends_of_cut(&cut)
}
#[test]
fn two_views_of_what_was_changed() {
    assert_eq!(change(&mut [1, 2]), (2, 9));
    assert_eq!(change(&mut [1, 2, 3]), (3, 3));
}
