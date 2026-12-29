//! Functions that are lent as values.

pub fn count(items: &[u32], wanted: &dyn Fn(u32) -> bool) -> usize {
    items.iter().filter(|&&x| wanted(x)).count()
}

/// Called more than once, and handed on.
pub fn both(items: &[u32], wanted: &dyn Fn(u32) -> bool) -> (usize, bool) {
    (count(items, wanted), items.first().is_some_and(|&x| wanted(x)))
}

pub fn each(items: &[u32], seen: &mut dyn FnMut(u32, &str)) {
    for &item in items {
        seen(item, if item % 2 == 0 { "even" } else { "odd" });
    }
}

/// The closure's own function comes back, with the view that it was given.
pub fn longest<'a>(names: &[&'a str], cut: &dyn Fn(&'a str) -> &'a str) -> &'a str {
    let mut best = "";
    for name in names {
        let name = cut(name);
        if name.len() > best.len() {
            best = name;
        }
    }
    best
}

fn small(x: u32) -> bool {
    x < 3
}

#[test]
fn a_closure_and_a_function() {
    let limit = 4;
    let above = |x| x > limit;
    assert_eq!(count(&[1, 5, 9], &above), 2);
    assert_eq!(count(&[1, 5, 9], &|x| x == limit + 1), 1);
    assert_eq!(count(&[1, 5, 2], &small), 2);
    assert_eq!(both(&[7, 1, 8], &above), (2, true));
}

#[test]
fn a_closure_that_changes_something() {
    let mut said = String::new();
    let mut sum = 0;
    each(&[1, 2, 4], &mut |x, kind| {
        sum += x;
        said.push_str(kind);
    });
    assert_eq!((sum, said.as_str()), (7, "oddeveneven"));
}

#[test]
fn a_view_that_a_closure_gives() {
    let names = ["-ab", "--abcd", "abc"];
    assert_eq!(longest(&names, &|name| name.trim_start_matches('-')), "abcd");
}

#[test]
fn a_closure_that_takes_functions() {
    let row = |f: &dyn Fn(u32) -> bool| (0..5).map(f).collect::<Vec<_>>();
    let odd = 1;
    assert_eq!(row(&|x| x % 2 == odd), [false, true, false, true, false]);
    assert_eq!(row(&small), [true, true, true, false, false]);
    let twice = |f: &dyn Fn(u32) -> u32, x| f(f(x));
    let add = 3;
    assert_eq!((twice(&|x| x + add, 1), twice(&|x| x * x, 3)), (7, 81));
}

#[test]
fn a_function_in_a_variable() {
    let three = 3;
    let test: &dyn Fn(u32) -> bool = &|x| x == three;
    assert!(test(3) && !test(4));
    assert_eq!(count(&[3, 3, 1], test), 2);
}

/// Which function it is can change.
pub fn chosen(big: bool, items: &[u32]) -> usize {
    let mut test: &dyn Fn(u32) -> bool = &small;
    if big {
        test = &|x| x > 100;
    }
    count(items, test)
}

pub fn choice(big: bool, items: &[u32]) -> usize {
    let test: &dyn Fn(u32) -> bool = if big { &|x| x > 100 } else { &small };
    count(items, test)
}

pub struct Rule<'a> {
    pub test: &'a dyn Fn(u32) -> bool,
}

pub fn ruled(rule: &Rule<'_>, x: u32) -> bool {
    (rule.test)(x)
}

pub fn perhaps(test: Option<&dyn Fn(u32) -> bool>, x: u32) -> bool {
    test.is_none_or(|test| test(x))
}

pub fn held(test: Box<dyn Fn(u32) -> bool>, x: u32) -> bool {
    test(x)
}

#[test]
fn not_in_blood() {
    assert_eq!((chosen(true, &[1, 200]), choice(false, &[1, 200])), (1, 1));
    assert!(ruled(&Rule { test: &small }, 1) && perhaps(None, 9) && held(Box::new(small), 2));
}
