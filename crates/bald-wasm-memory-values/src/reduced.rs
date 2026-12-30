//! Small programs for the Aeneas fork. Not for `main`.
//! `own` is the smallest: a closure whose capture holds another closure that borrows.
//! Fail: `lazy`, `lazy_called`, `own`, `walk`, `walk_peek`. The others pass.
#![allow(dead_code, unused, clippy::all)]
use std::cell::LazyCell;
use std::collections::HashMap;

pub struct Item<'a> {
    pub name: &'a str,
    pub kind: u8,
}
pub fn each(items: &[Item<'_>], other: impl Fn(usize, &Item<'_>) -> Option<u64>) -> u64 {
    let mut n = 0;
    for (i, item) in items.iter().enumerate() {
        if let Some(x) = other(i, item) {
            n ^= x;
        }
    }
    n
}
pub fn sizes(items: &[Item<'_>]) -> Vec<u64> {
    items.iter().map(|i| u64::from(i.kind)).collect()
}

/// A `LazyCell` in a closure that a function takes.
pub fn lazy(items: &[Item<'_>]) -> u64 {
    let all = LazyCell::new(|| sizes(items));
    each(items, |i, _| all.get(i).copied())
}
/// The same without `LazyCell`.
pub fn plain(items: &[Item<'_>]) -> u64 {
    let all = sizes(items);
    each(items, |i, _| all.get(i).copied())
}
/// A closure in a closure that a function takes.
pub fn nested(items: &[Item<'_>], k: u64) -> u64 {
    let value = |name: &str| if name.is_empty() { None } else { Some(k) };
    each(items, |_, item| value(item.name))
}
/// The inner closure captures something with a lifetime.
pub fn nested_ref(items: &[Item<'_>], names: &HashMap<&str, u64>) -> u64 {
    let value = |name: &str| names.get(name).copied();
    each(items, |_, item| value(item.name))
}
/// `LazyCell` alone.
pub fn lazy_alone(items: &[Item<'_>], b: bool) -> u64 {
    let all = LazyCell::new(|| sizes(items));
    if b { all[0] } else { 0 }
}
/// `LazyCell` in a closure that is called here.
pub fn lazy_called(items: &[Item<'_>], b: bool) -> u64 {
    let all = LazyCell::new(|| sizes(items));
    let f = |i: usize| all[i];
    if b { f(1) } else { 0 }
}

pub struct Holds<F> {
    pub f: F,
}
impl<F: Fn(usize) -> usize> Holds<F> {
    pub fn get(&self, i: usize) -> usize {
        (self.f)(i)
    }
}
/// A struct of our own that holds a closure, in a closure.
pub fn own(v: &[u64], b: bool) -> usize {
    let h = Holds { f: |i: usize| i + v.len() };
    let f = |i: usize| h.get(i);
    if b { f(1) } else { 0 }
}
/// The inner closure captures no reference.
pub fn own_free(b: bool) -> usize {
    let h = Holds { f: |i: usize| i + 1 };
    let f = |i: usize| h.get(i);
    if b { f(1) } else { 0 }
}
/// The same with `LazyCell`.
pub fn lazy_free(b: bool) -> u64 {
    let all = LazyCell::new(|| 7u64);
    let f = |i: u64| i + *all;
    if b { f(1) } else { 0 }
}
/// The struct is only looked at, not used through its closure.
pub fn own_field(v: &[u64], b: bool) -> usize {
    let h = (|i: usize| i + v.len(), 3usize);
    let f = |i: usize| h.1 + i;
    if b { f(1) } else { 0 }
}
/// An iterator that holds a closure, in a closure that changes it.
pub fn walk(v: &[u64], k: u64) -> u64 {
    let mut it = v.iter().filter(|&&x| x > k);
    let mut f = || it.next().copied();
    f().unwrap_or(0)
}
/// The same with an iterator that holds none.
pub fn walk_plain(v: &[u64]) -> u64 {
    let mut it = v.iter();
    let mut f = || it.next().copied();
    f().unwrap_or(0)
}
/// The same with `peekable`.
pub fn walk_peek(v: &[u64]) -> u64 {
    let mut it = v.iter().peekable();
    let mut f = || it.peek().map(|&&x| x);
    f().unwrap_or(0)
}
/// A generic function in place of the closure `f`.
pub fn get<F: Fn(usize) -> usize>(h: &Holds<F>, b: bool) -> usize {
    if b { h.get(1) } else { 0 }
}
pub fn own_passed(v: &[u64], b: bool) -> usize {
    get(&Holds { f: |i: usize| i + v.len() }, b)
}
