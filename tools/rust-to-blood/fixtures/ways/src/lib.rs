//! An `Option<&mut T>` that each arm of a `match` finds elsewhere, for the one closure after it.
use std::collections::HashMap;

#[derive(Clone, Copy)]
pub enum Role {
    Child(u32),
    Own,
    Other,
    Listed(usize),
}

/// Numbers in tables, one of which only gets an entry if it is needed.
pub fn numbers(roles: &[Role], needed: impl Fn(u32) -> bool) -> (Vec<usize>, usize) {
    let mut own: HashMap<u32, usize> = HashMap::new();
    let mut children = HashMap::new();
    let mut listed = vec![10, 20];
    let mut seen = false;
    let list = (roles.iter().enumerate())
        .map(|(i, &role)| {
            let next = match role {
                Role::Child(parent) => {
                    seen = true;
                    needed(parent).then(|| children.entry((i % 2, parent)).or_insert(0))
                }
                Role::Own if i > 0 => Some(own.entry(7).or_default()),
                Role::Listed(at) => Some(&mut listed[at]),
                _ => None,
            };
            next.map_or(99, |next| {
                let number = *next;
                *next += 1;
                number
            })
        })
        .collect();
    (list, own.len() + 10 * children.len() + listed[0] * 100 + usize::from(seen))
}

/// An `if`, whose result goes on.
pub fn either(a: &mut Vec<u32>, b: &mut [u32], first: bool) -> u32 {
    let last = if first { Some(&mut a[0]) } else { b.is_empty().then(|| &mut a[1]) };
    let old = last.map_or(5, |x| std::mem::replace(x, 8));
    old * 2
}

/// Something happens in between.
pub fn later(a: &mut [u32], b: &mut [u32], first: bool) -> u32 {
    let mut n = 1;
    let last = if first { Some(&mut a[0]) } else { Some(&mut b[0]) };
    n += 2;
    last.map_or(n, |x| std::mem::replace(x, 8))
}

/// The default says more than a number.
pub fn defaults(a: &mut [u32], b: &mut [u32], n: u32) -> u32 {
    let last = if n > 1 { Some(&mut a[0]) } else { Some(&mut b[0]) };
    last.map_or(n + 1, |x| std::mem::replace(x, 8))
}

/// Used twice.
pub fn twice(a: &mut [u32], b: &mut [u32], first: bool) -> u32 {
    let last = if first { Some(&mut a[0]) } else { Some(&mut b[0]) };
    let there = last.is_some();
    last.map_or(1, |x| std::mem::replace(x, 8)) + u32::from(there)
}

#[test]
fn numbered() {
    use Role::*;
    let roles = [Own, Own, Child(1), Child(2), Child(1), Listed(0), Child(1), Own, Other, Listed(0), Child(1)];
    let (list, n) = numbers(&roles, |parent| parent == 1);
    assert_eq!(list, [99, 0, 0, 99, 1, 10, 2, 1, 99, 11, 3]);
    assert_eq!(n, 1212);
}

#[test]
#[should_panic]
fn beyond() {
    numbers(&[Role::Listed(2)], |_| true);
}

#[test]
fn eithers() {
    let mut a = vec![1, 2];
    assert_eq!(either(&mut a, &mut [], true), 2);
    assert_eq!(either(&mut a, &mut [], false), 4);
    assert_eq!(either(&mut a, &mut [1], false), 10);
    assert_eq!(a, [8, 8]);
}

#[test]
fn later_ones() {
    assert_eq!(later(&mut [1], &mut [2], false), 2);
}

#[test]
fn with_defaults() {
    assert_eq!(defaults(&mut [1], &mut [2], 1), 2);
}

#[test]
fn used_twice() {
    assert_eq!(twice(&mut [1], &mut [2], false), 3);
}

/// A jump to the loop with a value, and one out of a loop in it.
pub fn attempts(list: &[u32]) -> (u32, u32) {
    let mut tries = 0;
    let found = 'attempt: loop {
        tries += 1;
        for &x in list {
            if x == tries {
                continue 'attempt;
            }
            if x == 50 {
                break 'attempt x;
            }
        }
        break 7;
    };
    (found, tries)
}

#[test]
fn many_attempts() {
    assert_eq!((attempts(&[1, 2, 3]), attempts(&[2, 1, 50]), attempts(&[])), ((7, 4), (50, 3), (7, 1)));
}
