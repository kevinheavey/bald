//! A cell that is filled once, whose value is in use while a closure of the caller runs.
use std::cell::OnceCell;

#[derive(Default)]
pub struct Names(OnceCell<Vec<u32>>);

impl Names {
    pub fn find(&self, names: &[&str], name: &str, accept: impl Fn(usize) -> bool) -> Option<usize> {
        let sorted = self.0.get_or_init(|| {
            let mut sorted: Vec<u32> = (0..names.len() as u32).collect();
            sorted.sort_by_key(|&i| names[i as usize]);
            sorted
        });
        sorted.iter().map(|&i| i as usize).find(|&i| names[i] == name && accept(i))
    }
}

pub fn after(names: &Names, all: &[&str], name: &str, least: usize) -> Option<usize> {
    names.find(all, name, |i| i >= least)
}

fn passed_on(names: &Names, all: &[&str], accept: impl Fn(usize) -> bool) -> Option<usize> {
    names.find(all, "b", accept)
}

fn odd(i: usize) -> bool {
    i % 2 == 1
}

pub fn by_name(names: &Names, all: &[&str]) -> Option<usize> {
    passed_on(names, all, odd)
}

/// The closure looks into the cell again.
#[cfg(test)]
pub struct Again(OnceCell<Vec<u16>>);

#[cfg(test)]
impl Again {
    fn any(&self, accept: impl Fn(u16) -> bool) -> bool {
        self.0.get_or_init(|| vec![1, 2, 3]).iter().any(|&n| accept(n))
    }

    fn nested(&self) -> bool {
        self.any(|n| self.any(|m| m == n + 2))
    }

    fn kept(&self) -> bool {
        let next = |n: u16| self.any(|m| m == n + 2);
        self.any(next) && next(1)
    }
}

#[test]
fn finds() {
    let all = ["b", "a", "c", "b"];
    let names = Names::default();
    assert_eq!(after(&names, &all, "b", 1), Some(3));
    assert_eq!(after(&names, &all, "c", 0), Some(2));
    assert_eq!(after(&names, &all, "x", 0), None);
    assert_eq!(by_name(&names, &all), Some(3));
}

#[test]
fn again() {
    assert!(Again(OnceCell::new()).nested() && Again(OnceCell::new()).kept());
}
