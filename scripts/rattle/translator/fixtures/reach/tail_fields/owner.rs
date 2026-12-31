use std::cell::Cell;

struct Trace<'a>(&'a Cell<usize>, usize);

impl Drop for Trace<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() * 10 + self.1);
    }
}

pub struct Parcel<'a> {
    first: Trace<'a>,
    pub names: Vec<u32>,
    second: Trace<'a>,
}

impl<'a> Parcel<'a> {
    pub fn new(log: &'a Cell<usize>, names: Vec<u32>) -> Self {
        Self { first: Trace(log, 1), names, second: Trace(log, 2) }
    }
}
