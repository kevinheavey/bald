use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Weak};

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Record {
    number: usize,
    this: Weak<Record>,
}

impl Drop for Record {
    fn drop(&mut self) {
        assert!(self.this.upgrade().is_none());
        DROPS.fetch_add(1, Ordering::Relaxed);
    }
}

pub struct Ticket {
    record: Arc<Record>,
}

impl Ticket {
    pub fn new(number: usize) -> Self {
        let record = Arc::new_cyclic(|this: &Weak<Record>| {
            assert!(this.upgrade().is_none());
            Record { number, this: this.clone() }
        });
        Self { record }
    }

    pub fn exercise(self) -> usize {
        let other = self.record.clone();
        let late = Arc::downgrade(&self.record);
        let holder = self.record.this.upgrade().unwrap();
        let start = DROPS.load(Ordering::Relaxed);
        drop(other);
        drop(self);
        assert_eq!(DROPS.load(Ordering::Relaxed), start);
        let last = late.upgrade().unwrap();
        drop(holder);
        let result = last.number;
        drop(last);
        assert!(late.upgrade().is_none());
        assert_eq!(DROPS.load(Ordering::Relaxed), start + 1);
        result
    }
}

#[cfg(test)]
fn repeated(t: &Ticket) -> bool {
    t.record.this.upgrade().is_some()
}
