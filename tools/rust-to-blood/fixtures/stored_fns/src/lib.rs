// Functions that cells and lists keep. What only passes their owners on is translated; what makes
// such a function is refused.
use std::sync::{Mutex, OnceLock};

/// A value made by the first caller to need it.
struct Later<'a, T> {
    value: OnceLock<T>,
    finish: Mutex<Option<Box<dyn FnOnce() -> T + Send + 'a>>>,
}

impl<T: Copy> Later<'_, T> {
    fn get(&self) -> T {
        *self.value.get_or_init(|| {
            let mut kept = self.finish.lock().unwrap();
            let finish = kept.take();
            finish.expect("made before")()
        })
    }
}

struct Lazy<'a> {
    len: usize,
    rows: Later<'a, u32>,
}

#[derive(Clone, Copy)]
enum Source<'a> {
    Eager(&'a [u32]),
    Lazy(&'a Lazy<'static>),
}

struct Rows<'a> {
    source: Source<'a>,
    base: u32,
}

impl Rows<'_> {
    fn len(&self) -> usize {
        match self.source {
            Source::Eager(rows) => rows.len(),
            Source::Lazy(lazy) => lazy.len,
        }
    }

    fn first(&self) -> u32 {
        self.base
            + match self.source {
                Source::Eager(rows) => rows[0],
                Source::Lazy(lazy) => lazy.rows.get(),
            }
    }
}

/// Work for the end, and what must live until then.
#[derive(Default)]
struct Work {
    name: String,
    jobs: Vec<Box<dyn FnOnce(&mut Vec<u32>) + Send>>,
    held: Vec<Box<dyn Send>>,
}

impl Work {
    fn finish(self) -> Vec<u32> {
        let mut done = vec![self.name.len() as u32];
        for job in self.jobs {
            job(&mut done);
        }
        drop(self.held);
        done
    }
}

fn hold(work: &mut Work, number: u32) -> usize {
    work.held.push(Box::new(number));
    work.held.len()
}

// A function in a field alone is passed beside its struct, as before.
struct Scaled<'a> {
    by: Box<dyn Fn(u32) -> u32 + 'a>,
    from: u32,
}

fn scaled(s: &Scaled) -> u32 {
    (s.by)(s.from) + 1
}

fn add_job(work: &mut Work, number: u32) {
    work.jobs.push(Box::new(move |done| done.push(number)));
}

fn lazy(len: usize, first: u32) -> Lazy<'static> {
    Lazy { len, rows: Later { value: OnceLock::new(), finish: Mutex::new(Some(Box::new(move || first))) } }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn passed_on() {
        let rows = Rows { source: Source::Eager(&[4, 5, 6]), base: 10 };
        assert_eq!((rows.len(), rows.first()), (3, 14));
    }

    #[test]
    fn nothing_to_do() {
        let mut work = Work { name: "abc".into(), ..Work::default() };
        assert_eq!((hold(&mut work, 1), hold(&mut work, 2)), (1, 2));
        assert_eq!(work.finish(), [3]);
    }

    #[test]
    #[should_panic(expected = "made before")]
    fn an_empty_cell() {
        let empty = Lazy { len: 2, rows: Later { value: OnceLock::new(), finish: Mutex::new(None) } };
        Rows { source: Source::Lazy(&empty), base: 0 }.first();
    }

    #[test]
    fn filled_before() {
        let full = Lazy { len: 2, rows: Later { value: OnceLock::from(8), finish: Mutex::new(None) } };
        let rows = Rows { source: Source::Lazy(&full), base: 1 };
        assert_eq!((rows.len(), rows.first()), (2, 9));
    }

    #[test]
    fn beside() {
        let factor = 3;
        assert_eq!(scaled(&Scaled { by: Box::new(|n| n * factor), from: 5 }), 16);
    }

    #[test]
    fn makes_one() {
        let mut work = Work::default();
        add_job(&mut work, 7);
        assert_eq!(work.finish(), [0, 7]);
        let first = 5;
        let made = lazy(3, first);
        assert_eq!(Rows { source: Source::Lazy(&made), base: 1 }.first(), 6);
    }
}
