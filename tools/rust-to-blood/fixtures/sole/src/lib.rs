//! An `Arc` or `Rc` of what must be closed, which has one owner.
use std::any::Any;
use std::rc::Rc;
use std::sync::{Arc, Mutex};

struct Lock<T>(Mutex<T>);

impl<T> Lock<T> {
    fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        let mut held = self.0.lock().unwrap();
        f(&mut held)
    }
}

struct Ahead(Lock<Option<Box<dyn Any + Send>>>);

impl Ahead {
    fn is_empty(&self) -> bool {
        self.0.with(|kept| kept.is_none())
    }
    fn keep(&self, facts: impl Any + Send) {
        self.0.with(|kept| *kept = Some(Box::new(facts)));
    }
    fn take<T: Any + Send>(&self) -> Option<T> {
        let kept = self.0.with(Option::take)?;
        kept.downcast().ok().map(|facts| *facts)
    }
}

struct Session {
    seen: Mutex<Vec<u32>>,
    name: String,
}

fn note(session: &Arc<Session>, x: u32) {
    let mut seen = session.seen.lock().unwrap();
    seen.push(x);
}

#[test]
fn one_owner_of_a_lock() {
    let session = Arc::new(Session { seen: Mutex::new(Vec::new()), name: "s".into() });
    note(&session, 1);
    note(&session, 2);
    let seen = session.seen.lock().unwrap();
    assert_eq!((seen.len(), session.name.as_str()), (2, "s"));
}

#[test]
fn any_in_a_lock() {
    let ahead = Ahead(Lock(Mutex::new(None)));
    ahead.keep(7u32);
    assert!(!ahead.is_empty());
    assert_eq!((ahead.take::<u32>(), ahead.take::<u32>()), (Some(7), None));
}

/// Both see what either changes.
fn two_owners(session: &Arc<Session>) -> usize {
    let other = Arc::clone(session);
    note(&other, 3);
    let seen = session.seen.lock().unwrap();
    seen.len()
}

#[test]
fn shared() {
    let session = Arc::new(Session { seen: Mutex::new(Vec::new()), name: "s".into() });
    assert_eq!(two_owners(&session), 1);
}

struct Said<'a> {
    to: &'a Mutex<Vec<String>>,
    name: &'static str,
}

impl Drop for Said<'_> {
    fn drop(&mut self) {
        let mut to = self.to.lock().unwrap();
        to.push(format!("end {}", self.name));
    }
}

struct Holder<'a> {
    said: Rc<Said<'a>>,
    x: u32,
}

/// What the only owner holds ends with it.
#[test]
fn an_end_is_seen() {
    let to = Mutex::new(Vec::new());
    {
        let a = Rc::new(Said { to: &to, name: "a" });
        let b = Holder { said: Rc::new(Said { to: &to, name: "b" }), x: 4 };
        assert_eq!((a.name, b.said.name, b.x), ("a", "b", 4));
        drop(a);
        let mut seen = to.lock().unwrap();
        seen.push("between".to_owned());
    }
    assert_eq!(to.into_inner().unwrap(), ["end a", "between", "end b"]);
}

#[test]
fn taken_back() {
    let to = Mutex::new(Vec::new());
    {
        let a = Rc::new(Said { to: &to, name: "a" });
        let a = Rc::into_inner(a).unwrap();
        assert_eq!(a.name, "a");
        let mut seen = to.lock().unwrap();
        seen.push("open".to_owned());
    }
    assert_eq!(to.into_inner().unwrap(), ["open", "end a"]);
}
