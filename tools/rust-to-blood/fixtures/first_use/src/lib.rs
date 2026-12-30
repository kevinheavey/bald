//! A lock that is made at its first use.
use std::sync::{Mutex, OnceLock};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Claim {
    Undeclared,
    Origin,
}
#[derive(Debug, Default)]
struct State {
    messages: Vec<String>,
    memory: Vec<(Claim, Box<[u8]>)>,
}
#[derive(Default)]
struct Warnings(OnceLock<Box<Mutex<State>>>);
impl Clone for Warnings {
    fn clone(&self) -> Self {
        Self::default()
    }
}
impl Warnings {
    fn state(&self) -> &Mutex<State> {
        self.0.get_or_init(|| Box::new(Mutex::new(State::default())))
    }
    fn push(&self, text: String) {
        self.state().lock().unwrap().messages.push(text);
    }
    fn push_once(&self, text: String) {
        let mut state = self.state().lock().unwrap();
        if !state.messages.contains(&text) {
            state.messages.push(text);
        }
    }
    fn claim(&self, name: &[u8], kind: Claim) -> bool {
        let mut state = self.state().lock().unwrap();
        if state.memory.iter().any(|(k, n)| *k == kind && &**n == name) {
            return false;
        }
        state.memory.push((kind, name.into()));
        true
    }
    fn undeclared(&self) -> bool {
        self.0
            .get()
            .is_some_and(|state| state.lock().unwrap().memory.iter().any(|(kind, _)| *kind == Claim::Undeclared))
    }
    fn take(&self) -> Vec<String> {
        self.0.get().map_or_else(Vec::new, |state| {
            let mut state = state.lock().unwrap();
            state.memory.clear();
            std::mem::take(&mut state.messages)
        })
    }
}
#[test]
fn a_lock_made_at_its_first_use() {
    let w = Warnings::default();
    assert!(!w.undeclared() && w.take().is_empty());
    w.push("a".to_owned());
    w.push_once("a".to_owned());
    w.push_once("b".to_owned());
    assert!(w.claim(b"ram", Claim::Origin) && !w.claim(b"ram", Claim::Origin));
    assert!(!w.undeclared());
    assert!(w.claim(b"ram", Claim::Undeclared) && w.undeclared());
    let other = w.clone();
    assert!(other.take().is_empty());
    assert_eq!(w.take(), ["a", "b"]);
    assert!(w.take().is_empty() && !w.undeclared());
}
