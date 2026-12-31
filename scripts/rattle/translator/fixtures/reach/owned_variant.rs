//! Count the payload and the untouched sibling separately. Taking the
//! payload must hand the client its original allocation.
use std::sync::atomic::{AtomicUsize, Ordering};

static DROPS: AtomicUsize = AtomicUsize::new(0);
struct Sibling;
struct Payload(String);
struct Input {
    state: Box<Details>,
}
struct Details {
    which: Kind,
    _sibling: Sibling,
}
enum Kind {
    Owned(Payload),
    Code(u16),
    End,
}

impl Drop for Sibling {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}
impl Drop for Payload {
    fn drop(&mut self) {
        DROPS.fetch_add(10, Ordering::SeqCst);
    }
}
impl Input {
    fn has_code(&self) -> bool {
        matches!(self.state.which, Kind::Code(7))
    }
    fn fallback(self, reason: &str) -> Payload {
        Payload(String::from(reason))
    }
}
impl From<Input> for Payload {
    fn from(input: Input) -> Self {
        if let Kind::Owned(value) = input.state.which {
            value
        } else {
            if input.has_code() { input.fallback("code") } else { input.fallback("end") }
        }
    }
}
pub fn check(mode: u8) {
    DROPS.store(0, Ordering::SeqCst);
    {
        let initial = String::from("original π");
        let address = initial.as_ptr() as usize;
        let which = match mode {
            0 => Kind::Owned(Payload(initial)),
            1 => Kind::Code(7),
            _ => Kind::End,
        };
        let source = Input { state: Box::new(Details { which, _sibling: Sibling }) };
        let result = Payload::from(source);
        assert!(DROPS.load(Ordering::SeqCst) == 1);
        let expected = match mode {
            0 => {
                assert!(result.0.as_ptr() as usize == address);
                "original π"
            }
            1 => "code",
            _ => "end",
        };
        assert!(result.0.as_str() == expected);
    }
    assert!(DROPS.load(Ordering::SeqCst) == 11);
}
