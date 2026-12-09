#![cfg(kani)]

use bald_wasm_output_kind::limit_errors;
use std::cell::Cell;

#[derive(Debug, PartialEq, Eq)]
enum Line {
    Diagnostic(usize),
    Notice(&'static str),
}

impl From<&'static str> for Line {
    fn from(message: &'static str) -> Self {
        Self::Notice(message)
    }
}

fn check(line: Option<Line>, index: usize, length: usize, budget: usize) {
    if index >= length {
        assert!(line.is_none());
        return;
    }
    if budget == 0 || index < budget {
        assert!(matches!(line, Some(Line::Diagnostic(i)) if i == index));
    } else if index == budget {
        let Some(Line::Notice(message)) = line else { panic!("missing truncation notice") };
        let expected = b"too many errors emitted, stopping now (use -error-limit=0 to see all errors)";
        let byte: usize = kani::any();
        assert_eq!(message.len(), expected.len());
        assert_eq!(message.as_bytes().get(byte), expected.get(byte));
    } else {
        assert!(line.is_none());
    }
}

// The exact-size input also makes the full output length observable without
// materializing the prefix, including requests near the usize ceiling.
#[kani::proof]
#[kani::unwind(14)]
fn the_error_budget_limits_the_emitted_lines_and_work_done_by_the_producer() {
    let length: usize = kani::any();
    let budget: usize = kani::any();
    let consumed = Cell::new(0usize);
    let input = (0..length).map(|index| {
        consumed.set(consumed.get() + 1);
        Line::Diagnostic(index)
    });
    let mut output = limit_errors(input, budget);
    let reported = if budget != 0 && budget < length { budget + 1 } else { length };
    assert_eq!(output.size_hint(), (reported, Some(reported)));
    assert_eq!(consumed.get(), 0);
    // A symbolic position checks every prefix through twelve reads with one
    // comparison of the diagnostic text and iterator state.
    let index = usize::from(kani::any::<u8>() % 12);
    for _ in 0..index {
        let _ = output.next();
    }
    check(output.next(), index, length, budget);
    let read = (index + 1).min(reported);
    assert_eq!(consumed.get(), read);
    assert_eq!(output.size_hint(), (reported - read, Some(reported - read)));
    kani::cover!(length == usize::MAX && budget == usize::MAX);
    kani::cover!(length == usize::MAX && budget == usize::MAX - 1);
    kani::cover!(length > 12 && budget == 0 && consumed.get() == 12);
    kani::cover!(length > 12 && budget == 1 && consumed.get() == 2);
}
