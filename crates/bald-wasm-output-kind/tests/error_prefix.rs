use bald_wasm_output_kind::limit_errors;
use std::cell::Cell;

#[test]
fn only_one_extra_line_is_requested_from_a_lazy_producer() {
    let read = Cell::new(0);
    let input = (0..usize::MAX).map(|_| {
        read.set(read.get() + 1);
        "error"
    });
    let mut lines = limit_errors(input, 1);
    assert_eq!(lines.size_hint(), (2, Some(2)));
    assert_eq!(read.get(), 0);
    assert_eq!(lines.next(), Some("error"));
    assert_eq!(read.get(), 1);
    assert_eq!(lines.size_hint(), (1, Some(1)));
    assert_eq!(lines.next(), Some("too many errors emitted, stopping now (use -error-limit=0 to see all errors)"));
    assert_eq!(lines.size_hint(), (0, Some(0)));
    for _ in 0..3 {
        assert_eq!(lines.next(), None);
        assert_eq!(read.get(), 2);
    }
}

#[test]
fn unlimited_and_saturated_budgets_keep_the_full_length() {
    for budget in [0, usize::MAX] {
        let mut lines = limit_errors((0..usize::MAX).map(|_| "error"), budget);
        assert_eq!(lines.size_hint(), (usize::MAX, Some(usize::MAX)));
        assert_eq!(lines.next(), Some("error"));
        assert_eq!(lines.size_hint(), (usize::MAX - 1, Some(usize::MAX - 1)));
    }
}
