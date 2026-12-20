#![cfg(kani)]

use bald_input_patch_spans::PatchWindow;
use bald_input_patch_spans::union::{RegularWindows, WindowView};
use bald_output_patch_validate::ValidatedWindowPatch;
use bald_output_patch_windows::copy_window;

#[kani::proof]
fn regular_window_geometry() {
    let first: usize = kani::any();
    let stride: usize = kani::any();
    let count: usize = kani::any();
    let width: usize = kani::any();
    let len: usize = kani::any();
    let Some(windows) = RegularWindows::with_width(first, stride, count, width, len) else {
        return;
    };
    let view = windows.view();
    assert!(matches!(width, 4 | 8));
    assert!(count > 0 && view.len() == count);
    assert!(stride >= width);
    let last = stride.checked_mul(count - 1).unwrap();
    let last_start = first.checked_add(last).unwrap();
    assert!(last_start.checked_add(width).unwrap() <= len);

    // Verify the accessor against its local arithmetic contract. The
    // constructor postconditions above imply these local bounds for EVERY
    // index < count (scripts/proofs/regular-window-bounds.smt2).
    let index: usize = kani::any();
    kani::assume(index < count);
    let Some(start) = index.checked_mul(stride).and_then(|offset| first.checked_add(offset)) else {
        return;
    };
    let Some(end) = start.checked_add(width) else {
        return;
    };
    let window = view.get(index).unwrap();
    assert_eq!(window.start, start);
    assert_eq!(window.end, end);
}

#[kani::proof]
#[kani::unwind(14)]
fn copy_preserves_protected_bytes() {
    const CAPACITY: usize = 12;
    let len: usize = kani::any_where(|&n| n <= CAPACITY);
    let old: [u8; CAPACITY] = kani::any();
    let input: [u8; CAPACITY] = kani::any();
    let mut output = old;
    let count: usize = kani::any_where(|&n| n <= 2);
    let bounds: [(u8, u8); 2] = kani::any();
    let windows = bounds.map(|(start, end)| PatchWindow { start: usize::from(start), end: usize::from(end) });
    let mut previous_end = 0;
    for window in &windows[..count] {
        kani::assume(previous_end <= window.start && window.start <= window.end && window.end <= len);
        previous_end = window.end;
    }
    // Exercise either representation when the endpoints admit compact storage.
    let mut view = WindowView::Explicit(&windows[..count]);
    if count != 0 && kani::any() {
        let width = windows[0].end - windows[0].start;
        let stride = if count == 1 { width } else { windows[1].start - windows[0].start };
        if (count == 1 || windows[1].end - windows[1].start == width)
            && let Some(regular) = RegularWindows::with_width(windows[0].start, stride, count, width, len)
        {
            view = regular.view();
        }
    }
    let patch = ValidatedWindowPatch::for_copy_proof(&input[..len], view, 0);
    copy_window(&mut output[..len], &patch);

    let byte: usize = kani::any_where(|&i| i < CAPACITY);
    let protected = bounds[..count].iter().any(|&(start, end)| (usize::from(start)..usize::from(end)).contains(&byte));
    let expected = if byte >= len || protected { old[byte] } else { input[byte] };
    assert_eq!(output[byte], expected);
}
