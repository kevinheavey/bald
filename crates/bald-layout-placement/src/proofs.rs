use super::{InputOffset, SectionDels, SortedRebases};

// Induction over a stream of any length for two arbitrary ranges.
// After a query, next counts completed ranges and removed sums their
// lengths. A fresh cursor is a separate base case because zero-length
// deletions at zero may already end at its initial previous offset.
#[kani::proof]
#[kani::unwind(3)]
fn cursor_step_preserves_completed_prefix() {
    let (a, n, b, m): (u32, u32, u32, u32) = kani::any();
    let Some(table) = SectionDels::try_with_sorted(vec![(a, n), (b, m)], SortedRebases::default()) else { return };
    let completed = |off: u64| {
        let left = u64::from(a) + u64::from(n) <= off;
        let right = u64::from(b) + u64::from(m) <= off;
        let count = usize::from(left) + usize::from(right);
        let removed = u64::from(if left { n } else { 0 }) + u64::from(if right { m } else { 0 });
        (count, removed)
    };
    let mut cursor = table.remapper();
    if kani::any() {
        cursor.previous = kani::any();
        (cursor.next, cursor.removed) = completed(cursor.previous);
    }
    let off = kani::any();
    let mapped = cursor.remap(InputOffset(off));
    assert!(cursor.previous == off);
    assert!((cursor.next, cursor.removed) == completed(off));
    assert!(mapped.get() == off - cursor.removed);
}
