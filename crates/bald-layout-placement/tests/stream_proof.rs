#![cfg(kani)]
//! Compare completed deletions (instruction offsets) and clipped deletions
//! (padding boundaries) with separate linear oracles. Queries may backtrack.
use bald_layout_placement::{InputOffset, RebaseKind, SectionDels};

#[kani::proof]
#[kani::unwind(4)]
fn streaming_matches_linear() {
    let (a, n, b, m, r): (u32, u32, u32, u32, u32) = kani::any();
    let section = SectionDels::try_with_rebase(vec![(a, n), (b, m)], vec![(r, RebaseKind::RiscvTp)]);
    let (a, n, b, m) = (u64::from(a), u64::from(n), u64::from(b), u64::from(m));
    assert!(section.is_some() == (a + n <= b && b + m <= u64::from(u32::MAX)));
    let Some(table) = section else { return };
    let mut stream = table.remapper();
    for off in kani::any::<[u64; 3]>() {
        let (mapped, deleted, rebase) = stream.relocation(InputOffset(off));
        let left = if a + n <= off { n } else { 0 };
        let right = if b + m <= off { m } else { 0 };
        assert!(mapped.get() == off - left - right);
        assert!(deleted == (off == a || off == b));
        assert!(rebase == (off == u64::from(r)).then_some(RebaseKind::RiscvTp));
        let removed = off.saturating_sub(a).min(n) + off.saturating_sub(b).min(m);
        assert!(table.remap_boundary(InputOffset(off)).get() == off - removed);
    }
}

// After consuming one range, jump over the next nine, leaving a
// nonempty binary-search suffix. Then exercise a rewind or another step.
#[kani::proof]
#[kani::unwind(13)]
fn gallop_then_resume() {
    let table = SectionDels::try_new(vec![
        (0, 1),
        (2, 1),
        (4, 1),
        (6, 1),
        (8, 1),
        (10, 1),
        (12, 1),
        (14, 1),
        (16, 1),
        (18, 1),
        (20, 1),
        (22, 1),
    ])
    .unwrap();
    let mut stream = table.remapper();
    assert!(stream.remap(InputOffset(1)).get() == 0);
    let far: u64 = kani::any();
    kani::assume(far >= 19);
    for off in [far, kani::any()] {
        let (mapped, deleted) = stream.remap_deleted(InputOffset(off));
        let completed = off.min(24).div_ceil(2);
        assert!(mapped.get() == off - completed);
        assert!(deleted == (off < 24 && off % 2 == 0));
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn skipping_sites_before_the_first_edit_preserves_erasure() {
    let (a, n, b, m, r): (u32, u32, u32, u32, u32) = kani::any();
    let ranges = if kani::any() { vec![(a, n), (b, m)] } else { vec![] };
    // Keep the sort length concrete in each branch.
    let edits = if kani::any() {
        SectionDels::try_with_rebase(ranges, vec![(r, RebaseKind::RiscvGp)])
    } else {
        SectionDels::try_new(ranges)
    };
    let Some(table) = edits else { return };
    let off: u64 = kani::any();
    let inspect = table.first_edit().is_some_and(|first| off >= first.0);
    assert!(inspect || !table.erased(off));
}
