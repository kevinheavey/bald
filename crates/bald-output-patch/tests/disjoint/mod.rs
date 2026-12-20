// The queued order is deliberately the opposite of destination order.
// The first eight bytes of the window are protected. Only its tail is copied.
use super::Preview;

#[cfg(kani)]
#[allow(unused_imports, reason = "referenced by kani::stub")]
use super::{
    Modes, ValidatedGapsPatch, ValidatedResizePatch, reserved_push, unexpected_error, unexpected_format,
    unexpected_trace,
};

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
struct Pair<T>(std::marker::PhantomData<T>);

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
impl<T> Pair<T> {
    fn sorted<K: Ord, F: FnMut(&T) -> K>(entries: &mut [T], mut key: F) {
        assert!(entries.len() <= 2);
        if entries.len() == 2 && key(&entries[1]) < key(&entries[0]) {
            entries.swap(0, 1);
        }
    }
}

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn sorted<T: Ord>(entries: &mut [T]) {
    assert!(entries.len() <= 2);
    if entries.len() == 2 && entries[1] < entries[0] {
        entries.swap(0, 1);
    }
}

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn pair<T>() -> Vec<T> {
    Vec::with_capacity(2)
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(std::vec::Vec::new, pair)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::stub(ValidatedResizePatch::output, Modes::resize)]
#[kani::stub(ValidatedGapsPatch::copies, Modes::gaps)]
#[kani::stub(<[usize]>::sort_unstable_by_key, Pair::<usize>::sorted)]
#[kani::stub(<[usize]>::sort_unstable, sorted)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(3)]
fn disjoint_patch_preview_matches_application_and_fresh_bytes() {
    let before: [u8; 23] = kani::any();
    let input: [u8; 12] = kani::any();
    let (address, addend): (u64, i64) = kani::any();
    let fresh = (i128::from(address) + i128::from(addend)) as u64;
    let plan = super::plan_at(Some(fresh), false, 1);
    let indexed: bool = kani::any();
    use bald_input_patch_spans::{PatchWindow, union::WindowView};
    let protected = WindowView::Explicit(&[PatchWindow { start: 0, end: 8 }]);
    let window = bald_output_patch_validate::ValidatedWindowPatch::for_copy_proof(&input, protected, 10);
    let preview = Preview::disjoint_for_proof(&before, &plan, if indexed { 9 } else { 8 }, window);
    let mut applied = before;
    preview.apply_disjoint_for_proof(&mut applied, indexed);
    let (a, i, b): (u8, u8, u8) = kani::any();
    kani::assume(a <= i && i < b && b <= 23);
    let at = usize::from(i);
    let expected = match i {
        1..=8 => fresh.to_le_bytes()[at - 1],
        18..=21 => input[at - 10],
        _ => before[at],
    };
    let bytes = preview.read(usize::from(a)..usize::from(b)).unwrap();
    assert!(applied[at] == expected);
    assert!(bytes.len() == usize::from(b - a));
    assert!(bytes[usize::from(i - a)] == expected);
    std::mem::forget(preview);
    std::mem::forget(plan);
    kani::cover!(indexed && a == 0 && b == 23 && i == 1 && expected != before[1], "both hits, changed field");
    kani::cover!(indexed && a == 18 && i == 21 && expected != before[21], "changed window tail only");
    kani::cover!(indexed && a == 10 && i == 17 && b == 18 && input[7] != expected, "protected byte");
    kani::cover!(!indexed && a == 4 && b == 20 && i == 18 && expected != before[18], "linear crossing");
}

#[test]
fn both_modes_commit_the_disjoint_tail_and_refuse_overlapping_slots() {
    use super::{DATA, FIELD, OutputPatch, PatchMode, PatchSec, image, plan};
    use bald_input_patch_spans::PatchWindow;
    use bald_output_io::{OutputMode, OutputTransaction};

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("out");
    let mut before = image([0x5a; 10]).to_vec();
    before.resize(DATA + 23, 0x5a);
    before[160] = 23;
    std::fs::write(&path, &before).unwrap();

    // The third edit omits an equal-valued field but still changes the
    // window. The last two must fail before staging.
    for (symbol, addend, start, pending) in [
        (u64::MAX, 2i64, 10, false),
        (0x1234_5678_9abc_def0, -4, 10, false),
        (0x1234_5678_9abc_deef, -3, 10, false),
        (4, 3, 8, false), // the protected part overlaps the field
        (0, 7, 10, true),
    ] {
        let fresh = (i128::from(symbol) + i128::from(addend)) as u64;
        let old = u64::from_le_bytes(before[FIELD..FIELD + 8].try_into().unwrap());
        let mut queued = plan((fresh != old).then_some(fresh), pending);
        let file = &mut queued.files[0];
        let input: [u8; 12] = std::array::from_fn(|i| (symbol as u8).wrapping_add(i as u8));
        file.data = input.to_vec().into();
        file.input_size = 12;
        let mode = PatchMode::Window { windows: vec![PatchWindow { start: 0, end: 8 }].into(), zero_to: 0 };
        file.secs.insert(
            0,
            PatchSec {
                output: Some(OutputPatch { out_off: Some((DATA + start) as u64), size: 12, src_off: 0, mode }),
                section_hash: None,
                window_hash: None,
            },
        );
        let refused = pending || start < 9;
        let mut expected = before.clone();
        if !refused {
            expected[FIELD..FIELD + 8].copy_from_slice(&fresh.to_le_bytes());
            expected[DATA + 18..DATA + 22].copy_from_slice(&input[8..]);
        }
        for reads in [8, 9] {
            let view = Preview::for_reads(&before, &queued, reads);
            assert_eq!(view.is_err(), refused);
            if let Ok(view) = view {
                for lo in DATA..=before.len() {
                    for hi in lo..=before.len() {
                        assert_eq!(view.read(lo..hi).unwrap(), expected[lo..hi], "reads={reads} {lo}..{hi}");
                    }
                }
            }
        }
        let transaction = OutputTransaction::default();
        bald_test_support_par::par(|par| {
            let result = bald_output_patch::patch_output_mode(par, &path, &queued, &transaction, OutputMode::Regular);
            assert_eq!(result.is_err(), refused);
            if result.is_ok() {
                transaction.commit(par).unwrap();
            }
        });
        let after = std::fs::read(&path).unwrap();
        assert_eq!(after, expected);
        before = after;
    }
}
