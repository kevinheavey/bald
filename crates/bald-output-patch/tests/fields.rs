//! Consume the one-file publication contract proved in bald-elf-incr-endbr:
//! an unchanged field has no section, a changed field has one little-endian
//! write, and a pending route cannot be published. Include both neighbours.
#![cfg_attr(kani, feature(allocator_api, vec_push_within_capacity))]
use bald_elf_incr_route::Change;
use bald_input_cache_patch::{FieldTarget, FieldWrite, OutputPatch, PatchFile, PatchMode, PatchPlan, PatchSec};
use bald_output_patch::preview::Preview;

mod disjoint;

const DATA: usize = 192;
const FIELD: usize = DATA + 1;
const LEN: usize = DATA + 10;

fn image(bytes: [u8; 10]) -> [u8; LEN] {
    let mut image = [0; LEN];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16] = 2; // ET_EXEC
    image[18] = 62; // EM_X86_64
    image[20] = 1;
    image[40] = 64;
    image[52] = 64;
    image[58] = 64;
    image[60] = 2;
    image[132] = 1; // SHT_PROGBITS
    image[136] = 2; // SHF_ALLOC
    image[152] = DATA as u8;
    image[160] = 10;
    image[DATA..].copy_from_slice(&bytes);
    image
}

fn plan(value: Option<u64>, pending: bool) -> PatchPlan {
    plan_at(value, pending, FIELD)
}

fn plan_at(value: Option<u64>, pending: bool, at: usize) -> PatchPlan {
    let secs = if let Some(value) = value {
        let write = FieldWrite { target: FieldTarget::Section, output_offset: at as u64, width: 8, value };
        let mode = PatchMode::FieldWrites { writes: vec![write] };
        vec![PatchSec {
            output: Some(OutputPatch { out_off: None, size: 0, src_off: 0, mode }),
            section_hash: None,
            window_hash: None,
        }]
    } else {
        Vec::new()
    };
    let file = PatchFile {
        protected_tails: vec![],
        route_changes: if pending { vec![Change { blob_offset: 0, section: 7, ordinal: 0 }] } else { vec![] },
        member_drifts: None,
        branches_changed: false,
        symbol_sizes_changed: false,
        path: String::new(),
        data: Vec::new().into(),
        input_size: 0,
        secs,
        drifted: vec![],
        symsize_commits: vec![],
        note: bald_input_cache_patch::NoteFields::at_record(0).unwrap(),
        entry_mtime_off: 0,
        new_chash: 0,
        new_patch_check: 0,
        additional_checks: vec![],
        key_renames: vec![],
        verified_time: None,
    };
    PatchPlan {
        lld: true,
        files: vec![file],
        repairs: vec![],
        originals: vec![],
        metadata: None,
        code_rewrites: vec![],
        build_id: None,
    }
}

// A refusal is observed at the result boundary. Neither path should
// render a diagnostic or destroy an error before we inspect that result.
#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_error(_: &mut anyhow::Error) {
    panic!("discarded validation error")
}

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_trace(_: &std::backtrace::Backtrace, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    panic!("unexpected diagnostic")
}

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected diagnostic")
}

// Sorting is the identity on the zero or one entry and zero or one
// match in this fixture. Check the bound at both production sort calls.
#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
struct Single<T>(std::marker::PhantomData<T>);

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
impl<T> Single<T> {
    fn single_entry<K: Ord, F: FnMut(&T) -> K>(entries: &mut [T], _: F) {
        assert!(entries.len() <= 1);
    }
}

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn single_match<T: Ord>(hits: &mut [T]) {
    assert!(hits.len() <= 1);
}

// Other modes are impossible and must fail if dispatched. Avoid
// expanding instruction padding and arbitrary copy windows for them.
#[cfg(kani)]
use bald_output_patch_validate::{
    ValidatedCopy, ValidatedGapsPatch, ValidatedRange, ValidatedResizePatch, ValidatedWindowPatch,
};

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
struct Modes<'a>(std::marker::PhantomData<&'a ()>);

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
impl<'a> Modes<'a> {
    fn resize(_: &ValidatedResizePatch<'a>) -> ValidatedRange {
        panic!("unexpected resize")
    }

    fn window(_: &ValidatedWindowPatch<'a>) -> ValidatedRange {
        panic!("unexpected window")
    }

    fn gaps<'b>(_: &'b ValidatedGapsPatch<'a>) -> &'b [ValidatedCopy<'a>] {
        panic!("unexpected gaps")
    }
}

// Omit allocation growth. Even the indexed path must fit one hit.
#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn empty<T>() -> Vec<T> {
    Vec::with_capacity(1)
}

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn reserved_push<T, A: std::alloc::Allocator>(items: &mut Vec<T, A>, item: T) {
    assert!(items.push_within_capacity(item).is_ok());
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(std::vec::Vec::new, empty)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::stub(ValidatedResizePatch::output, Modes::resize)]
#[kani::stub(ValidatedWindowPatch::output, Modes::window)]
#[kani::stub(ValidatedGapsPatch::copies, Modes::gaps)]
#[kani::stub(<[usize]>::sort_unstable_by_key, Single::<usize>::single_entry)]
#[kani::stub(<[usize]>::sort_unstable, single_match)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::unwind(2)]
fn one_field_preview_and_application_match_fresh_bytes() {
    // Universal old bytes include every successful first edit. Each accepted
    // step must establish the same image as fresh evaluation for the next.
    let before = image(kani::any());
    let old = u64::from_le_bytes(before[FIELD..FIELD + 8].try_into().unwrap());
    let address: u64 = kani::any();
    let addend: i64 = kani::any();
    let fresh = (i128::from(address) + i128::from(addend)) as u64;
    let pending = kani::any();
    let repair = (fresh != old).then_some(fresh);
    let plan = plan(repair, pending);
    let indexed: bool = kani::any();
    let preview = Preview::for_data_proof(&before, &plan, if indexed { 9 } else { 8 });
    assert!(preview.is_err() == pending);
    if pending {
        // Observe the verdict before diagnostic rendering and cleanup.
        std::mem::forget(preview);
        std::mem::forget(plan);
        kani::cover!(pending && repair.is_some(), "pending route blocks a ready field");
        return;
    }
    let preview = preview.ok().unwrap();
    let mut applied = before;
    preview.apply_fields_for_proof(&mut applied, indexed, repair.is_some());
    let mut expected = before;
    expected[FIELD..FIELD + 8].copy_from_slice(&fresh.to_le_bytes());
    let (a, b): (u8, u8) = kani::any();
    kani::assume(a <= b && b <= 10);
    let window = DATA + usize::from(a)..DATA + usize::from(b);
    let bytes = preview.read(window.clone()).unwrap();
    assert!(bytes.len() == window.len());
    let i = usize::from(kani::any::<u8>());
    kani::assume(i < LEN);
    assert!(applied[i] == expected[i]);
    if window.contains(&i) {
        assert!(bytes[i - window.start] == expected[i]);
    }
    std::mem::forget(preview);
    std::mem::forget(plan);
    kani::cover!(indexed && repair.is_some() && a == 0 && b == 10, "indexed full field and neighbours");
    kani::cover!(!indexed && repair.is_some() && a == 2 && b == 6, "linear partial read");
    kani::cover!(indexed && repair.is_none() && a == 1 && b == 9, "no-op second edit");
}

#[test]
fn two_edits_preview_and_commit_only_the_fresh_field() {
    use bald_output_io::{OutputMode, OutputTransaction};

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("out");
    let mut before = image([0x5a; 10]);
    let (arch, ranges) = bald_output_patch_validate::patched_exec_ranges(&before).unwrap();
    assert!(matches!(arch, bald_elf_types::Arch::X86_64) && ranges.is_empty());
    std::fs::write(&path, before).unwrap();
    // Two accepted edits, a no-op and a blocked edit. The current
    // file, including its neighbours, supplies the input to each step.
    for (symbol, addend, pending) in
        [(u64::MAX, 2i64, false), (0x1234_5678_9abc_def0, -4, false), (0x1234_5678_9abc_deef, -3, false), (0, 7, true)]
    {
        let fresh = (i128::from(symbol) + i128::from(addend)) as u64;
        let old = u64::from_le_bytes(before[FIELD..FIELD + 8].try_into().unwrap());
        let plan = plan((fresh != old).then_some(fresh), pending);
        let mut expected = before;
        if !pending {
            expected[FIELD..FIELD + 8].copy_from_slice(&fresh.to_le_bytes());
        }
        for reads in [8, 9] {
            let view = Preview::for_reads(&before, &plan, reads);
            assert_eq!(view.is_err(), pending);
            if let Ok(view) = view {
                for lo in DATA..=LEN {
                    for hi in lo..=LEN {
                        assert_eq!(view.read(lo..hi).unwrap(), expected[lo..hi]);
                    }
                }
            }
        }
        let transaction = OutputTransaction::default();
        bald_test_support_par::par(|par| {
            let result = bald_output_patch::patch_output_mode(par, &path, &plan, &transaction, OutputMode::Regular);
            assert_eq!(result.is_err(), pending);
            if let Ok(dirty) = result {
                assert_eq!(dirty.len(), usize::from(old != fresh));
                if old != fresh {
                    assert_eq!(dirty[0], FIELD..FIELD + 8);
                }
                transaction.commit(par).unwrap();
            }
        });
        let after = std::fs::read(&path).unwrap();
        assert_eq!(after, expected);
        before.copy_from_slice(&after);
    }
}
