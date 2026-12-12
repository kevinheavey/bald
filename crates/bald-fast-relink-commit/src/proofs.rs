//! Symbolic refinement of a validated fixed-layout write. The native
//! transition test exercises the producer and wire encoder with actual ELF inputs.
use bald_elf_incr_route::{Change, scalar_changes};
use bald_elf_types::{Arch, R_X86_64_64};
use bald_input_cache_format::CacheEntryRecord;
use bald_input_cache_patch::{PatchFile, PatchMode, PatchPlan, PatchSec};
use bald_input_patch_spans::PatchWindow;
use bald_output_patch_validate::{ValidatedWindowPatch, validate_patch_plan};
use bald_output_patch_windows::copy_window;

#[allow(dead_code, reason = "named only by kani::stub")]
fn unexpected_loader(_: &[u8], _: &PatchPlan) -> anyhow::Result<()> {
    unreachable!("a pending binding reached loader validation")
}

const SIZE: usize = 0;
const HASH: usize = 8;
const ENTRY_TIME: usize = 64;

fn record(symbol_index: u32, addend: i64) -> [u8; 24] {
    let mut row = [0; 24];
    row[8..16].copy_from_slice(&((u64::from(symbol_index) << 32) | u64::from(R_X86_64_64)).to_le_bytes());
    row[16..].copy_from_slice(&addend.to_le_bytes());
    row
}

// Independent cold writer for a 12-byte contribution surrounded by other bytes.
fn cold(mut file: [u8; 16], start: usize, raw: [u8; 12], address: u64) -> [u8; 16] {
    file[start..start + 12].copy_from_slice(&raw);
    file[start..start + 8].copy_from_slice(&address.to_le_bytes());
    file
}

// A single fixed-position absolute relocation can switch its symbol, its
// addend or both. This is the producer obligation used by the two cases below.
#[kani::proof]
#[kani::unwind(25)]
fn changing_either_dependency_emits_a_binding_obligation() {
    let (old_symbol, new_symbol): (u32, u32) = kani::any();
    let (old_addend, new_addend): (i64, i64) = kani::any();
    let changes = scalar_changes(Arch::X86_64, &record(old_symbol, old_addend), &record(new_symbol, new_addend));
    assert_eq!(changes.is_some(), (old_symbol, old_addend) != (new_symbol, new_addend));
    if let Some(changes) = changes {
        let [change] = changes.as_slice() else { panic!("exactly one changed relocation") };
        assert_eq!(change.ordinal, 0);
    }
    kani::cover!(old_symbol != new_symbol && old_addend == new_addend, "retargeted relocation");
    kani::cover!(old_symbol == new_symbol && old_addend != new_addend, "changed addend");
}

fn plan(
    new: [u8; 12],
    start: usize,
    content_hash: u64,
    section_hash: u64,
    blob_check: u32,
    pending: Vec<Change>,
) -> PatchPlan {
    PatchPlan {
        files: vec![PatchFile {
            route_changes: pending,
            data: new.to_vec().into(),
            secs: vec![PatchSec {
                output: Some(bald_input_cache_patch::OutputPatch {
                    out_off: Some(start as u64),
                    size: 12,
                    src_off: 0,
                    mode: PatchMode::Window { windows: vec![PatchWindow { start: 0, end: 8 }].into(), zero_to: 0 },
                }),
                section_hash: Some(bald_input_cache_patch::SectionHash { offset: 240, value: section_hash }),
                window_hash: None,
            }],
            protected_tails: vec![],
            member_drifts: None,
            branches_changed: false,
            symbol_sizes_changed: false,
            path: String::new(),
            input_size: 12,
            drifted: vec![],
            symsize_commits: vec![],
            note_size_off: SIZE,
            note_mtime_off: 24,
            note_chash_off: HASH,
            entry_mtime_off: ENTRY_TIME,
            new_chash: content_hash,
            new_patch_check: blob_check,
            additional_checks: vec![],
            key_renames: vec![],
            verified_time: None,
        }],
        lld: false,
        metadata: None,
        originals: vec![],
        repairs: vec![],
        code_rewrites: vec![],
        build_id: None,
    }
}

// Any attempt to proceed into loader validation fails this proof. The actual
// validator has only read-only access to the previous output and plan.
#[kani::proof]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(bald_output_patch_validate::loader::check, unexpected_loader)]
#[kani::unwind(2)]
fn a_pending_binding_obligation_refuses_publication() {
    let pending = vec![Change { blob_offset: kani::any(), section: kani::any(), ordinal: kani::any() }];
    let plan = plan([0; 12], 2, 0, 0, 0, pending);
    let verdict = validate_patch_plan(&[0; 16], &plan);
    assert!(verdict.is_err());
    // The observable verdict precedes diagnostic formatting and cleanup.
    std::mem::forget(verdict);
    std::mem::forget(plan);
}

#[kani::proof]
#[kani::unwind(3)]
fn a_validated_window_and_cache_fields_match_a_cold_step() {
    let symbol: u64 = kani::any();
    let addend: i64 = kani::any();
    let address = symbol.wrapping_add_signed(addend);
    let (old, new): ([u8; 12], [u8; 12]) = kani::any();
    let start = usize::from(kani::any::<u8>() % 5);
    let surroundings = kani::any();
    let mut image = cold(surroundings, start, old, address);
    let (content_hash, section_hash, blob_check) = kani::any();
    let plan = plan(new, start, content_hash, section_hash, blob_check, vec![]);
    let patch = ValidatedWindowPatch::fixed_absolute_for_proof(&new, start, &image);
    copy_window(&mut image[patch.output().as_range()], &patch);
    let image_byte = usize::from(kani::any::<u8>() % 16);
    assert_eq!(image[image_byte], cold(surroundings, start, new, address)[image_byte]);

    // Project each actual store onto one arbitrary byte. This checks even
    // bytes outside the four cache fields, without unrolling a cache scan.
    let witness = usize::from(kani::any::<u8>());
    let before: u8 = kani::any();
    let mut after = before;
    assert!(crate::write_patch_fields(&plan, &mut |at, bytes| {
        assert!(at + bytes.len() <= 256);
        if (at..at + bytes.len()).contains(&witness) {
            after = bytes[witness - at];
        }
        true
    }));
    let check = CacheEntryRecord::patch_check_field_offset(ENTRY_TIME);
    let expected = match witness {
        0..8 => 12u64.to_le_bytes()[witness],
        8..16 => content_hash.to_le_bytes()[witness - 8],
        240..248 => section_hash.to_le_bytes()[witness - 240],
        i if (check..check + 4).contains(&i) => blob_check.to_le_bytes()[i - check],
        _ => before,
    };
    assert_eq!(after, expected);
    std::mem::forget(plan);
}
