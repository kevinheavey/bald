//! Consume the one-file publication contract proved in bald-elf-incr-endbr:
//! an unchanged field has no section, a changed field has one little-endian
//! write, and a pending route cannot be published. Include both neighbours.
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
