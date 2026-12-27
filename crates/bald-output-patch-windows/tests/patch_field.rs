use bald_elf_types::Arch;
use bald_input_cache_patch::{
    FieldTarget, FieldWrite, NoteFields, OutputPatch, PatchFile, PatchMode, PatchPlan, PatchSec,
};
use bald_input_patch_spans::{merged_windows, relocations::windows_of};
use bald_output_patch_validate::{ValidatedPatchOperation, validate_patch_plan};
use bald_output_patch_windows::{Slack, write_operation};

fn plan(mode: PatchMode) -> PatchPlan {
    let (out_off, size) = if matches!(mode, PatchMode::FieldWrites { .. }) { (None, 0) } else { (Some(1), 8) };
    let file = PatchFile {
        path: "field.o".into(),
        data: vec![1, 2, 0, 0, 0, 0, 7, 8].into(),
        input_size: 8,
        secs: vec![PatchSec {
            output: Some(OutputPatch { out_off, size, src_off: 0, mode }),
            section_hash: None,
            window_hash: None,
        }],
        protected_tails: vec![],
        route_changes: vec![],
        member_drifts: None,
        branches_changed: false,
        symbol_sizes_changed: false,
        drifted: vec![],
        symsize_commits: vec![],
        note: NoteFields::at_record(0).unwrap(),
        entry_mtime_off: 0,
        new_chash: 0,
        new_patch_check: 0,
        additional_checks: vec![],
        key_renames: vec![],
        verified_time: None,
    };
    PatchPlan {
        files: vec![file],
        originals: vec![],
        repairs: vec![],
        code_rewrites: vec![],
        metadata: None,
        build_id: None,
        lld: false,
    }
}

fn field(output_offset: u64, width: u8) -> FieldWrite {
    FieldWrite { output_offset, width, value: (-8_i64) as u64, target: FieldTarget::Section }
}

#[test]
fn field_and_window_have_complementary_effects() {
    let mut image = [90, 11, 12, 13, 14, 15, 16, 17, 18, 91];
    let slack = Slack { arch: Arch::X86_64, lld: false, exec_ranges: &[] };
    let repair = plan(PatchMode::FieldWrites { writes: vec![field(3, 4)] });
    let (ops, _) = validate_patch_plan(&image, &repair).unwrap().into_parts();
    assert!(matches!(ops.as_slice(), [ValidatedPatchOperation::FieldWrite(_)]));
    write_operation(&mut image, &ops[0], &slack);
    assert_eq!(image, [90, 11, 12, 248, 255, 255, 255, 17, 18, 91]);

    // The next edit changes both gaps around R_X86_64_PC32 at section offset 2.
    let ranges = windows_of(Arch::X86_64, [Some((2, 2, 0))].into_iter(), 8, true, &mut false).unwrap();
    let copy = plan(PatchMode::Window { windows: merged_windows(ranges).into(), zero_to: 0 });
    let (ops, _) = validate_patch_plan(&image, &copy).unwrap().into_parts();
    assert!(matches!(ops.as_slice(), [ValidatedPatchOperation::Window(_)]));
    write_operation(&mut image, &ops[0], &slack);
    assert_eq!(image, [90, 1, 2, 248, 255, 255, 255, 7, 8, 91]);
}

#[test]
fn reject_invalid_field_ranges_before_writing() {
    for writes in [vec![field(3, 0)], vec![field(0, 9)], vec![field(7, 4)], vec![field(3, 4), field(6, 2)]] {
        assert!(validate_patch_plan(&[0; 10], &plan(PatchMode::FieldWrites { writes })).is_err());
    }
}
