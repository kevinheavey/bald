use bald_input_cache_patch::{PatchFile, PatchMode, PatchPlan, PatchSec};
use bald_input_patch_spans::PatchWindow;
use bald_input_patch_spans::union::{RegularWindows, WindowUnion};
use bald_output_patch_validate::{ValidatedPatchOperation, validate_patch_plan};
use bald_output_patch_windows::{copy_window, parallel_windows};
use bald_test_support_base::bytes::write_word;
use rayon::ThreadPoolBuilder;

fn fixture() -> (Vec<u8>, PatchPlan, Vec<u8>) {
    const SIZE: usize = 128 << 10;
    let mut image = vec![0x7d; 0x400 + 40 * (SIZE + 17) + 0x100];
    image[..0x400].fill(0);
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    let len = image.len();
    for (at, width, value) in [
        (16, 2, 2),
        (18, 2, 62),
        (20, 4, 1),
        (40, 8, 64),
        (52, 2, 64),
        (58, 2, 64),
        (60, 2, 3),
        (62, 2, 2),
        (128, 4, 1),
        (132, 4, 1),
        (136, 8, 6),
        (144, 8, 0x400400),
        (152, 8, 0x400),
        (160, 8, (len - 0x400) as u64),
        (196, 4, 3),
        (216, 8, 0x200),
        (224, 8, 7),
    ] {
        write_word(&mut image, at, width, value, false);
    }
    image[0x200..0x207].copy_from_slice(b"\0.text\0");
    let mut expected = image.clone();
    let mut files = Vec::new();
    for index in 0..40 {
        let at = 0x400 + index * (SIZE + 17);
        let data: Vec<u8> = (0..SIZE).map(|j| ((index * 17 + j * 29) % 251) as u8).collect();
        for (j, &value) in data.iter().enumerate() {
            // Independent byte mask, including both boundary windows and a
            // window crossing the middle of the contribution.
            if j >= 8 && !(SIZE / 2 - 7..SIZE / 2 + 9).contains(&j) && j < SIZE - 8 {
                expected[at + j] = value;
            }
        }
        files.push(PatchFile {
            protected_tails: Vec::new(),
            route_changes: Vec::new(),
            member_drifts: None,
            branches_changed: false,
            symbol_sizes_changed: false,
            path: format!("input-{index}.o"),
            data: data.into(),
            input_size: SIZE as u64,
            secs: vec![PatchSec {
                output: Some(bald_input_cache_patch::OutputPatch {
                    out_off: Some(at as u64),
                    size: SIZE as u64,
                    src_off: 0,
                    mode: PatchMode::Window {
                        windows: vec![
                            PatchWindow { start: 0, end: 8 },
                            PatchWindow { start: SIZE / 2 - 7, end: SIZE / 2 + 9 },
                            PatchWindow { start: SIZE - 8, end: SIZE },
                        ]
                        .into(),
                        zero_to: 0,
                    },
                }),
                section_hash: None,
                window_hash: None,
            }],
            drifted: Vec::new(),
            symsize_commits: Vec::new(),
            note: bald_input_cache_patch::NoteFields::at_record(index * 64).unwrap(),
            entry_mtime_off: 0,
            new_chash: 0,
            new_patch_check: 0,
            additional_checks: Vec::new(),
            key_renames: Vec::new(),
            verified_time: None,
        });
    }
    files.reverse(); // Execution must not depend on contribution ordering.
    let plan = PatchPlan {
        lld: false,
        originals: Vec::new(),
        repairs: Vec::new(),
        code_rewrites: Vec::new(),
        metadata: None,
        files,
        build_id: None,
    };
    (image, plan, expected)
}

#[test]
fn serial_and_parallel_copies_preserve_every_protected_and_surrounding_byte() {
    let (image, plan, expected) = fixture();
    let (operations, _) = validate_patch_plan(&image, &plan).unwrap().into_parts();
    let mut unscheduled = image.clone();
    assert!(!bald_test_support_par::par(|par| parallel_windows(par, &mut unscheduled, &operations)));
    assert_eq!(unscheduled, image, "do not create an implicit global pool");
    let mut serial = image.clone();
    bald_test_support_par::install(&ThreadPoolBuilder::new().num_threads(1).build().unwrap(), |_| {
        assert!(!bald_test_support_par::par(|par| parallel_windows(par, &mut serial, &operations)));
    });
    assert_eq!(serial, image, "abstaining must not mutate any bytes");
    for operation in &operations {
        if let ValidatedPatchOperation::Window(patch) = operation {
            copy_window(&mut serial[patch.output().as_range()], patch);
        }
    }
    assert_eq!(serial, expected);
    for threads in [2, 4] {
        let mut actual = image.clone();
        bald_test_support_par::install(&ThreadPoolBuilder::new().num_threads(threads).build().unwrap(), |_| {
            assert!(bald_test_support_par::par(|par| parallel_windows(par, &mut actual, &operations)));
        });
        assert_eq!(actual, expected, "workers={threads}");
    }
}

#[test]
fn overlaps_short_outputs_mixed_programs_and_slack_fills_abstain_without_mutation() {
    let (image, mut plan, _) = fixture();
    let pool = ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    let (mut operations, _) = validate_patch_plan(&image, &plan).unwrap().into_parts();
    let (duplicate, _) = validate_patch_plan(&image, &plan).unwrap().into_parts();
    operations.extend(duplicate);
    let mut actual = image.clone();
    assert!(!bald_test_support_par::install(&pool, |par| parallel_windows(par, &mut actual, &operations)));
    assert_eq!(actual, image);
    drop(operations);
    let (operations, _) = validate_patch_plan(&image, &plan).unwrap().into_parts();
    let mut short = image[..64].to_vec();
    assert!(!bald_test_support_par::install(&pool, |par| parallel_windows(par, &mut short, &operations)));
    assert_eq!(short, image[..64]);
    drop(operations);
    let extended = plan.files[0].secs[0].output.as_ref().unwrap().size + 1;
    if let PatchMode::Window { zero_to, .. } = &mut plan.files[0].secs[0].output.as_mut().unwrap().mode {
        *zero_to = extended;
    }
    let (operations, _) = validate_patch_plan(&image, &plan).unwrap().into_parts();
    assert!(!bald_test_support_par::install(&pool, |par| parallel_windows(par, &mut actual, &operations)));
    assert_eq!(actual, image);
    drop(operations);
    plan.files[0].secs[0].output.as_mut().unwrap().mode = PatchMode::Gaps { copies: Vec::new(), zero_to: 0 };
    let (operations, _) = validate_patch_plan(&image, &plan).unwrap().into_parts();
    assert!(!bald_test_support_par::install(&pool, |par| parallel_windows(par, &mut actual, &operations)));
    assert_eq!(actual, image);
}

#[test]
fn threshold_counts_nonempty_ranges_and_only_unprotected_bytes() {
    let (image, mut plan, _) = fixture();
    let pool = ThreadPoolBuilder::new().num_threads(3).build().unwrap();
    // One empty range shares its start with a real contribution.
    // The other 31 or 32 touch each other, in reverse file order.
    for (nonempty, hidden, parallel) in [(31, 0, false), (32, 1, false), (32, 0, true)] {
        let mut expected = image.clone();
        let mut at = 0x413;
        let mut left = 4 << 20;
        plan.files.truncate(33);
        for (index, file) in plan.files.iter_mut().rev().enumerate() {
            let size = if index < 33 - nonempty { 0 } else { left / (33 - index) };
            let skip = if index == 32 { hidden } else { 0 };
            let data = vec![index as u8; size];
            expected[at + skip..at + size].copy_from_slice(&data[skip..]);
            file.data = data.into();
            file.input_size = size as u64;
            let output = file.secs[0].output.as_mut().unwrap();
            output.out_off = Some(at as u64);
            output.size = size as u64;
            let windows = if skip == 0 { Vec::new() } else { vec![PatchWindow { start: 0, end: skip }] };
            output.mode = PatchMode::Window { windows: windows.into(), zero_to: 0 };
            at += size;
            left -= size;
        }
        assert_eq!(left, 0);
        let (operations, _) = validate_patch_plan(&image, &plan).unwrap().into_parts();
        assert_eq!(operations.len(), 33);
        let mut actual = image.clone();
        let used = bald_test_support_par::install(&pool, |par| parallel_windows(par, &mut actual, &operations));
        assert_eq!(used, parallel, "nonempty={nonempty} hidden={hidden}");
        assert_eq!(&actual, if parallel { &expected } else { &image });
    }
}

#[test]
fn small_unaligned_gaps_match_the_whole_image_oracle_in_serial_and_parallel() {
    let (image, mut plan, _) = fixture();
    let len = plan.files[0].secs[0].output.as_ref().unwrap().size as usize;
    for width in [4, 8] {
        let pool = ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        for gap in 0..=17 {
            let windows: Vec<_> = (0..32)
                .map(|i| {
                    let start = 3 + i * (width + gap);
                    PatchWindow { start, end: start + width }
                })
                .collect();
            // Model a complete copy, then restore the protected bytes from the original image.
            let mut expected = image.clone();
            for file in &plan.files {
                let at = file.secs[0].output.as_ref().unwrap().out_off.unwrap() as usize;
                let output = &mut expected[at..at + len];
                output.copy_from_slice(&file.data);
                for w in &windows {
                    output[w.start..w.end].copy_from_slice(&image[at + w.start..at + w.end]);
                }
            }
            for compact in [false, true] {
                for file in &mut plan.files {
                    file.secs[0].output.as_mut().unwrap().mode = PatchMode::Window {
                        windows: if compact {
                            WindowUnion::Regular(RegularWindows::with_width(3, width + gap, 32, width, len).unwrap())
                        } else {
                            windows.clone().into()
                        },
                        zero_to: 0,
                    };
                }
                let (operations, _) = validate_patch_plan(&image, &plan).unwrap().into_parts();
                let mut serial = image.clone();
                for operation in &operations {
                    if let ValidatedPatchOperation::Window(patch) = operation {
                        copy_window(&mut serial[patch.output().as_range()], patch);
                    }
                }
                assert_eq!(serial, expected, "serial width={width} gap={gap} compact={compact}");
                let mut parallel = image.clone();
                assert!(bald_test_support_par::install(&pool, |par| parallel_windows(par, &mut parallel, &operations)));
                assert_eq!(parallel, expected, "parallel width={width} gap={gap} compact={compact}");
            }
        }
    }
}
