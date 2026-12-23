// The queued order is deliberately the opposite of destination order.
// The first eight bytes of the window are protected. Only its tail is copied.
use super::Preview;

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
