use bald_pdb_index::records::{Records, Runs};

#[test]
fn lengths_and_names_can_span_several_out_of_order_runs() {
    let old = b"\x04\x00abcd\x09\x00efghijklm\x00\x00";
    let tail = b"\x04\x00wxyz";
    let flat = Records::from(old.as_slice());
    for first in 0..=old.len() {
        for second in first..=old.len() {
            let file = [&old[second..], &old[first..second], &old[..first]].concat();
            let ranges = [(old.len() - first, first), (old.len() - second, second - first), (0, old.len() - second)];
            let runs = Runs::new(&file, &ranges).unwrap();
            let records = Records::new(Some(&runs), tail);
            for offset in 0..old.len() as u32 {
                assert_eq!(records.at(offset).ok(), flat.at(offset).ok());
            }
            assert_eq!(records.prefix_len(), old.len());
            assert_eq!(records.at(old.len() as u32).unwrap(), tail);
            assert!(records.at(u32::MAX).is_err());
        }
    }
}

#[test]
fn straddling_maximum_length_record_is_bounded_by_the_old_end() {
    let start = 99_000;
    let mut file = vec![7; start + 65537];
    file[start..start + 2].copy_from_slice(&u16::MAX.to_le_bytes());
    for at in [start + 1, start + 100, start + 65536] {
        for cut in [0, 1] {
            let runs = Runs::new(&file, &[(0, at), (at, file.len() - at - cut)]).unwrap();
            let records = Records::new(Some(&runs), b"\x02\x00xx");
            assert_eq!(records.at(start as u32).ok(), (cut == 0).then_some(&file[start..]));
        }
    }
    assert!(Runs::new(&file, &[(usize::MAX, 9)]).is_none());
    assert!(Runs::new(&file, &[(2, usize::MAX)]).is_none());
    assert!(Runs::new(&file, &[(2, 1); 64]).is_none());
}
