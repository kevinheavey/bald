use bald_pdb_msf::msf::{Kept, Reader, Rewrite};
use bald_pdb_msf_file::write::build_msf_with_block_size;
use std::collections::BTreeMap;

#[test]
fn appending_matches_whole_stream_replacement_in_all_three_writers() {
    bald_test_support_par::par(|par| {
        for bs in [512usize, 4096, 32768] {
            for size in [0, 3, bs * 3, bs * 8 - 1, bs * 8 + 27] {
                let old: Vec<_> = (0..size).map(|p| p.wrapping_mul(7) as u8).collect();
                let input = [vec![1; bs + 4], old.clone(), vec![2; bs * 2 + 9]];
                let file = build_msf_with_block_size(par, &input, bs).unwrap();
                let reader = Reader::new(&file).unwrap();
                for extra in [0, 1, 13, bs * 3 + 1] {
                    let added = vec![42; extra];
                    let mut whole = old.clone();
                    whole.extend_from_slice(&added);
                    let other = BTreeMap::from([(0, vec![4; bs + 17]), (2, vec![8; bs * 2 + 9])]);
                    let mut updates = other.clone();
                    updates.insert(1, whole.clone());
                    let same = size.div_ceil(bs) == whole.len().div_ceil(bs);
                    for grow in [true, false] {
                        let requested = Some(bs as u32);
                        let expected = reader.write_back(par, updates.clone(), requested, grow, &Kept::new()).unwrap();
                        let result = reader
                            .write_back_with_append(
                                par,
                                other.clone(),
                                requested,
                                grow,
                                &Kept::new(),
                                Some((1, added.clone())),
                            )
                            .unwrap();
                        assert_eq!(
                            result.how,
                            if same {
                                Rewrite::Pages
                            } else if grow {
                                Rewrite::Grow
                            } else {
                                Rewrite::Repack
                            }
                        );
                        assert_eq!(result.len, expected.len);
                        assert_eq!(result.writes, expected.writes);
                        let mut patched = file.clone();
                        patched.resize(result.len, 0);
                        for (at, data) in result.writes {
                            patched[at..at + data.len()].copy_from_slice(&data);
                        }
                        let after = Reader::new(&patched).unwrap();
                        after.unaliased().unwrap();
                        for (&i, data) in &updates {
                            assert_eq!(&after.stream(par, i).unwrap().unwrap(), data);
                        }
                    }
                }
            }
        }
    })
}

#[test]
fn append_needs_an_existing_stream_with_no_other_edits() {
    bald_test_support_par::par(|par| {
        let file = build_msf_with_block_size(par, &[vec![1; 513]], 512).unwrap();
        let reader = Reader::new(&file).unwrap();
        let rejected = |i, updates, kept| {
            reader.write_back_with_append(par, updates, None, true, &kept, Some((i, vec![8]))).is_err()
        };
        assert!(rejected(1, BTreeMap::new(), Kept::new()));
        assert!(rejected(0, BTreeMap::from([(0, vec![])]), Kept::new()));
        assert!(rejected(0, BTreeMap::new(), Kept::from([(0, vec![])])));
    })
}
