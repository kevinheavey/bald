use bald_pdb_incremental_frames::replace;
use bald_pdb_model::Module;
use rustc_hash::FxHashMap;

fn frame(rva: u32, size: u32, program: u32) -> [u8; 32] {
    let mut record = [0; 32];
    record[..4].copy_from_slice(&rva.to_le_bytes());
    record[4..8].copy_from_slice(&size.to_le_bytes());
    record[20..24].copy_from_slice(&program.to_le_bytes());
    record
}

/// Two modules' code in the image's first section, at 0x1000.
fn dbi(new_fpo: u16) -> Vec<u8> {
    let mut dbi = vec![0; 64];
    dbi[28..32].copy_from_slice(&(4u32 + 2 * 28).to_le_bytes());
    dbi.extend([0; 4]);
    for (module, offset) in [(0u16, 0u32), (1, 0x100)] {
        let mut contribution = [0; 28];
        contribution[..2].copy_from_slice(&1u16.to_le_bytes());
        contribution[4..8].copy_from_slice(&offset.to_le_bytes());
        contribution[8..12].copy_from_slice(&0x100u32.to_le_bytes());
        contribution[16..18].copy_from_slice(&module.to_le_bytes());
        dbi.extend(contribution);
    }
    for entry in 0..11 {
        dbi.extend(
            if entry == 5 {
                7
            } else if entry == 9 {
                new_fpo
            } else {
                u16::MAX
            }
            .to_le_bytes(),
        );
    }
    dbi
}

#[test]
fn a_modules_frames_change_and_the_others_stay() {
    let old = [frame(0x1000, 9, 1), frame(0x1100, 8, 1), frame(0x1140, 7, 1), frame(0x1200, 6, 1)];
    let mut headers = vec![0; 40];
    headers[12..16].copy_from_slice(&0x1000u32.to_le_bytes());
    let stream = |index| Ok(if index == 7 { headers.clone() } else { old.concat() });
    let names = FxHashMap::from_iter([("program", 5)]);
    let run = |dbi: &[u8], frames: &[([u8; 32], String)]| {
        let module = Module { frame_data: frames.to_vec(), ..Module::default() };
        replace(dbi, &[(1, &module)], &names, stream)
    };
    let new = (frame(0x1150, 3, 99), "program".to_owned());
    let expected = [old[0], frame(0x1150, 3, 5), old[3]].concat();
    assert_eq!(run(&dbi(9), std::slice::from_ref(&new)).unwrap(), Some((9, expected)));
    assert!(run(&dbi(9), &[(new.0, "unknown".to_owned())]).is_err());
    // Another module's code.
    assert!(run(&dbi(9), &[(frame(0x1010, 3, 99), "program".to_owned())]).is_err());
    // Without the stream, there must be nothing to write.
    assert_eq!(run(&dbi(u16::MAX), &[]).unwrap(), None);
    assert!(run(&dbi(u16::MAX), std::slice::from_ref(&new)).is_err());
}

#[test]
fn code_with_the_frames_of_two_functions_is_not_patched() {
    let old = [frame(0x1100, 8, 1), frame(0x1100, 9, 1)].concat();
    let mut headers = vec![0; 40];
    headers[12..16].copy_from_slice(&0x1000u32.to_le_bytes());
    let stream = |index| Ok(if index == 7 { headers.clone() } else { old.clone() });
    let module = Module { frame_data: vec![(frame(0x1100, 7, 1), "program".to_owned())], ..Module::default() };
    let names = FxHashMap::from_iter([("program", 5)]);
    assert!(replace(&dbi(9), &[(1, &module)], &names, stream).is_err());
    assert!(replace(&dbi(9), &[(0, &Module::default())], &names, stream).is_ok());
}
