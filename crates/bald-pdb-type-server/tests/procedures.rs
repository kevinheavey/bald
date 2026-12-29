use bald_pdb_msf_file::write::write_msf;
use bald_pdb_type_server::procedures::Procedures;
use std::path::Path;

fn dependency(path: &Path, id: u8, age: u32) -> Vec<u8> {
    let mut data = [4u32, 0x15150000].map(u32::to_le_bytes).concat();
    data.extend([id; 16]);
    data.extend(age.to_le_bytes());
    data.extend(path.to_str().unwrap().bytes());
    data.push(0);
    data.resize(data.len().next_multiple_of(4), 0);
    let len = u16::try_from(data.len() - 6).unwrap();
    data[4..6].copy_from_slice(&len.to_le_bytes());
    data
}

fn server(path: &Path, id: u8, shift: bool) {
    let mut info = vec![0; 12];
    info[8] = 3;
    info.extend([id; 16]);
    let mut ipi = vec![0; 56];
    let count = 1 + u32::from(shift);
    for (i, word) in [20040203, 56, 0x1000, 0x1000 + count, 16 * count].into_iter().enumerate() {
        ipi[4 * i..4 * i + 4].copy_from_slice(&word.to_le_bytes());
    }
    if shift {
        ipi.extend([0x1601000eu32, 0, 0x74, 103].map(u32::to_le_bytes).concat());
    }
    ipi.extend([0x1601000eu32, 0, 0x74, 102].map(u32::to_le_bytes).concat());
    // Deliberately invalid TPI. Procedure lookup needs only info and IPI.
    bald_test_support_par::par(|par| {
        write_msf(par, &[&[][..], &info, b"bad", &[], &ipi], Some(512), &mut |len, fill| {
            let mut bytes = vec![0; len];
            fill(&mut bytes)?;
            std::fs::write(path, bytes)?;
            Ok(())
        })
        .unwrap();
    });
}

#[test]
fn type_server_identity_and_procedure_collisions() {
    let dir = tempfile::tempdir().unwrap();
    let left = dir.path().join("left.pdb");
    let right = dir.path().join("right.pdb");
    server(&left, 1, false);
    server(&right, 2, true);
    let a = dependency(&left, 1, 2);
    let b = dependency(&right, 2, 3);
    let old = dependency(&left, 1, 4);
    let wrong = dependency(&left, 9, 3);
    let mut owners = Procedures::default();
    assert!(owners.add(0, &old, true).is_err());
    assert!(owners.add(0, &wrong, true).is_err());
    owners.add(0, &a, true).unwrap();
    owners.add(1, &b, true).unwrap();
    assert_eq!(owners.owner(0x1000, b"f").unwrap(), 0);
    assert_eq!(owners.owner(0x1001, b"f").unwrap(), 1);
    assert!(owners.owner(0x1001, b"other").is_err());
    std::fs::remove_file(&left).unwrap();
    owners.add(2, &a, true).unwrap();
    assert!(owners.owner(0x1000, b"f").is_err());
    assert_eq!(owners.owner(0x1001, b"f").unwrap(), 1);
}
