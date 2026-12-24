use bald_pdb_incremental_jumps::{Jump, Jumps, trampolines};

fn jump(from: u32, to: u32) -> Jump {
    Jump { from: (1, from), to: (2, to), size: 5 }
}

/// As cvinfo.h lays out TRAMPOLINESYM: kind, size, both offsets, then both
/// sections.
fn record(from: u32, to: u32) -> Vec<u8> {
    let mut out = vec![18, 0, 0x2c, 0x11, 0, 0, 5, 0];
    out.extend_from_slice(&from.to_le_bytes());
    out.extend_from_slice(&to.to_le_bytes());
    out.extend_from_slice(&[1, 0, 2, 0]);
    out
}

fn stream(records: &[Vec<u8>]) -> (Vec<u8>, u32) {
    let mut out = vec![4, 0, 0, 0];
    out.extend(records.iter().flatten());
    let size = out.len() as u32;
    out.extend_from_slice(&[0; 4]);
    (out, size)
}

#[test]
fn each_jump_the_image_has_gets_one_record() {
    let other = vec![6, 0, 0xbc, 0x7a, 1, 2, 3, 4];
    let (old, size) = stream(std::slice::from_ref(&other));
    let new = |jumps: &[Jump]| jumps.iter().map(|&jump| (jump, 0x6000_0020)).collect();
    let first = Jumps { new: new(&[jump(0x10, 0x100), jump(0x20, 0x200)]), kept: None };
    let (first, size, gone) = trampolines(&old, size as usize, &first).unwrap().unwrap();
    assert_eq!((first.clone(), size), stream(&[other.clone(), record(0x10, 0x100), record(0x20, 0x200)]));
    assert!(gone.is_empty());
    // One is left alone, one now goes elsewhere, and one is new.
    let kept = |kept: &Jump| *kept == jump(0x10, 0x100);
    let second = Jumps { new: new(&[jump(0x20, 0x300), jump(0x30, 0x400)]), kept: Some(&kept) };
    let (second, size, gone) = trampolines(&first, size as usize, &second).unwrap().unwrap();
    let expected = [other, record(0x10, 0x100), record(0x20, 0x300), record(0x30, 0x400)];
    assert_eq!((second.clone(), size), stream(&expected));
    assert_eq!(gone, [jump(0x20, 0x200)]);
    // The same jumps again change nothing.
    let all = |_: &Jump| true;
    let again = Jumps { new: new(&[jump(0x20, 0x300)]), kept: Some(&all) };
    assert!(trampolines(&second, size as usize, &again).unwrap().is_none());
}
