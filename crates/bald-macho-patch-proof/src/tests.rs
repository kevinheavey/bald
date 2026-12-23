use std::io::{Read, Seek as _, Write as _};

#[test]
fn only_an_adopted_body_returns_its_remaining_range() {
    use crate::{Patch, Plan, Prepared};
    let plan = |body: Option<u8>| Plan {
        patch: Patch {
            source: tempfile::tempfile().unwrap(),
            snapshot: Default::default(),
            writes: Vec::new(),
            uuid: [0; 16],
            code_limit: 16384,
            zeros: Vec::new(),
            renamed: Default::default(),
            literals: false,
        },
        prepared: body.map(|artifact| Prepared { artifact, remaining: (4096, 8192) }),
    };
    let (_, absent) = plan(None).adopt::<()>(|_| panic!("no body to adopt")).unwrap();
    assert!(absent.is_none());
    let refused = plan(Some(3)).adopt(Err);
    assert!(matches!(refused, Err(3)));
    let (_, adopted) = plan(Some(9))
        .adopt(|body| {
            let mut file = tempfile::tempfile()?;
            file.write_all(&[body])?;
            Ok::<_, std::io::Error>(file)
        })
        .unwrap();
    let mut adopted = adopted.unwrap();
    assert_eq!(adopted.remaining, (4096, 8192));
    adopted.file.rewind().unwrap();
    let mut byte = [0];
    adopted.file.read_exact(&mut byte).unwrap();
    assert_eq!(byte, [9]);
}

#[test]
fn near_windows_are_those_an_atom_can_overlap() {
    // Overlapping, nested, touching and repeated-start windows.
    let mut windows: Vec<(u64, u64)> =
        (0..200u64).map(|i| (i * 7 % 150, [4, 1, 8, 11, 2][i as usize % 5])).chain([(400, 4)]).collect();
    windows.sort_unstable();
    windows.dedup();
    let widest = windows.iter().map(|window| window.1).max().unwrap();
    let overlapping = |windows: &[(u64, u64)], (start, end): (u64, u64)| -> Vec<(u64, u64)> {
        windows.iter().copied().filter(|&(offset, width)| offset + width > start && offset < end).collect()
    };
    for start in 0..420 {
        for end in start..420 {
            let near = crate::near(&windows, widest, (start, end));
            assert_eq!(overlapping(near, (start, end)), overlapping(&windows, (start, end)));
            assert!(near.iter().all(|&(offset, _)| offset + widest > start && offset < end));
        }
    }
    assert!(crate::near(&[], 0, (0, 9)).is_empty());
}
