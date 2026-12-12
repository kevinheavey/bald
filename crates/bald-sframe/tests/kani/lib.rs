use super::{Fde, HEADER, InputSectionId};
fn compare<const N: usize>() {
    let gap = usize::from(kani::any::<u8>());
    let starts = [28, 28 + N + gap, 28 + 2 * N + gap];
    let fdes = starts.map(|at| Fde {
        at,
        section: InputSectionId::from_usize_unchecked(0, 0),
        fres: 0,
        fre_len: 0,
        num_fres: 0,
        sym: 0,
        addend: 0,
    });
    let offsets: [u64; 3] = kani::any();
    let result = super::ordered_offsets::<N>(super::SectionOrder(&fdes), &offsets);
    let mut valid = true;
    for i in 0..3 {
        let mut found = false;
        for j in 0..3 {
            let at = starts[j] as u64;
            if offsets[i] >= at && offsets[i] < at + N as u64 {
                found = true;
                if let Some(mapped) = &result {
                    assert_eq!(mapped.len(), 3);
                    assert_eq!(mapped[i], (HEADER + j * N) as u64 + (offsets[i] - at));
                }
            }
        }
        valid &= found;
    }
    assert_eq!(result.is_some(), valid);
    kani::cover!(valid && offsets[0] == offsets[1] && offsets[1] > offsets[2], "repeat then reverse");
}
#[kani::proof]
#[kani::unwind(5)]
fn ordered_and_sparse_offsets() {
    if kani::any() { compare::<20>() } else { compare::<16>() }
}
