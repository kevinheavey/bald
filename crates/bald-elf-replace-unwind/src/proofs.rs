use super::merge_table;

/// A caller replaces one of two functions. The new FDE can sort before,
/// between, or after the original rows, or describe the kept function's PC.
#[kani::proof]
#[kani::unwind(20)]
fn rewritten_unwind_table_matches_fresh_rows() {
    const BASE: u64 = 1 << 32;
    let relative: [(i32, i32); 3] = kani::any();
    kani::assume(relative[0] < relative[1]);
    let retire = usize::from(kani::any::<bool>());
    let put = kani::any::<bool>();
    let row = |(pc, frame): (i32, i32)| {
        let mut bytes = [0; 8];
        bytes[..4].copy_from_slice(&pc.to_le_bytes());
        bytes[4..].copy_from_slice(&frame.to_le_bytes());
        bytes
    };
    let absolute =
        |(pc, frame): (i32, i32)| (BASE.wrapping_add_signed(i64::from(pc)), BASE.wrapping_add_signed(i64::from(frame)));
    let old = [row(relative[0]), row(relative[1])];
    let added = [absolute(relative[2])];
    let prefix = [1, 0x1b, 3, 0x3b, 0xf0, 0xff, 0xff, 0xff];
    let mut output = [0; 28];
    let mut written = 0;
    merge_table(&prefix, &old, &[retire], &added[..usize::from(put)], BASE, |bytes| {
        output[written..written + bytes.len()].copy_from_slice(bytes);
        written += bytes.len();
    })
    .unwrap();
    assert!(output[..8] == prefix);
    assert!(output[8..12] == (1 + u32::from(put)).to_le_bytes());
    assert!(written == if put { 28 } else { 20 });
    let kept = relative[1 - retire];
    let first = if put { kept.min(relative[2]) } else { kept };
    assert!(output[12..20] == row(first));
    if put {
        assert!(output[20..28] == row(kept.max(relative[2])));
    }
    kani::cover!(
        put && relative[2].0 == relative[retire].0 && relative[2].1 != relative[retire].1,
        "same function PC now finds its new FDE"
    );
    kani::cover!(!put, "last reference removed and no new FDE");
}
