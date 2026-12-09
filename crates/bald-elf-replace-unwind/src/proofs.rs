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

/// A search row identifies an FDE by its address. Retiring a code range
/// must empty exactly those records and leave the other function findable.
#[kani::proof]
#[kani::unwind(12)]
fn indexed_fde_retirement_matches_filtering_the_live_functions() {
    use super::retired_rows;
    use bald_elf_replace_eh::{empty, fde_at, initial_location, range_of};
    const FRAME: u64 = 0x400000;
    const HEADER: u64 = 0x402000;
    let (a, b, start, size): (u16, u16, u64, u64) = kani::any();
    let pcs = [FRAME + u64::from(a.min(b)), FRAME + u64::from(a.max(b))];
    let spans: [u32; 2] = kani::any();
    let mut records = [0u8; 60];
    records[..20].copy_from_slice(&[16, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'R', 0, 1, 0x78, 16, 1, 0x1b, 0, 0, 0]);
    let mut entries = [[0u8; 8]; 2];
    for i in 0..2 {
        let at = 20 + 20 * i;
        records[at] = 16;
        records[at + 4] = (at + 4) as u8;
        let pc_delta = (pcs[i] as i64 - (FRAME as i64 + at as i64 + 8)) as i32;
        records[at + 8..at + 12].copy_from_slice(&pc_delta.to_le_bytes());
        records[at + 12..at + 16].copy_from_slice(&spans[i].to_le_bytes());
        entries[i][..4].copy_from_slice(&((pcs[i] as i64 - HEADER as i64) as i32).to_le_bytes());
        entries[i][4..].copy_from_slice(&((FRAME as i64 + at as i64 - HEADER as i64) as i32).to_le_bytes());
    }
    let before = records;
    let mut removed = [usize::MAX; 2];
    let mut count = 0;
    for (i, address) in retired_rows(&entries, HEADER, start, size) {
        let at = usize::try_from(address - FRAME).unwrap();
        // update reads every FDE in the original image and stages separate
        // writes. Specialize the two legal offsets after checking the row.
        assert_eq!(at, 20 + 20 * i);
        let fde = match at {
            20 => fde_at(&before, 20),
            40 => fde_at(&before, 40),
            _ => unreachable!(),
        }
        .unwrap();
        assert!(initial_location(&before, &fde, FRAME) == Some(pcs[i]));
        assert_eq!(range_of(&before, &fde).unwrap() != 0, spans[i] != 0);
        empty(&mut records, &fde).unwrap();
        removed[count] = i;
        count += 1;
    }
    let mut header = [0u8; 28];
    let mut used = 0;
    merge_table(&[1, 0x1b, 3, 0x3b, 0, 0, 0, 0], &entries, &removed[..count], &[], HEADER, |chunk| {
        header[used..used + chunk.len()].copy_from_slice(chunk);
        used += chunk.len();
    })
    .unwrap();
    let mut live = 0;
    // Compare the entire records, retaining the original CIE and CFI bytes.
    let byte: usize = kani::any();
    kani::assume(byte < records.len());
    let mut expected_byte = before[byte];
    for i in 0..2 {
        let at = 20 + 20 * i;
        let retired = pcs[i] >= start && u128::from(pcs[i]) < u128::from(start) + u128::from(size);
        if retired && (at + 12..at + 16).contains(&byte) {
            expected_byte = 0;
        }
        if !retired {
            assert_eq!(header[12 + live * 8..20 + live * 8], entries[i]);
            live += 1;
        }
    }
    assert_eq!(records[byte], expected_byte);
    assert_eq!(header[8..12], (live as u32).to_le_bytes());
    assert_eq!(used, 12 + 8 * live);
    kani::cover!(live == 0 && pcs[0] == pcs[1] && spans[1] > 0, "both FDEs for a common PC retire");
    kani::cover!(live == 1 && start == pcs[1] && spans[0] > 0, "the second FDE retires at the lower endpoint");
}
