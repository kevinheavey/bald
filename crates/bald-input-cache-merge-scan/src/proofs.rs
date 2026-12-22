// The encoder compares each four-byte endpoint via memcmp.
#[kani::proof]
#[kani::unwind(5)]
fn two_section_layout() {
    let mut data = [0u8; 8];
    data[4..].copy_from_slice(&1u32.to_ne_bytes());
    let frags = [[[kani::any::<u8>(); 20]], [[kani::any::<u8>(); 20]]];
    let (long, order) = ([[kani::any::<u8>(); 8]], [[kani::any::<u8>(); 2]]);
    let width = 8;
    let section = |i: u32| super::MergeScanSec {
        shndx: bald_input_types::SectionId::from_u32(7 + i),
        offsets: &data,
        long: &long,
        order: &order,
        frags: &frags[i as usize],
        hashed2: kani::any(),
    };
    let mut secs = [section(0), section(1)];
    let plan = super::MergeScanEncodePlan::new(&secs).unwrap();
    // 8, then twice 12 + 8 + 8 + 2 + 20 padded to 52.
    let mut buf = [0xa5u8; 116];
    assert_eq!(plan.encoded_len(), 112);
    let len = 112;
    let probe: usize = kani::any();
    kani::assume(probe < 116);
    assert!(plan.encode_into(&mut buf[..len - 1]).is_none());
    assert!(buf[probe] == 0xa5);
    plan.encode_into(&mut buf[..len]).unwrap();
    let read = |i: usize| u32::from_le_bytes(buf[i..i + 4].try_into().unwrap());
    assert_eq!(read(0), 2);
    assert_eq!(read(4) & 0x7fffffff, width as u32);
    assert_eq!(read(4) >> 31, u32::from(secs[0].hashed2 && secs[1].hashed2));
    assert!(read(8) == 7 && read(12) == 1 && read(16) == 1);
    assert!(read(60) == 8 && read(64) == 1 && read(68) == 1);
    let i = usize::from(kani::any_where(|i: &u8| *i < 8));
    assert!(buf[20 + i] == data[i] && buf[72 + i] == data[i]);
    assert!(buf[28 + i] == long[0][i] && buf[80 + i] == long[0][i]);
    assert!(buf[36] == order[0][0] && buf[89] == order[0][1]);
    let j = usize::from(kani::any_where(|i: &u8| *i < 20));
    assert!(buf[38 + j] == frags[0][0][j] && buf[90 + j] == frags[1][0][j]);
    assert!(read(112) == 0xa5a5_a5a5);
    kani::cover!(read(4) >> 31 == 1, "padded dual hashes");
    kani::cover!(frags[0][0][j] != frags[1][0][j], "distinct payloads");

    // Keep invalid widths out of the successful encoder's slice arithmetic.
    secs[1].offsets = &data[..4];
    assert!(super::MergeScanEncodePlan::new(&secs).is_none());
    // Valid endpoints on both rows isolate the width check itself.
    let mut wider = [0u8; 12];
    wider[8..].copy_from_slice(&1u32.to_ne_bytes());
    secs[1].offsets = &wider;
    assert!(super::MergeScanEncodePlan::new(&secs).is_none());
}
