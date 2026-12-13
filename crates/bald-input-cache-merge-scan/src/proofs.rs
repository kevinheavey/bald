// The encoder compares each four-byte endpoint via memcmp.
#[kani::proof]
#[kani::unwind(5)]
fn two_section_layout() {
    let mut data = [0u8; 8];
    data[4..].copy_from_slice(&1u32.to_ne_bytes());
    let frags = [[[kani::any::<u8>(); 28]], [[kani::any::<u8>(); 28]]];
    let width = 8;
    let section = |i: u32| super::MergeScanSec {
        shndx: bald_input_types::SectionId::from_u32(7 + i),
        offsets: &data,
        frags: &frags[i as usize],
        hashed2: kani::any(),
    };
    let mut secs = [section(0), section(1)];
    let plan = super::MergeScanEncodePlan::new(&secs).unwrap();
    let mut buf = [0xa5u8; 104];
    assert_eq!(plan.encoded_len(), 100);
    let len = 100;
    let probe: usize = kani::any();
    kani::assume(probe < 104);
    assert!(plan.encode_into(&mut buf[..len - 1]).is_none());
    assert!(buf[probe] == 0xa5);
    plan.encode_into(&mut buf[..len]).unwrap();
    let read = |i: usize| u32::from_le_bytes(buf[i..i + 4].try_into().unwrap());
    assert_eq!(read(0), 2);
    assert_eq!(read(4) & 0x7fffffff, width as u32);
    assert_eq!(read(4) >> 31, u32::from(secs[0].hashed2 && secs[1].hashed2));
    assert!(read(8) == 7 && read(12) == 1);
    assert!(read(52) == 8 && read(56) == 1);
    let i = usize::from(kani::any_where(|i: &u8| *i < 8));
    assert!(buf[16 + i] == data[i] && buf[60 + i] == data[i]);
    let j = usize::from(kani::any_where(|i: &u8| *i < 28));
    assert!(buf[24 + j] == frags[0][0][j] && buf[72 + j] == frags[1][0][j]);
    assert!(read(68) == 0xa5a5_a5a5 && read(100) == 0xa5a5_a5a5);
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
