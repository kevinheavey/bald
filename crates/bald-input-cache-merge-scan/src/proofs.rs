#[kani::proof]
#[kani::unwind(3)]
fn two_section_layout() {
    let mut data = [0u8; 8];
    data[4..].copy_from_slice(&1u32.to_ne_bytes());
    let frags = [[0u8; 28]];
    let width = 8;
    let mismatch: bool = kani::any();
    let secs = [0, 1].map(|i| super::MergeScanSec {
        shndx: bald_input_types::SectionId::from_u32(7 + i),
        offsets: if i == 1 && mismatch { &data[..4] } else { &data },
        frags: &frags,
        hashed2: kani::any(),
    });
    let plan = super::MergeScanEncodePlan::new(&secs);
    assert_eq!(plan.is_none(), mismatch);
    let Some(plan) = plan else { return };
    let mut buf = [0u8; 104];
    assert_eq!(plan.encoded_len(), 100);
    let len = 100;
    let probe: usize = kani::any();
    kani::assume(probe < 104);
    assert!(plan.encode_into(&mut buf[..len - 1]).is_none());
    assert_eq!(buf[probe], 0);
    plan.encode_into(&mut buf[..len]).unwrap();
    let read = |i: usize| u32::from_le_bytes(buf[i..i + 4].try_into().unwrap());
    assert_eq!(read(0), 2);
    assert_eq!(read(4) & 0x7fffffff, width as u32);
    assert_eq!(read(4) >> 31, u32::from(secs[0].hashed2 && secs[1].hashed2));
    let mut pos = 8;
    for sec in secs {
        assert_eq!((read(pos), read(pos + 4)), (sec.shndx.get(), 1));
        pos += 8;
        let byte: usize = kani::any();
        kani::assume(byte < width);
        assert_eq!(buf[pos + byte], sec.offsets[byte]);
        pos = (pos + width + 7) & !7;
        assert_eq!(read(pos), 0);
        pos += 28;
    }
    assert_eq!(pos, len);
    kani::cover!(read(4) >> 31 == 1, "padded dual hashes");
}
