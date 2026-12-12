#[kani::proof]
#[kani::unwind(3)]
fn two_section_layout() {
    let data: [u8; 9] = kani::any();
    let frags: [u8; 4] = kani::any();
    let width = 9;
    let mismatch: bool = kani::any();
    let mut secs = [0, 1].map(|i| super::MergeScanSec {
        shndx: bald_input_types::SectionId::from_u32(7 + i),
        nfrags: kani::any(),
        offsets: &data[..width],
        frags: &frags,
        hashed2: kani::any(),
    });
    if mismatch {
        secs[1].offsets = &data[..4];
    }
    let plan = super::MergeScanEncodePlan::new(&secs);
    assert_eq!(plan.is_none(), mismatch);
    let Some(plan) = plan else { return };
    let mut buf = [0u8; 64];
    assert_eq!(plan.encoded_len(), 60);
    let len = 60;
    let probe: usize = kani::any();
    kani::assume(probe < 64);
    assert!(plan.encode_into(&mut buf[..len - 1]).is_none());
    assert_eq!(buf[probe], 0);
    plan.encode_into(&mut buf[..len]).unwrap();
    let read = |i: usize| u32::from_le_bytes(buf[i..i + 4].try_into().unwrap());
    assert_eq!(read(0), 2);
    assert_eq!(read(4) & 0x7fffffff, width as u32);
    assert_eq!(read(4) >> 31, u32::from(secs[0].hashed2 && secs[1].hashed2));
    let mut pos = 8;
    for sec in secs {
        assert_eq!((read(pos), read(pos + 4)), (sec.shndx.get(), sec.nfrags));
        pos += 8;
        let byte: usize = kani::any();
        kani::assume(byte < width);
        assert_eq!(buf[pos + byte], sec.offsets[byte]);
        pos = (pos + width + 7) & !7;
        assert_eq!(read(pos), u32::from_le_bytes(frags));
        pos += 4;
    }
    assert_eq!(pos, len);
    kani::cover!(width == 9 && read(4) >> 31 == 1, "padded dual hashes");
}
