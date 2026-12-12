use bald_eh_frame_rewrite::cfi::locations;

#[test]
fn location_collection_rejects_every_cut_inside_a_mixed_operand() {
    let expr: &[u8] = &[0x10, 0x80, 3, 2, 1, 0];
    let leb: &[u8] = &[0x0e, 0x81, 2];
    for (first, second) in [(expr, leb), (leb, expr)] {
        for width in [4, 8] {
            let mut bytes = vec![0xff];
            bytes.extend_from_slice(first);
            bytes.extend_from_slice(second);
            bytes.push(1);
            bytes.resize(bytes.len() + width, 1);
            for n in 1..=bytes.len() {
                let got = locations(&bytes[..n], 1, width);
                if n == bytes.len() {
                    assert_eq!(got.unwrap(), [11]);
                } else if n == 1 || n == 1 + first.len() || n == 10 {
                    assert!(got.unwrap().is_empty());
                } else {
                    assert!(got.is_err(), "partial instruction at {n}");
                }
            }
        }
    }
}
