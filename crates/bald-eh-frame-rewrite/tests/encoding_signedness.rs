use bald_eh_frame_rewrite::{AddressWidth, cie, fde};

#[test]
fn rewritten_cie_and_fde_preserve_explicit_numeric_formats() {
    for address in [AddressWidth::Bits32, AddressWidth::Bits64] {
        let word = address as usize;
        for big in [false, true] {
            for (input, expected, width, signed) in [
                (0, if word == 8 { 0x1c } else { 0x1b }, word, true),
                (2, 0x12, 2, false),
                (3, 0x13, 4, false),
                (4, 0x14, 8, false),
                (8, 0x18, word, true),
                (10, 0x1a, 2, true),
                (11, 0x1b, 4, true),
                (12, 0x1c, 8, true),
            ] {
                let mut body = vec![0; 4];
                body.extend_from_slice(&[1, b'z', b'R', 0, 1, 0x78, 16, 1, input]);
                while !(body.len() + 4).is_multiple_of(4) {
                    body.push(0);
                }
                let size = body.len() as u32;
                let mut record = if big { size.to_be_bytes() } else { size.to_le_bytes() }.to_vec();
                record.extend(body);
                let plan = cie(&record, address, big).unwrap().unwrap();
                assert_eq!(plan.encoding, expected);
                assert_eq!(plan.record.signed, signed);
                assert_eq!(plan.width, width);
                let bytes = vec![0; 9 + 2 * width];
                let rewritten = fde(&bytes, &plan, big).unwrap();
                assert_eq!(rewritten.signed, signed);
                assert_eq!(rewritten.width, width);
            }
        }
    }
}

#[test]
fn version_four_inserts_zr_after_the_return_register() {
    for (address, encoding) in [(AddressWidth::Bits32, 0x1b), (AddressWidth::Bits64, 0x1c)] {
        let word = address as u8;
        let mut original = [14, 0, 0, 0, 0, 0, 0, 0, 4, 0, word, 0, 1, 0x78, 16, 0x0c, 7, 8];
        let parse = |bytes: &[u8]| cie(bytes, address, false);
        let plan = parse(&original).unwrap().unwrap();
        assert_eq!(&plan.record.bytes[8..12], b"\x04zR\0");
        assert_eq!(&plan.record.bytes[12..19], &[word, 0, 1, 0x78, 16, 1, encoding]);
        assert_eq!(&plan.record.bytes[plan.record.offset(15)..22], &[0x0c, 7, 8]);
        assert!(parse(&plan.record.bytes).unwrap().is_none());
        assert!(parse(&original[..11]).is_err());
        original[11] = 1;
        assert!(parse(&original).unwrap().is_none());
        original[11] = 0;
        original[10] = 12 - word;
        assert!(parse(&original).unwrap().is_none());
    }
}

#[test]
fn data_alignment_accepts_signed_padding_and_rejects_overflow() {
    for width in 1..=10 {
        let mut raw = vec![24, 0, 0, 0, 0, 0, 0, 0, 4, b'z', b'R', 0, 8, 0, 1];
        // A data alignment factor of -8 with optional sign extension.
        raw.push(if width == 1 { 0x78 } else { 0xf8 });
        if width > 1 {
            raw.extend(std::iter::repeat_n(0xff, width - 2));
            raw.push(0x7f);
        }
        raw.extend_from_slice(&[16, 1, 0]);
        raw.resize(28, 0);
        let plan = cie(&raw, AddressWidth::Bits64, false).unwrap().unwrap();
        raw[17 + width] = 0x1c;
        assert_eq!(plan.record.bytes, raw);
        if width == 10 {
            assert!(cie(&raw[..24], AddressWidth::Bits64, false).is_err());
            for last in 0..=255 {
                raw[24] = last;
                assert_eq!(cie(&raw, AddressWidth::Bits64, false).is_ok(), matches!(last, 0 | 0x7f));
            }
        }
    }
}
