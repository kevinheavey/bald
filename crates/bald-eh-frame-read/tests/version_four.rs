use bald_eh_frame_read::augmentation::{AugmentationScan, CieErrorKind, fde_encoding, replacement_cie};

#[test]
fn version_four_sizes_precede_alignment_and_register_fields() {
    for word in [4, 8] {
        // The return register uses two bytes. R is after the entire ULEB128.
        let mut cie = [16, 0, 0, 0, 0, 0, 0, 0, 4, b'z', b'R', 0, word, 0, 1, 0x78, 0x80, 1, 1, 0x1b];
        let encoding = |bytes: &[u8]| fde_encoding(bytes, usize::from(word), AugmentationScan::All);
        assert_eq!(encoding(&cie).unwrap(), 0x1b);
        assert_eq!(replacement_cie(&cie).is_ok(), word == 8);
        let lld = fde_encoding(&cie, usize::from(word), AugmentationScan::UntilFirstR).unwrap_err();
        assert_eq!(lld.kind(), CieErrorKind::UnsupportedVersion(4));
        for end in 12..cie.len() {
            assert_eq!(encoding(&cie[..end]).unwrap_err().kind(), CieErrorKind::Truncated);
        }
        cie[13] = 1;
        assert!(encoding(&cie).unwrap_err().kind().is_unsupported());
        cie[13] = 0;
        cie[12] = 12 - word;
        assert!(encoding(&cie).unwrap_err().kind().is_unsupported());
    }
}
