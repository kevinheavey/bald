// Exercise both native entry points with identical, initialized bytes.
// The caller verifies each returned checksum against an independent CRC.
#[cfg(test)]
mod fold_boundaries {
    use super::Crc32Fold;

    #[test]
    fn valid_calls() {
        assert!(crate::cpu_features::is_enabled_pclmulqdq());
        let mut answers = Vec::new();
        let data: Vec<u8> = (0..4096).map(|i| (i * 97 + 117) as u8).collect();
        for start in 0..16 {
            for len in [0, 1, 15, 16, 17, 30, 31, 32, 33, 47, 48, 49, 62, 63, 64, 65, 95, 96, 127, 128, 1024] {
                let src = &data[start..start + len];
                let mut dst = vec![0xc7; len + 2];
                let mut copy = Crc32Fold::new();
                copy.fold_copy(&mut dst[1..=len], src);
                assert_eq!(dst[0], 0xc7);
                assert_eq!(dst[len + 1], 0xc7);
                assert_eq!(&dst[1..=len], src);
                answers.extend_from_slice(&copy.finish().to_le_bytes());
                for initial in [0, 1, 0xffff_ffff] {
                    if initial == 0 || len >= 64 {
                        let mut fold = Crc32Fold::new_with_initial(initial);
                        fold.fold(src, initial);
                        answers.extend_from_slice(&fold.finish().to_le_bytes());
                    }
                }
            }
        }
        std::fs::write("fold.bin", answers).unwrap();
    }

    #[test]
    #[should_panic]
    fn too_short() {
        Crc32Fold::new_with_initial(1).fold(&[1; 30], 1);
    }

    #[test]
    #[should_panic]
    fn unequal_lengths() {
        Crc32Fold::new().fold_copy(&mut [0; 16], &[1; 17]);
    }
}
