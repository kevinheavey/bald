use bald_output_digest::DIGEST_CHUNK;
use bald_output_patch::{build_id_bytes, build_id_replacing};

#[test]
fn pending_tables_replace_stale_bytes_across_chunk_boundaries() {
    bald_test_support_par::par(|par| {
        let chunk = DIGEST_CHUNK;
        let original: Vec<u8> = (0..3 * chunk + 123).map(|i| (i % 251) as u8).collect();
        let mut stale = original.clone();
        let tables =
            [0..13, chunk - 7..2 * chunk + 8, 2 * chunk + 8..2 * chunk + 23, 3 * chunk..original.len()].map(|range| {
                stale[range.clone()].fill(0xa5);
                (range.start, &original[range])
            });
        for len in [8, 16, 20] {
            let actual = build_id_replacing(par, &stale, len, &tables).unwrap();
            assert_eq!(actual, build_id_bytes(par, &original, len));
        }
        assert!(build_id_replacing(par, &stale, 32, &tables).is_err());
        assert_eq!(build_id_replacing(par, &original, 32, &[]).unwrap(), build_id_bytes(par, &original, 32));
    });
}

#[test]
fn pending_tables_must_be_disjoint_in_bounds_and_in_order() {
    bald_test_support_par::par(|par| {
        let data = [1; 16];
        let table = &[2; 4][..];
        for (first, second) in [(0, 3), (0, 13), (8, 2), (0, usize::MAX)] {
            assert!(build_id_replacing(par, &data, 20, &[(first, table), (second, table)]).is_err());
        }
    });
}

#[test]
fn sha256_hashes_small_images_whole_and_large_ones_by_chunk() {
    bald_test_support_par::par(|par| {
        let data: Vec<u8> = (0..2 * DIGEST_CHUNK + 5).map(|i| (i % 253) as u8).collect();
        for len in [0, 1, DIGEST_CHUNK] {
            assert_eq!(build_id_bytes(par, &data[..len], 32), bald_sha256::sha256(&data[..len]));
        }
        for len in [DIGEST_CHUNK + 1, 2 * DIGEST_CHUNK, data.len()] {
            let mut root = Vec::new();
            for chunk in data[..len].chunks(DIGEST_CHUNK) {
                root.extend(bald_sha256::sha256(chunk));
            }
            root.extend((len as u64).to_le_bytes());
            assert_eq!(build_id_bytes(par, &data[..len], 32), bald_sha256::sha256(&root));
        }
    });
}
