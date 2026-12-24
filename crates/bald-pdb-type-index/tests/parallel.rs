use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_type_stream::stream;
use bald_codeview_types::{FIRST, Records, u32_at};
use bald_pdb_type_index::records;
use rayon::ThreadPoolBuilder;

fn fixture(count: u32) -> (Vec<u8>, Vec<u8>) {
    let mut built = Records::default();
    for i in 0..count {
        let len = 12 + 4 * (i % 9) as usize;
        let mut record = vec![0; len];
        Le::put_at(&mut record, 0, (len - 2) as u16);
        Le::put_at::<u16>(&mut record, 2, 0x1002u16);
        Le::put_at::<u32>(&mut record, 4, 0x74 + i % 7);
        built.push(&record).unwrap();
    }
    bald_test_support_par::par(|par| stream(par, built, 9)).unwrap()
}

/// Block offsets only speed the walk up: the result is the serial walk's.
fn compare(par: &bald_par::Par, bytes: &[u8], hashes: &[u8]) {
    let expected = Records::from_stream(bytes.to_vec());
    let actual = records(par, bytes.to_vec(), hashes);
    match (expected, actual) {
        (Ok(expected), Ok(actual)) => {
            assert_eq!(actual.offsets, expected.offsets);
            assert_eq!(actual.bytes, expected.bytes);
        }
        (Err(expected), Err(actual)) => assert_eq!(actual.to_string(), expected.to_string()),
        _ => panic!("record indexing success/failure differs"),
    }
}

#[test]
fn parallel_table_matches_the_serial_record_walk() {
    for threads in [1, 4] {
        let pool = ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            for count in [0, 1, 2, 32, 1000, 20_000] {
                let (bytes, hashes) = fixture(count);
                compare(par, &bytes, &hashes);
                assert_eq!(records(par, bytes, &hashes).unwrap().offsets.len(), count as usize);
            }
        });
    }
}

#[test]
fn damaged_block_metadata_falls_back_to_the_serial_walk() {
    let pool = ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    bald_test_support_par::install(&pool, |par| {
        let (bytes, hashes) = fixture(2000);
        for (at, values) in [
            (4, vec![0, 55, 57]),
            (8, vec![FIRST - 1, FIRST + 1]),
            (12, vec![FIRST - 1, FIRST, FIRST + 1999, FIRST + 2001, FIRST + (bytes.len() / 4) as u32 + 1]),
            (16, vec![0, 1, bytes.len() as u32]),
            (40, vec![0, hashes.len() as u32, u32::MAX]),
            (44, vec![0, 1, 7, 8, u32_at(&bytes, 44).unwrap() - 1, u32_at(&bytes, 44).unwrap() + 1]),
        ] {
            for value in values {
                let mut damaged = bytes.clone();
                Le::put_at::<u32>(&mut damaged, at, value);
                compare(par, &damaged, &hashes);
            }
        }
        let start = u32_at(&bytes, 40).unwrap() as usize;
        for at in (start..hashes.len()).step_by(4) {
            for value in [0, 1, 7, u32::MAX] {
                let mut damaged = hashes.clone();
                Le::put_at::<u32>(&mut damaged, at, value);
                compare(par, &bytes, &damaged);
            }
        }
        for at in [56, 57, 68, 69] {
            for value in [0, 1, 255] {
                let mut damaged = bytes.clone();
                damaged[at] = value;
                compare(par, &damaged, &hashes);
            }
        }
        for len in [0, 4, 55, 56, 57, bytes.len() - 1] {
            compare(par, &bytes[..len], &hashes);
        }
        compare(par, &bytes, &[]);
    });
}
