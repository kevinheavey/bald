use bald_c2_driver::profile::{contribution, merge};
use bald_pdb_msf::msf::Reader;
use bald_pdb_msf_file::write::build_msf_with_block_size;
use std::fs;

const X64: u16 = 0x8664;

fn database(counts: usize) -> Vec<u8> {
    let mut streams = vec![Vec::new(); 10];
    let mut info = vec![0; 288];
    info[..8].copy_from_slice(b"POGO,\0\0\0");
    info[12..14].copy_from_slice(&X64.to_le_bytes());
    info[20] = 66;
    streams[6] = info;
    streams[9] = vec![7; counts];
    bald_test_support_par::par(|par| build_msf_with_block_size(par, &streams, 512).unwrap())
}

#[test]
fn training_patches_only_requested_fields_and_keeps_the_utf8_stem() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("café 東京🍋.pgd");
    let mut expected = database(640);
    fs::write(&path, &expected).unwrap();
    let start = Reader::new(&expected).unwrap().stream_runs(6).unwrap()[0].0;
    let object = contribution(&path, X64, [None, Some(987654)]).unwrap();
    expected[start + 284..start + 288].copy_from_slice(&987654u32.to_le_bytes());
    assert_eq!(fs::read(path).unwrap(), expected);
    assert_eq!(&object[60 + 284..60 + 288], &987654u32.to_le_bytes());
    assert_eq!(&object[60 + 296..60 + 936], &[7; 640]);
    assert!(object[60 + 936..].starts_with("café 東京🍋\0".as_bytes()));
}

#[test]
fn no_counts_skips_the_external_tool_but_still_validates_the_database() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("app.pgd");
    let mut data = database(640);
    fs::write(&path, &data).unwrap();
    merge(&path, X64).unwrap();
    assert!(merge(&path, 0xaa64).is_err());
    let start = Reader::new(&data).unwrap().stream_runs(6).unwrap()[0].0;
    data[start + 19] = 0x10;
    fs::write(&path, data).unwrap();
    assert!(merge(&path, X64).unwrap_err().to_string().contains("no execution counts merged"));
}

#[test]
fn invalid_or_aliased_tables_do_not_modify_the_database() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("app.pgd");
    for counts in [512, 640] {
        let mut data = database(counts);
        if counts == 640 {
            // Two nonempty streams. Alias the first counter page to the info page.
            let word = |i| u32::from_le_bytes(data[i..i + 4].try_into().unwrap()) as usize;
            let directory = word(word(52) * 512) * 512;
            let first = directory + 4 + 10 * 4;
            data.copy_within(first..first + 4, first + 4);
        }
        fs::write(&path, &data).unwrap();
        let error = contribution(&path, X64, [Some(1234), None]).unwrap_err().to_string();
        assert!(error.contains(if counts == 640 { "aliased" } else { "counter table" }), "{error}");
        assert_eq!(fs::read(&path).unwrap(), data);
    }
}
