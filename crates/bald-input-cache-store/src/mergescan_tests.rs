use super::*;
use bald_binary_read::endian::{ByteOrder, Le};

#[test]
fn failed_cache_replacement_removes_its_temporary() {
    let directory = std::env::temp_dir().join(format!(
        "bald-cache-replace-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let path = directory.join("cache");
    std::fs::create_dir(&directory).unwrap();
    // Renaming a file over a directory fails on every supported platform.
    std::fs::create_dir(&path).unwrap();
    let temporary = path.with_extension(format!("bald-cache.tmp.{}", std::process::id()));
    std::fs::write(&temporary, b"unrelated input").unwrap();

    let image = |buf: &mut [u8]| -> std::io::Result<()> {
        buf.copy_from_slice(b"cache");
        Ok(())
    };
    assert!(write_cache_image(&path, 5, image).is_err());
    assert_eq!(std::fs::read(&temporary).unwrap(), b"unrelated input");
    assert_eq!(std::fs::read_dir(&directory).unwrap().count(), 2);
    std::fs::remove_file(&temporary).unwrap();

    std::fs::remove_dir(&path).unwrap();
    // Built in the new file, the image is the file once published.
    write_cache_image(&path, 5, image).unwrap();
    assert_eq!(std::fs::read(&path).unwrap(), b"cache");
    write_cache_image(&path, 0, |buf| {
        assert!(buf.is_empty());
        Ok(())
    })
    .unwrap();
    assert!(std::fs::read(&path).unwrap().is_empty());
    std::fs::remove_file(&path).unwrap();
    std::fs::remove_dir(directory).unwrap();
}

#[test]
fn encoded_blob_records_the_offset_table_width() {
    static OFFSETS: [u8; 36] = [0; 36];
    static FRAGS: [u8; 28] = [0; 28];
    for hashed2 in [false, true] {
        let secs = [MergeScanSec {
            shndx: bald_input_types::SectionId::from_u32(7),
            nfrags: 1,
            offsets: &OFFSETS,
            frags: &FRAGS,
            hashed2,
        }];
        let plan = MergeScanEncodePlan::new(&secs).unwrap();
        let mut short = vec![0; plan.encoded_len() - 1];
        assert!(plan.encode_into(&mut short).is_none());
        let mut blob = vec![0; plan.encoded_len()];
        plan.encode_into(&mut blob).unwrap();
        assert_eq!(Le::get_at::<u32>(&blob, 0), 1);
        let flag = if hashed2 { MERGE_SCAN_HASHED2 } else { 0 };
        assert_eq!(Le::get_at::<u32>(&blob, 4), OFFSETS.len() as u32 | flag);
    }
}
