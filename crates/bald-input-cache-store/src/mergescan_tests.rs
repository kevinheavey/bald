use super::*;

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
