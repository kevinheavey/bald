#![cfg(target_os = "linux")]

/// Another file's mapping does not count, nor does the check's own.
#[test]
fn only_a_live_mapping_of_the_same_file_counts() {
    let [file, other] = [(); 2].map(|()| tempfile::NamedTempFile::with_suffix(" a name").unwrap());
    assert!(!bald_output_lease::mapped_here(file.as_file()));
    for file in [&file, &other] {
        std::fs::write(file, [1; 10_000]).unwrap();
    }
    let map = |file: &tempfile::NamedTempFile| memmap2::MmapOptions::new().map_raw_read_only(file.as_file()).unwrap();
    let _other = map(&other);
    assert!(!bald_output_lease::mapped_here(file.as_file()));
    let mapped = map(&file);
    let second = std::fs::File::open(file.path()).unwrap();
    assert!(bald_output_lease::mapped_here(&second));
    drop(mapped);
    assert!(!bald_output_lease::mapped_here(&second));
}
