#[cfg(unix)]
#[test]
fn read_ahead_preserves_the_file_position_and_contents() {
    use std::io::{Seek, Write};
    let mut file = tempfile::tempfile().unwrap();
    file.write_all(b"image").unwrap();
    file.seek(std::io::SeekFrom::Start(1)).unwrap();
    bald_macho_incr_image::image::read_ahead(&file, &[(u64::MAX, 1), (2, u64::MAX), (1, 0), (0, 3)]);
    assert_eq!(file.stream_position().unwrap(), 1);
    file.rewind().unwrap();
    assert_eq!(std::io::read_to_string(file).unwrap(), "image");
}
