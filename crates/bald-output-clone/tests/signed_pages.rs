use bald_output_clone::write_signed_pages;
use std::io::{Read as _, Seek as _, Write as _};

#[test]
fn a_partial_body_page_cannot_overwrite_retained_signature_slots() {
    let mut source = tempfile::tempfile().unwrap();
    let original = [0x33; 4096];
    source.write_all(&original).unwrap();
    let mut signature = original[127..].to_vec();
    signature[..64].fill(0x44);
    signature[128..160].fill(0x55);
    let page = [0x77; 4096];
    for fresh in [false, true] {
        let mut file = tempfile::tempfile().unwrap();
        if !fresh || !cfg!(target_os = "macos") {
            file.write_all(&original).unwrap();
        }
        let dirty = write_signed_pages(
            &file,
            &source,
            [(0, &page[..]), (4096, &page[..])].into_iter(),
            127,
            (&signature, &[0..64, 128..160]),
            fresh,
            &[],
        )
        .unwrap();
        assert_eq!(dirty, [0..127, 127..191, 255..287]);
        let mut bytes = Vec::new();
        file.rewind().unwrap();
        file.read_to_end(&mut bytes).unwrap();
        assert_eq!(&bytes[..127], &page[..127]);
        assert_eq!(&bytes[127..], &signature);
    }
}

#[test]
fn a_bad_signature_range_fails_before_writing_the_body() {
    let source = tempfile::tempfile().unwrap();
    let file = tempfile::tempfile().unwrap();
    let body = std::iter::once((0, &b"body"[..]));
    let runs = [0..1, 2..5];
    assert!(write_signed_pages(&file, &source, body, 4, (b"tail", &runs), false, &[]).is_err());
    assert_eq!(file.metadata().unwrap().len(), 0);
}
