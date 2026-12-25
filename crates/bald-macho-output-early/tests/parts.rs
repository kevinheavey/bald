#![cfg(target_os = "linux")]
use bald_macho_output_early::{EarlyOutput, ImageBytes, Part};

#[test]
fn a_large_file_is_built_in_place() {
    let output = tempfile::NamedTempFile::new().unwrap();
    let early = EarlyOutput::new(output.as_file());
    early.expect(100);
    early.expect(20 << 20);
    let mut image = early.image(17 << 20);
    if !image.in_file() {
        // No room, or no CPU for a helper.
        return;
    }
    assert!(image.iter().all(|&byte| byte == 0));
    image[..5].fill(1);
    image[(17 << 20) - 1] = 2;
    let Part::Mapped(mut tail) = early.part(17 << 20..(17 << 20) + 9) else { panic!("the file is mapped") };
    tail.fill(3);
    early.seal((17 << 20) + 11, std::slice::from_ref(&(1 << 20..2 << 20))).unwrap();
    drop((tail, image, early));
    let written = std::fs::read(output.path()).unwrap();
    assert_eq!(written[..6], [1, 1, 1, 1, 1, 0]);
    assert_eq!(written[(17 << 20) - 2..], [0, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0]);
}

#[test]
fn a_small_image_is_on_the_heap() {
    let output = tempfile::NamedTempFile::new().unwrap();
    let early = EarlyOutput::new(output.as_file());
    early.expect(1 << 20);
    assert!(matches!(early.image(9), ImageBytes::Heap(bytes) if bytes == [0; 9]));
    // Too late: what follows is written, too.
    early.expect(1 << 30);
    assert!(matches!(early.part(9..10), Part::File(_)));
    early.seal(10, &[]).unwrap();
    assert_eq!(output.as_file().metadata().unwrap().len(), 0);
}
