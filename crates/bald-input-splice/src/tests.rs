use super::{MINIMUM, note_shared_mapping, splice};
use bald_input_storage::LinkStorage;
use std::io::Write;

fn mapped_file(bytes: &[u8]) -> memmap2::Mmap {
    let mut file = tempfile::tempfile().unwrap();
    file.write_all(bytes).unwrap();
    // SAFETY: the test owns the temporary file and never changes it.
    unsafe { memmap2::Mmap::map(&file) }.unwrap()
}

#[test]
fn image_is_the_prefix_then_the_input_pages() {
    let bytes: Vec<u8> = (0..3 * MINIMUM).map(|i| (i * 7 % 251) as u8).collect();
    let map = mapped_file(&bytes);
    note_shared_mapping(&map);
    let storage = LinkStorage::new();
    // An unaligned member, as inside an archive.
    let member = &map[12_346..12_346 + MINIMUM + 999];
    let mut image = splice(&storage, 100, member).expect("a recorded shared mapping splices");
    assert!(image.prefix().len() >= 100);
    assert!(image.prefix().iter().all(|&byte| byte == 0));
    image.prefix()[..5].copy_from_slice(b"ELF64");
    let content = image.content_offset();
    let image = image.finish();
    assert_eq!(&image[..5], b"ELF64");
    assert_eq!(&image[content..], member);
    drop(map);
    // The image keeps the pages after the original mapping goes.
    assert_eq!(image[content + 1], bytes[12_347]);
}

#[test]
fn unrecorded_or_small_inputs_are_copied() {
    let storage = LinkStorage::new();
    let heap = vec![1u8; 2 * MINIMUM];
    assert!(splice(&storage, 64, &heap).is_none());
    let map = mapped_file(&vec![2u8; 2 * MINIMUM]);
    note_shared_mapping(&map);
    assert!(splice(&storage, 64, &map[..MINIMUM - 1]).is_none());
}

#[test]
fn impossible_prefixes_fall_back_to_copying() {
    let map = mapped_file(&vec![1; MINIMUM]);
    note_shared_mapping(&map);
    let storage = LinkStorage::new();
    let page = bald_memory_advice::pages::page_size();
    assert!(page.is_power_of_two());
    // Overflow while rounding the prefix, adding the input, or forming a slice.
    for prefix in [usize::MAX, usize::MAX - (page - 1), isize::MAX as usize] {
        assert!(splice(&storage, prefix, &map).is_none());
    }
}
