use super::SegmentStarts;
use bald_binary_read::endian::{ByteOrder, Le};

fn segment(bytes: usize) -> SegmentStarts {
    SegmentStarts {
        offset: 0,
        page_size: 0x4000,
        page_count: 2,
        starts: 0,
        arm64e: true,
        end: bytes,
        root: super::SegmentRoot(0),
        shift: 14,
    }
}
fn bytes(words: &[u16]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}
#[test]
fn single_empty_and_multiple_chain_starts() {
    let blob = bytes(&[0x8002, 0xffff, 4, 0x800c]);
    assert_eq!(segment(blob.len()).chains(&blob, 0).unwrap().collect::<Result<Vec<_>, _>>().unwrap(), vec![4, 12]);
    assert_eq!(segment(blob.len()).chains(&blob, 1).unwrap().count(), 0);
    let blob = bytes(&[8, 0xffff]);
    assert_eq!(segment(blob.len()).chains(&blob, 0).unwrap().collect::<Result<Vec<_>, _>>().unwrap(), vec![8]);
}
#[test]
fn malformed_overflow_lists_stop_at_the_segment_boundary() {
    let blob = bytes(&[0x8002, 0xffff, 4, 12]);
    assert!(segment(blob.len()).chains(&blob, 0).unwrap().collect::<Result<Vec<_>, _>>().is_err());
    let blob = bytes(&[0x8001, 0xffff, 0x8000]);
    assert!(segment(blob.len()).chains(&blob, 0).is_err());
    assert!(segment(blob.len()).chains(&blob, 2).is_err());
}

fn layout(records: &[Option<&[u16]>]) -> Vec<u8> {
    let mut blob = vec![0; (36 + records.len() * 4).next_multiple_of(8)];
    Le::put_at(&mut blob, 4, 32u32);
    Le::put_at(&mut blob, 32, records.len() as u32);
    for (index, words) in records.iter().enumerate() {
        let Some(words) = words else { continue };
        let at = blob.len();
        blob[36 + index * 4..40 + index * 4].copy_from_slice(&((at - 32) as u32).to_le_bytes());
        blob.extend_from_slice(&((22 + words.len() * 2) as u32).to_le_bytes());
        blob.extend_from_slice(&0x4000u16.to_le_bytes());
        blob.extend_from_slice(&12u16.to_le_bytes());
        blob.extend_from_slice(&0x8000u64.to_le_bytes());
        blob.extend_from_slice(&0u32.to_le_bytes());
        blob.extend_from_slice(&1u16.to_le_bytes());
        blob.extend_from_slice(&bytes(words));
        blob.resize(blob.len().next_multiple_of(8), 0);
    }
    let imports = blob.len() as u32;
    Le::put_at::<u32>(&mut blob, 8, imports);
    Le::put_at::<u32>(&mut blob, 12, imports + 4);
    blob.extend_from_slice(b"IMPORTS!symbols");
    blob
}
fn word(blob: &[u8], at: usize) -> u16 {
    Le::get_at::<u16>(blob, at)
}
fn field(blob: &[u8], at: usize) -> usize {
    Le::get_at::<u32>(blob, at) as usize
}
#[test]
fn grows_arrays_and_shifts_following_directories_and_payload() {
    let mut blob = layout(&[Some(&[8]), Some(&[16])]);
    let second = field(&blob, 40);
    let imports = field(&blob, 8);
    super::grow::grow(&mut blob, 0, 3, 0x8000, 0x4000, true).unwrap();
    let first = 32 + field(&blob, 36);
    assert_eq!(word(&blob, first + 20), 3);
    assert_eq!(&blob[first + 22..first + 28], bytes(&[8, 0xffff, 0xffff]));
    assert_eq!(field(&blob, 40), second + 8);
    assert_eq!(field(&blob, 8), imports + 8);
    assert_eq!(&blob[field(&blob, 8)..], b"IMPORTS!symbols");
    super::grow::grow(&mut blob, 1, 8, 0x8000, 0x4000, true).unwrap();
    assert_eq!(&blob[field(&blob, 8)..], b"IMPORTS!symbols");
    assert_eq!(field(&blob, 12), field(&blob, 8) + 4);
}
#[test]
fn first_directory_and_overflow_indexes_survive_growth() {
    let mut blob = layout(&[None, Some(&[0x8001, 0x8008])]);
    super::grow::grow(&mut blob, 1, 3, 0x8000, 0x4000, true).unwrap();
    let at = 32 + field(&blob, 40);
    assert_eq!(&blob[at + 22..at + 30], bytes(&[0x8003, 0xffff, 0xffff, 0x8008]));
    super::grow::grow(&mut blob, 0, 2, 0x4000, 0x4000, true).unwrap();
    let at = 32 + field(&blob, 36);
    // The new first record precedes the second segment's, which moved.
    assert!(at < 32 + field(&blob, 40));
    let second = 32 + field(&blob, 40);
    assert_eq!(&blob[second + 22..second + 30], bytes(&[0x8003, 0xffff, 0xffff, 0x8008]));
    assert_eq!(word(&blob, at + 6), 12);
    assert_eq!(word(&blob, at + 20), 2);
    assert_eq!(&blob[at + 22..at + 26], bytes(&[0xffff, 0xffff]));
    assert_eq!(&blob[field(&blob, 8)..], b"IMPORTS!symbols");
}
#[test]
fn invalid_padding_does_not_mutate_the_blob() {
    let mut blob = layout(&[Some(&[8, 0x8008])]);
    let imports = field(&blob, 8);
    blob[imports - 1] = 1;
    let before = blob.clone();
    assert!(super::grow::grow(&mut blob, 0, 3, 0x8000, 0x4000, true).is_err());
    assert_eq!(blob, before);
}

#[test]
fn growth_must_not_turn_an_overflow_start_into_an_empty_page() {
    let mut blob = layout(&[Some(&[0x8001, 0x8008])]);
    let before = blob.clone();
    // The overflow entry follows the page starts. At index 0x7fff
    // its tagged reference would be 0xffff, the empty page sentinel.
    assert!(super::grow::grow(&mut blob, 0, 0x7fff, 0x8000, 0x4000, true).is_err());
    assert_eq!(blob, before);
    super::grow::grow(&mut blob, 0, 0x7ffe, 0x8000, 0x4000, true).unwrap();
    let starts = 32 + field(&blob, 36) + 22;
    assert_eq!(word(&blob, starts), 0xfffe);
    assert_eq!(word(&blob, starts + 2 * 0x7ffe), 0x8008);
}

#[test]
fn prepared_pages_follow_the_directory_shift_after_growth() {
    use bald_macho_incr_image::image::{Dysymtab, Header, OutputImage, Segment, Symtab};
    let mut header = vec![0; 32];
    Le::put_at(&mut header, 0, 0xfeed_facfu32);
    Le::put_at(&mut header, 4, 0x0100_000cu32);
    let data = |vmaddr| Segment {
        name: "__DATA".into(),
        command: 0,
        vmaddr,
        vmsize: 0xc000,
        fileoff: vmaddr,
        filesize: 0xc000,
    };
    let image = OutputImage {
        head: Header::parse(header).unwrap(),
        uuid_field: 0,
        segments: vec![data(0x8000), data(0x14000)],
        sections: vec![],
        symtab: Symtab { command: 0, symoff: 0, nsyms: 0, stroff: 0, strsize: 0 },
        dysymtab: Dysymtab { command: 0, nlocal: 0, ndef: 0, nundef: 0, indirect_offset: 0, indirect_count: 0 },
        chained: Default::default(),
        dyld_info: None,
        exports: Default::default(),
        function_starts: Default::default(),
        data_in_code: Default::default(),
        signature: Default::default(),
        file_len: 0x20000,
        dylibs: vec![],
        static_image: false,
    };
    let mut blob = layout(&[Some(&[8]), Some(&[16])]);
    let second = 32 + field(&blob, 40);
    Le::put_at(&mut blob, second + 8, 0x14000u64);
    Le::put_at(&mut blob, 20, bald_macho_chain_encoding::DYLD_CHAINED_IMPORT);
    let mut directory = super::prepare(&mut blob, &image, std::iter::once(0x10000)).unwrap();
    let imports_at = field(directory.blob, 8);
    let prefix = directory.blob[28..imports_at].to_vec();
    let (index, num) = {
        let (segments, imports) = directory.parts();
        let mut page = super::lookup(segments, image.base());
        assert_eq!(page(0x10000).unwrap().1, 2);
        let request = bald_macho_incr_chain_imports::Request {
            name: b"new_import",
            ordinal: 1,
            weak: false,
            record_addend: i64::MAX,
        };
        assert_eq!(imports.extend(&[request]).unwrap(), [0]);
        assert_eq!(page(0x10008).unwrap().1, 2);
        let (index, num) = page(0x14000).unwrap();
        assert_eq!(index.index(), 1);
        (index, num)
    };
    assert_eq!(directory.blob[28..imports_at], prefix);
    assert_eq!(field(directory.blob, 12), imports_at + 16);
    assert!(directory.segment(index).starts > second + 22);
    assert_eq!(directory.chains(index, num).unwrap().next().unwrap().unwrap(), 16);
    directory.set_start(index, num, 24);
    assert_eq!(directory.chains(index, num).unwrap().next().unwrap().unwrap(), 24);
}
