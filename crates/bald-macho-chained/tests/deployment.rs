use bald_binary_read::endian::{ByteOrder, Le};
use bald_macho_chain_encoding::{Auth, FileOffset, Fixup, FixupKind, RuntimeOffset, SegmentSpan};
use bald_macho_chained::build_for_target;

fn format(blob: &[u8]) -> u16 {
    let word = |at| Le::get_at::<u32>(blob, at) as usize;
    let starts = word(4);
    let segment = starts + word(starts + 4);
    Le::get_at::<u16>(blob, segment + 6)
}
fn slot(image: &[u8], at: usize) -> u64 {
    Le::get_at::<u64>(image, at)
}
#[test]
fn old_plain_format_encodes_a_virtual_address_instead_of_an_image_offset() {
    let segments = [SegmentSpan { offset: RuntimeOffset(0), size: 0x1000, file_offset: FileOffset(0) }];
    for (base, expected_format, expected_target) in [(Some(0x1_0000_0000), 2, 0x1_0000_1234), (None, 6, 0x1234)] {
        let mut image = vec![0; 0x1000];
        let mut fixups = [Fixup { offset: 0, kind: FixupKind::Rebase { target: 0x1234 }, auth: None }];
        let blob = build_for_target(&mut image, &segments, &mut fixups, &[], 0x1000, false, base).unwrap();
        assert_eq!(format(&blob), expected_format);
        assert_eq!(slot(&image, 0), expected_target);
    }
}
#[test]
fn old_arm64e_keeps_authenticated_offsets_but_unauthenticated_virtual_addresses() {
    let segments = [SegmentSpan { offset: RuntimeOffset(0), size: 0x1000, file_offset: FileOffset(0) }];
    let mut image = vec![0; 0x1000];
    let mut fixups = [
        Fixup { offset: 0, kind: FixupKind::Rebase { target: 0x1234 }, auth: None },
        Fixup { offset: 8, kind: FixupKind::Rebase { target: 0x5678 }, auth: Some(Auth::default()) },
    ];
    let blob = build_for_target(&mut image, &segments, &mut fixups, &[], 0x1000, true, Some(0x1_0000_0000)).unwrap();
    assert_eq!(format(&blob), 1);
    assert_eq!(slot(&image, 0) & 0x7ff_ffff_ffff, 0x1_0000_1234);
    assert_eq!(slot(&image, 8) & 0xffff_ffff, 0x5678);
    assert_ne!(slot(&image, 8) >> 63, 0);
}

/// A pointer to 16 bytes before the image, whose offset has wrapped around,
/// must not get a tag. The next one has a tag of its own.
#[test]
fn an_absolute_target_below_the_image_keeps_its_top_byte() {
    let segments = [SegmentSpan { offset: RuntimeOffset(0), size: 0x1000, file_offset: FileOffset(0) }];
    let base = 0x1_0000_0000u64;
    for (arm64e, shift) in [(false, 36), (true, 43)] {
        let mut image = vec![0; 0x1000];
        let targets = [base - 16, 0x80 << 56 | (base + 16)];
        let mut fixups = [0, 1].map(|i| Fixup {
            offset: i as u64 * 8,
            kind: FixupKind::Rebase { target: targets[i].wrapping_sub(base) },
            auth: None,
        });
        build_for_target(&mut image, &segments, &mut fixups, &[], 0x1000, arm64e, Some(base)).unwrap();
        let word = |at| slot(&image, at) & ((1 << 51) - 1);
        assert_eq!([word(0), word(8)], [base - 16, 0x80 << shift | (base + 16)]);
    }
}
