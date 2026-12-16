use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_replace_elf::{SECTION_SIZE, Section};
use bald_elf_replace_image::{Image, notes};
use bald_elf_replace_notes::{merges_into, properties};
use bald_elf_types::{SHF_ALLOC, SHT_STRTAB};
use rustc_hash::FxHashMap;

#[test]
fn an_aarch64_object_keeps_the_images_features_only_with_the_same_ones() {
    const NONE: &[u8] = &[0, 0, 0, 0];
    const BTI: &[u8] = &[1, 0, 0, 0];
    const BTI_PAC: &[u8] = &[3, 0, 0, 0];
    let of = |data: &'static [u8]| -> FxHashMap<u32, &[u8]> { std::iter::once((0xc000_0000, data)).collect() };
    let nothing = FxHashMap::default();
    assert!(merges_into(&of(BTI), &of(BTI), true, false));
    // Without BTI the image loses it; with PAC besides, the image may gain it.
    assert!(!merges_into(&of(NONE), &of(BTI), true, false));
    assert!(!merges_into(&of(BTI_PAC), &of(BTI), true, false));
    assert!(!merges_into(&of(BTI), &nothing, true, false));
    assert!(merges_into(&nothing, &nothing, true, false));
    assert!(merges_into(&nothing, &of(NONE), true, false));
    // The same type is another property on x86, which must match as bytes.
    assert!(!merges_into(&nothing, &of(NONE), false, false));
}

fn property_image(kind: u32, bits: u32) -> Vec<u8> {
    use bald_elf_replace_elf::{SEGMENT_SIZE, Segment};
    use bald_elf_types::{PF_R, PF_W, PT_GNU_STACK, SHT_NOTE};
    let sections = 64 + SEGMENT_SIZE;
    let mut bytes = vec![0; sections + 4 * SECTION_SIZE];
    bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    Le::put_at(&mut bytes, 32, 64u64);
    Le::put_at(&mut bytes, 40, sections as u64);
    Le::put_at(&mut bytes, 56, 1u16);
    Le::put_at(&mut bytes, 60, 4u16);
    Le::put_at(&mut bytes, 62, 1u16);
    bytes[64..sections]
        .copy_from_slice(&Segment { kind: PT_GNU_STACK, flags: PF_R | PF_W, ..Segment::default() }.encode());
    let names = b"\0.shstrtab\0.note.gnu.property\0.note.GNU-stack\0";
    let mut note: Vec<u8> = [4u32, 16, 5].into_iter().flat_map(u32::to_le_bytes).collect();
    note.extend(b"GNU\0");
    note.extend([kind, 4, bits, 0].into_iter().flat_map(u32::to_le_bytes));
    for (i, name, kind, flags, payload) in [
        (1, b".shstrtab".as_slice(), SHT_STRTAB, 0, names.as_slice()),
        (2, b".note.gnu.property", SHT_NOTE, SHF_ALLOC, note.as_slice()),
        (3, b".note.GNU-stack", 1, 0, b"".as_slice()),
    ] {
        let name = names.windows(name.len()).position(|w| w == name).unwrap() as u32;
        let header = Section {
            name,
            kind,
            flags,
            offset: bytes.len() as u64,
            size: payload.len() as u64,
            align: 8,
            ..Section::default()
        };
        bytes[sections + i * SECTION_SIZE..sections + (i + 1) * SECTION_SIZE].copy_from_slice(&header.encode());
        bytes.extend(payload);
    }
    bytes
}

#[test]
fn replacing_the_only_restricting_and_or_contributing_or_input_remerges_properties() {
    for (kind, before, after) in [(0xc000_0002, 1, 3), (0xc000_8002, 7, 1)] {
        let old_bytes = property_image(kind, before);
        let new_bytes = property_image(kind, after);
        let old = Image::parse(&old_bytes, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        let new = Image::parse(&new_bytes, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        // Merging the new contribution into the OLD aggregate leaves it
        // unchanged, but cannot prove removing the old contribution safe.
        assert!(merges_into(&properties(&new.elf).unwrap(), &properties(&old.elf).unwrap(), false, true));
        assert!(old.check_metadata(&new.elf, Some(notes(&old.elf))).is_err());
        assert!(old.check_metadata(&old.elf, Some(notes(&old.elf))).is_ok());
        // A genuinely added input is safe if it leaves the aggregate alone.
        assert!(old.check_metadata(&new.elf, None).is_ok());
    }
}

#[test]
fn an_equal_full_population_proof_preserves_the_original_contribution_check() {
    for (kind, aggregate, changed) in [(0xc000_0002, 1u32, 3u32), (0xc000_8002, 7, 1)] {
        let bytes = property_image(kind, aggregate);
        let edited = property_image(kind, changed);
        let mut image = Image::parse(&bytes, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        let object = Image::parse(&edited, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        assert!(image.verify_properties(&[(kind, changed.to_le_bytes().to_vec())]).is_err());
        assert!(!image.properties_verified());
        image.verify_properties(&[(kind, aggregate.to_le_bytes().to_vec())]).unwrap();
        assert!(image.check_metadata(&object.elf, Some(notes(&image.elf))).is_ok());
        let restrictive = property_image(kind, if kind == 0xc000_0002 { 0 } else { 15 });
        let restrictive = Image::parse(&restrictive, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        assert!(image.check_metadata(&restrictive.elf, Some(notes(&image.elf))).is_err());
    }
}

#[test]
fn the_selected_static_proof_is_scoped_to_the_input_bytes_that_were_remerged() {
    let kind = 0xc000_0002;
    let bytes = property_image(kind, 1);
    let source = property_image(kind, 3);
    let independent = source.clone();
    let mut image = Image::parse(&bytes, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let object = Image::parse(&source, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let other = Image::parse(&independent, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let had = Some(notes(&image.elf));
    image
        .verify_selected_properties(
            &[(kind, 1u32.to_le_bytes().to_vec())],
            [(source.as_ptr() as usize, source.len())].into_iter().collect(),
        )
        .unwrap();
    assert!(image.check_metadata(&object.elf, had).is_ok());
    assert!(image.check_metadata(&other.elf, had).is_err());
}

#[test]
fn equal_note_positions_do_not_share_policy_or_verification() {
    let kind = 0xc000_0002;
    let clear = property_image(kind, 0);
    let enabled = property_image(kind, 1);
    assert_eq!(clear.len(), enabled.len());
    let mut first = Image::parse_with_rewrites(&clear, bald_elf_replace_elf::TlsCalls::Relax, |_| true).unwrap();
    let other = Image::parse(&enabled, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    assert!(first.pads.required());
    assert!(!Image::parse(&clear, bald_elf_replace_elf::TlsCalls::Relax).unwrap().pads.required());
    first.verify_properties(&[(kind, 0u32.to_le_bytes().to_vec())]).unwrap();
    assert!(first.properties_verified());
    assert!(!other.properties_verified());
}

#[test]
fn identical_et_dyn_headers_keep_the_link_policy_for_each_image() {
    use bald_elf_replace_elf::TlsCalls;
    let mut bytes = property_image(0xc000_0002, 0);
    Le::put_at(&mut bytes, 16, bald_elf_types::ET_DYN);
    Le::put_at(&mut bytes, 18, bald_elf_types::EM_X86_64);
    let pie = Image::parse(&bytes, TlsCalls::Relax).unwrap();
    let shared = Image::parse(&bytes, TlsCalls::Keep).unwrap();
    assert!(pie.pie && shared.pie);
    assert_eq!(pie.tls_calls, TlsCalls::Relax);
    assert_eq!(shared.tls_calls, TlsCalls::Keep);
}
