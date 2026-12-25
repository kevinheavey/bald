use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_pe_debug_relocations::{Context, relocate};
use bald_pe_names::names::NameMap;
use bald_pe_write_plan::{Def, NO_RVA, OutSec, Placement, RelocTarget};
use bald_pe_write_types::OutputSectionId;

fn word(bytes: &[u8], at: usize) -> u32 {
    Le::get_at::<u32>(bytes, at)
}

fn fixture(machine: u16, kinds: [u16; 3]) -> Vec<u8> {
    let mut bytes = vec![0; 122];
    Le::put_at::<u16>(&mut bytes, 0, machine);
    Le::put_at(&mut bytes, 2, 1u16);
    Le::put_at(&mut bytes, 8, 100u32);
    Le::put_at(&mut bytes, 12, 1u32);
    bytes[20..28].copy_from_slice(b".debug$S");
    Le::put_at(&mut bytes, 36, 10u32);
    Le::put_at(&mut bytes, 40, 60u32);
    Le::put_at(&mut bytes, 44, 70u32);
    Le::put_at(&mut bytes, 52, 3u16);
    Le::put_at::<u32>(&mut bytes, 56, 0x42000040u32);
    for (i, (offset, kind)) in [0u32, 4, 6].into_iter().zip(kinds).enumerate() {
        let at = 70 + i * 10;
        Le::put_at::<u32>(&mut bytes, at, offset);
        Le::put_at::<u16>(&mut bytes, at + 8, kind);
    }
    bytes[100..106].copy_from_slice(b"target");
    bytes[116] = 2;
    Le::put_at(&mut bytes, 118, 4u32);
    bytes
}

#[test]
fn section_secrel_and_image_relative_fields_share_effective_target_coordinates() {
    // Real COFF relocation numbers: SECREL, SECTION, image-relative address.
    for (machine, kinds) in [(0x8664, [0xb, 0xa, 3]), (0x14c, [0xb, 0xa, 7]), (0xaa64, [8, 0xd, 2])] {
        let bytes = fixture(machine, kinds);
        let object = CoffObject::parse("debug.obj", &bytes).unwrap();
        let definitions = bald_test_support_par::par(|par| NameMap::<Def>::from_groups(par, &[], |_, _| {}));
        let outputs = [OutSec {
            number: std::num::NonZeroU16::new(3),
            name: b".merged".to_vec(),
            chars: 0x40000040,
            align: 16,
            size: 256,
            rva: 0x3000,
            file_off: 512,
            has_raw: true,
            initialized_size: None,
        }];
        let placements = [vec![Placement::default()].into()];
        let local_rvas = bald_pe_local_rvas::LocalRvas::listed(vec![vec![NO_RVA]]);
        let image_base = 0x140000000;
        for target in [
            RelocTarget::image(0x3010, Some(OutputSectionId::from_u32(0))),
            RelocTarget::image(0x3020, None), // IAT
            RelocTarget::image(0x3030, None), // thunk
            RelocTarget::absolute_value(42),
            RelocTarget::image(0, None), // header
        ] {
            let fallback = |_, _| Some(target);
            let context = Context {
                placements: &placements,
                definitions: &definitions,
                local_rvas: &local_rvas,
                output_sections: &outputs,
                section_starts: &bald_pe_debug_relocations::section_starts(&outputs),
                image_base,
                fallback: &fallback,
            };
            let mut fields = [0u8; 10];
            Le::put_at(&mut fields, 0, 7u32);
            Le::put_at(&mut fields, 4, 2u16);
            fields[6..].copy_from_slice(&7u32.to_le_bytes());
            relocate(&object, 0, &mut fields, 0, &context, None).unwrap();
            let mapped = !target.absolute() && target.rva >= 0x3000;
            assert_eq!(word(&fields, 0), if mapped { (target.rva - 0x3000) as u32 + 7 } else { 7 });
            assert_eq!(Le::get_at::<u16>(&fields, 4), if mapped { 5 } else { 6 });
            assert_eq!(
                word(&fields, 6),
                if target.absolute() {
                    target.rva.wrapping_sub(image_base).wrapping_add(7) as u32
                } else {
                    (target.rva + 7) as u32
                }
            );
        }
    }
}

/// A target in a section merged into another (`/MERGE:.bss=.data`) has the
/// destination's number, so its SECREL counts from the destination too.
#[test]
fn merged_source_secrel_counts_from_its_destination() {
    let bytes = fixture(0x8664, [0xb, 0xa, 3]);
    let object = CoffObject::parse("debug.obj", &bytes).unwrap();
    let definitions = bald_test_support_par::par(|par| NameMap::<Def>::from_groups(par, &[], |_, _| {}));
    let section = |name: &[u8], rva, size| OutSec {
        number: std::num::NonZeroU16::new(3),
        name: name.to_vec(),
        chars: 0xc0000040,
        align: 16,
        size,
        rva,
        file_off: 512,
        has_raw: true,
        initialized_size: None,
    };
    let outputs = [section(b".data", 0x3000, 0x100), section(b".bss", 0x3080, 0x40)];
    let placements = [vec![Placement::default()].into()];
    let local_rvas = bald_pe_local_rvas::LocalRvas::listed(vec![vec![NO_RVA]]);
    let fallback = |_, _| Some(RelocTarget::image(0x3090, Some(OutputSectionId::from_u32(1))));
    let context = Context {
        placements: &placements,
        definitions: &definitions,
        local_rvas: &local_rvas,
        output_sections: &outputs,
        section_starts: &bald_pe_debug_relocations::section_starts(&outputs),
        image_base: 0x140000000,
        fallback: &fallback,
    };
    let mut fields = [0u8; 10];
    Le::put_at(&mut fields, 0, 7u32);
    relocate(&object, 0, &mut fields, 0, &context, None).unwrap();
    assert_eq!(word(&fields, 0), 0x90 + 7);
    assert_eq!(Le::get_at::<u16>(&fields, 4), 3);
}
