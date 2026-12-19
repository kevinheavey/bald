use super::{ImageLayout, append_base_relocations, number_sections};
use bald_pe_image_buf::ImageBuf;
use bald_pe_write_plan::OutSec;
use bald_pe_write_prepare::MergedSection;
use bald_pe_write_types::OutputSectionId;

#[test]
fn relocation_storage_preserves_hidden_and_merged_numbers() {
    bald_test_support_par::par(|par| {
        let target = OutputSectionId::from_u32(1);
        let sites = [(0x1000, 10)];
        let bytes = bald_pe_write_reloc::build_reloc(par, &sites).unwrap();
        for reserved in [false, true] {
            let mut p = bald_test_support_pe_prepared::empty_prepared();
            p.file_align = 512;
            p.sect_align = 4096;
            p.outsecs = [b".hidden".as_slice(), b".data", b".merged"]
                .map(|name| OutSec::unplaced(name, 0, 4, 512, true))
                .into();
            p.outsecs[1].rva = 0x1000;
            p.order = vec![target];
            p.merged = vec![None, None, Some(MergedSection { target, offset: 0 })];
            p.script_reloc = reserved.then_some((target, 16, bytes.len() as u64));
            let layout = ImageLayout {
                headers_size: 0,
                explicit_reloc: None,
                reloc_alignment: 4,
                next_rva: 0x2000,
                next_file_offset: 512,
                image_end: 0x2000,
            };
            let mut file = ImageBuf::heap(vec![0; 512]);
            number_sections(&mut p).unwrap();
            let placed = append_base_relocations(par, &mut file, &mut p, &layout, &sites).unwrap();
            let numbers: Vec<_> = p.outsecs.iter().map(OutSec::number).collect();
            let at = if reserved {
                assert_eq!(numbers, [0, 1, 1]);
                assert_eq!(placed.directory[0], 0x1010);
                16
            } else {
                assert_eq!(numbers, [0, 1, 1, 2]);
                assert_eq!(placed.directory[0], 0x2000);
                512
            };
            assert_eq!(file[at..at + bytes.len()], bytes);
        }
    });
}

/// GNU `--section-start=.reloc=` below another section: the headers stay
/// in address order, numbered as they stand.
#[test]
fn explicit_relocation_section_keeps_headers_in_address_order() {
    bald_test_support_par::par(|par| {
        let sites = [(0x1000, 10)];
        let mut p = bald_test_support_pe_prepared::empty_prepared();
        p.file_align = 512;
        p.sect_align = 4096;
        p.outsecs = [b".text".as_slice(), b".data"].map(|name| OutSec::unplaced(name, 0, 4, 512, true)).into();
        p.outsecs[0].rva = 0x1000;
        p.outsecs[1].rva = 0x3000;
        p.order = vec![OutputSectionId::from_u32(0), OutputSectionId::from_u32(1)];
        p.merged = vec![None, None];
        let layout = ImageLayout {
            headers_size: 0,
            explicit_reloc: Some(0x2000),
            reloc_alignment: 4,
            next_rva: 0x4000,
            next_file_offset: 1536,
            image_end: 0x4000,
        };
        let mut file = ImageBuf::heap(vec![0; 1536]);
        number_sections(&mut p).unwrap();
        let placed = append_base_relocations(par, &mut file, &mut p, &layout, &sites).unwrap();
        assert_eq!(placed.directory[0], 0x2000);
        let names: Vec<_> = p.order.iter().map(|id| p.outsecs[id.index()].name.as_slice()).collect();
        assert_eq!(names, [b".text".as_slice(), b".reloc", b".data"]);
        let numbers: Vec<_> = p.outsecs.iter().map(OutSec::number).collect();
        assert_eq!(numbers, [1, 3, 2]);
    });
}
