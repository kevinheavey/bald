use bald_binary_read::endian::{ByteOrder, Le};
use bald_pe_write_headers::{HeaderInputs, header_options, pe_offset_for, write_headers};
use bald_pe_write_plan::OutSec;
use bald_pe_write_types::OutputSectionId;

fn section(name: &[u8], chars: u32, rva: u64, size: u64, file_off: u64, has_raw: bool) -> OutSec {
    OutSec { name: name.to_vec(), chars, align: 16, size, rva, file_off, has_raw, initialized_size: None }
}

fn uninitialized_size(gnu_ld: bool) -> u32 {
    let opts = bald_pe_write_plan::PeOptions { gnu_ld, ..Default::default() };
    let options = header_options(&opts, false);
    let sections = [
        section(b".text", 0x6000_0020, 0x1000, 1, 0x400, true),
        section(b".zz", 0xC000_0080, 0x2000, 0x10, 0, false),
        section(b".bss", 0xC000_0080, 0x3000, 0x300, 0, false),
    ];
    let order: Vec<_> = (0..sections.len()).map(OutputSectionId::from_usize_unchecked).collect();
    let mut file = vec![0u8; 0x600];
    let inputs = HeaderInputs {
        options,
        dos_stub: None,
        output_sections: &sections,
        section_order: &order,
        statement_only: &[],
        text_section: Some(order[0]),
        entry_rva: 0x1000,
        image_end: 0x4000,
        headers_size: 0x400,
        reloc_rva: 0,
        reloc_size: 0,
        import_dirs: [0; 4],
        exception_dir: [0; 2],
        export_dir: [0; 2],
        tls_dir: [0; 2],
        debug_dir: [0; 2],
        delay_dir: [0; 2],
        load_config_dir: [0; 2],
        resource_dir: [0; 2],
    };
    write_headers(&mut file, &inputs).unwrap();
    let optional = pe_offset_for(None, gnu_ld) + 24;
    Le::get_at::<u32>(&file, optional + 12)
}

/// LLD's `writeHeader` never sets `SizeOfUninitializedData`; GNU ld counts
/// uninitialized sections.
#[test]
fn lld_leaves_size_of_uninitialized_data_zero() {
    assert_eq!(uninitialized_size(false), 0);
    assert_eq!(uninitialized_size(true), 0x600, "GNU ld sums the file-aligned virtual sizes");
}
