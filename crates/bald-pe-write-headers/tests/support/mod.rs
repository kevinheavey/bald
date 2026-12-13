use bald_binary_read::endian::{ByteOrder, Le};
use bald_pe_write_headers::{HeaderInputs, header_options, pe_offset_for, write_headers};
use bald_pe_write_plan::OutSec;
use bald_pe_write_types::OutputSectionId;

pub fn section(name: &[u8], chars: u32, rva: u64, size: u64, file_off: u64, has_raw: bool) -> OutSec {
    OutSec { number: None, name: name.to_vec(), chars, align: 16, size, rva, file_off, has_raw, initialized_size: None }
}

/// Encode sections laid out one page apart, with .text first, and read the
/// optional header's code, initialized data and uninitialized data sizes.
pub fn section_sizes(gnu_ld: bool, sections: &[OutSec], file_size: usize) -> [u32; 3] {
    let opts = bald_pe_write_plan::PeOptions { gnu_ld, ..Default::default() };
    let options = header_options(&opts, false);
    let order: Vec<_> = (0..sections.len()).map(OutputSectionId::from_usize_unchecked).collect();
    let mut file = vec![0u8; file_size];
    let inputs = HeaderInputs {
        options,
        dos_stub: None,
        output_sections: sections,
        section_order: &order,
        statement_only: &[],
        text_section: Some(order[0]),
        entry_rva: 0x1000,
        image_end: 0x1000 * (sections.len() as u64 + 1),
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
    [4, 8, 12].map(|at| Le::get_at::<u32>(&file, optional + at))
}
