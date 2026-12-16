use bald_elf_types::{SHF_ALLOC, SHF_TLS, SHT_NOBITS, SHT_PROGBITS};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::Segment;
use bald_layout_segments::{mapped_load_count, omit_empty_loads};
use bald_test_support_output_section::section;

fn load(first: usize, last: usize, offset: u64, filesz: u64) -> Segment {
    Segment { first, last, offset, filesz, flags: 0, vaddr: 0, paddr: 0, memsz: 0, align: 1 }
}

#[test]
fn counting_and_pruning_agree_on_headers_tls_and_bss() {
    let sections = [
        section(b".empty", SHF_ALLOC, SHT_PROGBITS, 0, 1, 0),
        section(b".tbss", SHF_ALLOC | SHF_TLS, SHT_NOBITS, 4, 1, 0),
        section(b".bss", SHF_ALLOC, SHT_NOBITS, 4, 1, 0),
        section(b".tdata", SHF_ALLOC | SHF_TLS, SHT_PROGBITS, 4, 1, 0),
    ];
    let order = [0, 1, 2, 3, 1].map(OutputSectionId::from_u32);
    for headers in [true, false] {
        let mut loads =
            vec![load(0, 0, 0, if headers { 64 } else { 0 }), load(1, 2, 64, 0), load(3, 3, 64, 4), load(4, 4, 68, 4)];
        let count = mapped_load_count(&loads, &sections, &order, headers);
        assert_eq!(count, 2 + usize::from(headers));
        // Placement can leave an empty range with no section in the order.
        loads.push(load(5, 3, 72, 4));
        let mut end = 76;
        omit_empty_loads(&mut loads, &sections, &order, &mut end, 64);
        assert_eq!(loads.len(), count);
        assert_eq!(loads[0].first, usize::from(!headers));
        assert_eq!(loads.last().unwrap().first, 3);
        assert_eq!(end, 68);
    }
}
