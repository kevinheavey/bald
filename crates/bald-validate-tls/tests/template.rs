#![forbid(unsafe_code)]

use bald_validate_elf::{Elf, ReadError, Section, Segment};
use bald_validate_tls::locate;
use std::collections::{BTreeMap, BTreeSet};

fn image(kind: u16, sections: Vec<Section<'static>>) -> Elf<'static> {
    Elf { kind, entry: 0, phoff: 0, sections, segments: vec![], symbols: vec![], relas: vec![] }
}

#[test]
fn zero_filled_tls_accepts_only_minimal_or_consistent_file_alignment() {
    let byte = Section {
        name: b".tbss",
        kind: 8,
        flags: 0x403,
        offset: 0,
        addr: 0,
        size: 1,
        align: 1,
        entsize: 0,
        link: 0,
        info: 0,
        data: &[],
    };
    let aligned = Section { align: 8, ..byte };
    let input = [image(1, vec![byte]), image(1, vec![byte, aligned, Section { align: 64, ..byte }])];
    let check = |size, memsz| {
        let mut output = image(3, vec![Section { addr: 0x2000, size, ..aligned }]);
        output.segments.push(Segment { kind: 7, flags: 4, offset: 0, vaddr: 0x2000, filesz: 0, memsz, align: 8 });
        let mut locations = BTreeMap::new();
        locate(&input, &output, &BTreeSet::from([(1, 2)]), &mut locations)?;
        Ok::<_, ReadError>(locations)
    };
    let minimal = check(9, 9).unwrap();
    assert_eq!(minimal[&(1, 0)].address, 0x2001);
    assert_eq!(minimal[&(1, 1)].address, 0x2008);
    let grouped = check(17, 17).unwrap();
    assert_eq!(grouped[&(1, 0)].address, 0x2008);
    assert_eq!(grouped[&(1, 1)].address, 0x2010);
    for (section, segment) in [(8, 8), (10, 10), (16, 16), (18, 18), (9, 17), (17, 9), (65, 65)] {
        assert!(matches!(check(section, segment), Err(ReadError::Malformed(_))));
    }
}
