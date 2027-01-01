use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_AMD64_ADDR32, IMAGE_REL_ARM64_ADDR32,
};
use bald_pe_image_layout::symbols::{ImportAddresses, Symbols};
use bald_pe_incr_pseudo_state::View;
use bald_pe_names::names::NameMap;
use bald_pe_pseudo_reloc as pseudo_reloc;
use bald_pe_write_plan::{OutSec, PeOptions, Placement};
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::{CommonAlignment, OutputSectionId};
use bald_test_support_pe_prepared::empty_prepared;

fn fixture() -> Prepared<'static> {
    let mut p = empty_prepared();
    p.spelling.demangle = true;
    let source = OutputSectionId::from_usize_unchecked(0);
    let target = OutputSectionId::from_usize_unchecked(1);
    for (name, align, size) in [(b".data".as_slice(), 64, 76), (b".rdata".as_slice(), 8, 24)] {
        let id = OutputSectionId::from_usize_unchecked(p.outsecs.len());
        p.out_index.insert(name, id);
        p.outsecs.push(OutSec {
            number: None,
            name: name.to_vec(),
            chars: 0xc0000040,
            align,
            size,
            rva: 0,
            file_off: 0,
            has_raw: true,
            initialized_size: None,
        });
        p.order.push(id);
    }
    p.deferred_merges = vec![(b".data", b".rdata")];
    p.placements = vec![
        vec![
            Placement { out: source, off: 0, ..Default::default() },
            Placement { out: source, off: 64, ..Default::default() },
        ]
        .into(),
    ];
    p.comdats = vec![vec![None, None]];
    assert_eq!(target.index(), 1);
    p
}

fn object(machine: u16, kind: u16) -> Vec<u8> {
    let mut bytes = vec![0u8; 20 + 2 * 40];
    Le::put_at::<u16>(&mut bytes, 0, machine);
    Le::put_at(&mut bytes, 2, 2u16);
    for (index, (name, chars)) in [(b".data$A\0", 0xc0300040u32), (b".data$B\0", 0xc0700040)].into_iter().enumerate() {
        let header = 20 + index * 40;
        bytes[header..header + 8].copy_from_slice(name);
        Le::put_at(&mut bytes, header + 16, 12u32);
        let raw = bytes.len() as u32;
        Le::put_at::<u32>(&mut bytes, header + 20, raw);
        bytes.resize(bytes.len() + 12, 0);
        let reloc = bytes.len() as u32;
        Le::put_at::<u32>(&mut bytes, header + 24, reloc);
        Le::put_at(&mut bytes, header + 32, 1u16);
        Le::put_at::<u32>(&mut bytes, header + 36, chars);
        bytes.extend_from_slice(&8u32.to_le_bytes());
        bytes.extend_from_slice(&0u32.to_le_bytes());
        bytes.extend_from_slice(&kind.to_le_bytes());
    }
    let symbols = bytes.len() as u32;
    Le::put_at::<u32>(&mut bytes, 8, symbols);
    Le::put_at(&mut bytes, 12, 1u32);
    bytes.extend_from_slice(b"values\0\0");
    bytes.extend_from_slice(&[0; 8]);
    bytes.extend_from_slice(&[2, 0]);
    bytes.extend_from_slice(&4u32.to_le_bytes());
    bytes
}

#[test]
fn runtime_table_and_snapshot_follow_individually_repacked_native_contributions() {
    for (machine, kind) in
        [(IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_ADDR32), (IMAGE_FILE_MACHINE_ARM64, IMAGE_REL_ARM64_ADDR32)]
    {
        let bytes = object(machine, kind);
        let objects = [CoffObject::parse("mixed.obj", &bytes).unwrap()];
        let mut prepared = fixture();
        prepared.arm64 = machine == IMAGE_FILE_MACHINE_ARM64;
        let options = PeOptions {
            auto_import: true,
            auto_import_symbols: vec![b"values".to_vec()],
            runtime_relocator_known: true,
            ..Default::default()
        };
        let table =
            bald_test_support_par::par(|par| pseudo_reloc::reserve(par, &objects, &mut prepared, &options, true))
                .unwrap();
        // The runtime table makes the destination 60 bytes long. Its first
        // 4-byte native source then lands at 60, and its 64-byte sibling at 128.
        assert_eq!(prepared.outsecs[1].size, 60);
        bald_test_support_par::par(|par| {
            bald_pe_directory_merge::apply_objects(par, &mut prepared, &[], &objects, CommonAlignment::Msvc)
        })
        .unwrap();
        assert_eq!(
            prepared.placements[0].iter().map(|p| (p.out.index(), p.off)).collect::<Vec<_>>(),
            [(1, 60), (1, 128)]
        );
        assert_eq!(prepared.merged[0].unwrap().offset, 0);
        prepared.outsecs[1].rva = 0x2000;
        bald_pe_directory_merge::place_virtual(&mut prepared).unwrap();
        let symbols = Symbols {
            absolutes: Default::default(),
            unresolved: Default::default(),
            null_weak: Default::default(),
            definitions: bald_test_support_par::par(|par| NameMap::from_groups(par, &[], |_, _| {})),
            local_rvas: Default::default(),
            public_sources: None,
            local_import_publics: vec![],
            alias_publics: vec![],
            warnings: vec![],
            short_aliases: [None, None],
        };
        let imports = ImportAddresses {
            idata_rva: 0x3000,
            slots: [(b"values".to_vec().into(), 0x3080)].into_iter().collect(),
            thunks: Default::default(),
            x64_slots: Default::default(),
            chunks: Default::default(),
        };
        let mut image = vec![0u8; prepared.outsecs[1].size as usize];
        table.write(&mut image, &prepared, &symbols, &imports).unwrap();
        let records: Vec<_> = image[36..60]
            .as_chunks::<12>()
            .0
            .iter()
            .map(|row| std::array::from_fn::<_, 3, _>(|i| Le::get_at::<u32>(row, 4 * i)))
            .collect();
        assert_eq!(records, [[0x3080, 0x2044, 32], [0x3080, 0x2088, 32]]);
        let encoded = table.snapshot(&prepared, Some(15)).unwrap().unwrap();
        let ledger = View::parse(&encoded).unwrap();
        let rows = ledger.sites(0).unwrap();
        assert_eq!(
            rows.iter().map(|row| (row.offset, row.rva, row.ordinal)).collect::<Vec<_>>(),
            [(8, 0x2044, 0), (8, 0x2088, 1)]
        );
        assert_eq!(ledger.table.rva, 0x2018);
    }
}

/// Processor time this process has used, in clock ticks.
#[cfg(target_os = "linux")]
fn processor_ticks() -> u64 {
    let stat = std::fs::read_to_string("/proc/self/stat").unwrap();
    let fields: Vec<_> = stat[stat.rfind(')').unwrap() + 2..].split(' ').collect();
    fields[11].parse::<u64>().unwrap() + fields[12].parse::<u64>().unwrap()
}

/// Each site once walked its section's relocations from the first one: a
/// quarter of a minute for these.
#[test]
#[cfg(target_os = "linux")]
fn a_section_of_auto_imports_reads_its_relocations_once() {
    const SITES: u32 = 200_000;
    let mut bytes = object(IMAGE_FILE_MACHINE_AMD64, IMAGE_REL_AMD64_ADDR32);
    // An empty string table, then the second section's relocations. The
    // first of them holds the count, which does not fit the header.
    bytes.extend_from_slice(&4u32.to_le_bytes());
    let table = bytes.len() as u32;
    let header = 20 + 40;
    Le::put_at::<u32>(&mut bytes, header + 24, table);
    Le::put_at(&mut bytes, header + 32, u16::MAX);
    Le::put_at(&mut bytes, header + 36, 0xc1700040u32);
    for address in std::iter::once(SITES + 1).chain((0..SITES).map(|_| 8)) {
        bytes.extend_from_slice(&address.to_le_bytes());
        bytes.extend_from_slice(&0u32.to_le_bytes());
        bytes.extend_from_slice(&IMAGE_REL_AMD64_ADDR32.to_le_bytes());
    }
    let objects = [CoffObject::parse("many.obj", &bytes).unwrap()];
    let mut prepared = fixture();
    let options = PeOptions {
        auto_import: true,
        auto_import_symbols: vec![b"values".to_vec()],
        runtime_relocator_known: true,
        ..Default::default()
    };
    let before = processor_ticks();
    bald_test_support_par::par(|par| pseudo_reloc::reserve(par, &objects, &mut prepared, &options, false)).unwrap();
    let ticks = processor_ticks() - before;
    let (_, _, size) = prepared.runtime_pseudo_reloc.unwrap();
    assert_eq!(size, 12 * (u64::from(SITES) + 1 + 1));
    assert!(ticks < 300, "{ticks} clock ticks");
}
