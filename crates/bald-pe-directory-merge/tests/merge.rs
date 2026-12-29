use bald_binary_read::endian::{ByteOrder, Le};
use bald_pe_write_plan::Placement;
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::{CommonAlignment, OutputSectionId};
use bald_test_support_pe_prepared::{MergeShape, merge_fixture};

fn native_idata_object() -> Vec<u8> {
    let mut data = vec![0; 20 + 4 * 40];
    Le::put_at::<u16>(&mut data, 0, 0x8664u16);
    Le::put_at(&mut data, 2, 4u16);
    for (i, (name, size, chars)) in [
        (b".idata$2", 20u32, 0xc0300040u32),
        (b".idata$4", 16, 0xc0600040),
        (b".idata$5", 16, 0xc0600040),
        (b".idata$7", 8, 0xc0100040),
    ]
    .into_iter()
    .enumerate()
    {
        let at = 20 + i * 40;
        let offset = data.len() as u32;
        data[at..at + 8].copy_from_slice(name);
        Le::put_at::<u32>(&mut data, at + 16, size);
        Le::put_at::<u32>(&mut data, at + 20, offset);
        Le::put_at::<u32>(&mut data, at + 36, chars);
        data.resize(data.len() + size as usize, 0);
        if i == 1 || i == 2 {
            Le::put_at::<u64>(&mut data, offset as usize, 0x8000000000000001u64);
        }
    }
    data
}

#[test]
fn native_merge_preserves_traditional_directory_coordinates_and_reserved_null() {
    let bytes = native_idata_object();
    let objects = [bald_coff::CoffObject::parse("native-idata", &bytes).unwrap()];
    let source = OutputSectionId::from_usize_unchecked(0);
    let target = OutputSectionId::from_usize_unchecked(2);
    for reserved in [false, true] {
        let mut p = fixture(0, MergeShape::None);
        p.outsecs[0].name = b".idata".to_vec();
        p.outsecs[0].align = 32;
        p.outsecs[0].size = 120;
        p.outsecs[2].size = 88;
        p.outsecs[2].align = 8;
        p.out_index.insert(b".idata", source);
        p.deferred_merges = vec![(b".idata", b".rdata")];
        p.placements =
            vec![([0, 64, 96, 112].map(|off| Placement { out: source, off, ..Default::default() }).to_vec()).into()];
        p.traditional_import = reserved.then_some(bald_pe_write_plan::TraditionalImportPlan {
            out: source,
            dir_off: 0,
            dir_size: 40,
            iat_off: 96,
            iat_size: 16,
        });
        bald_test_support_par::par(|par| {
            bald_pe_directory_merge::apply_objects(par, &mut p, &[], &objects, CommonAlignment::Msvc)
        })
        .unwrap();
        if !reserved {
            // Plain native chunks still use their individual alignments.
            assert_eq!(p.merged[0].unwrap().offset, 0);
            assert_eq!(p.placements[0][0].off, 88);
            assert_eq!(p.placements[0][1].off, 128);
            continue;
        }
        assert_eq!(p.merged[0].unwrap().offset, 96);
        for (place, old) in p.placements[0].iter().zip([0, 64, 96, 112]) {
            assert_eq!((place.out, place.off), (target, old + 96));
        }
        p.outsecs[2].rva = 0x2000;
        bald_pe_directory_merge::place_virtual(&mut p).unwrap();
        let import = p.traditional_import.unwrap();
        assert_eq!(p.outsecs[0].rva + import.dir_off, 0x2060);
        assert_eq!(p.outsecs[0].rva + import.iat_off, 0x20c0);
        assert_eq!(import.dir_size, 40);
        let mut image = vec![0u8; p.outsecs[2].size as usize];
        for (section, place) in objects[0].sections.iter().zip(&p.placements[0]) {
            let data = objects[0].section_data(section);
            image[place.off as usize..place.off as usize + data.len()].copy_from_slice(data);
        }
        assert_eq!(&image[116..136], &[0; 20]);
        for at in [160, 192] {
            assert_eq!(&image[at..at + 8], &0x8000000000000001u64.to_le_bytes());
            assert_eq!(&image[at + 8..at + 16], &[0; 8]);
        }
    }
}

fn fixture(count: usize, shape: MergeShape) -> Prepared<'static> {
    let mut prepared = merge_fixture(count, shape);
    prepared.spelling.demangle = true;
    prepared
}

type Merged = (Vec<(usize, u64, bool)>, Vec<usize>, Vec<u64>, Vec<Option<(usize, u64)>>);

fn merged(shape: MergeShape) -> Merged {
    let mut p = fixture(7, shape);
    bald_test_support_par::par(|par| bald_pe_directory_merge::apply(par, &mut p, &[])).unwrap();
    (
        p.placements.iter().flatten().map(|place| (place.out.index(), place.off, place.dropped())).collect(),
        p.order.iter().map(|id| id.index()).collect(),
        p.outsecs.iter().map(|out| out.size).collect(),
        p.merged.iter().map(|m| m.map(|m| (m.target.index(), m.offset))).collect(),
    )
}

#[test]
fn deferred_merges_append_sources_and_move_their_placements() {
    let (places, order, sizes, merges) = merged(MergeShape::Single);
    assert_eq!(
        places,
        [(0, 0, true), (1, 1, false), (2, 2, false), (3, 3, false), (2, 64, false), (1, 1, false), (2, 2, false)]
    );
    assert_eq!((order, sizes), (vec![2, 3, 1], vec![64, 64, 128, 64]));
    assert_eq!(merges, [Some((2, 64)), None, None, None]);

    let (places, order, sizes, merges) = merged(MergeShape::Chain);
    assert_eq!(
        places,
        [
            (0, 0, true),
            (3, 129, false),
            (3, 66, false),
            (3, 3, false),
            (3, 192, false),
            (3, 129, false),
            (3, 66, false)
        ]
    );
    assert_eq!((order, sizes), (vec![3], vec![64, 128, 192, 256]));
    assert_eq!(merges, [Some((1, 64)), Some((2, 64)), Some((3, 64)), None]);

    let (places, order, sizes, merges) = merged(MergeShape::Fan);
    assert_eq!(
        places,
        [
            (0, 0, true),
            (3, 129, false),
            (3, 194, false),
            (3, 3, false),
            (3, 64, false),
            (3, 129, false),
            (3, 194, false)
        ]
    );
    assert_eq!((order, sizes), (vec![3], vec![64, 64, 64, 256]));
    assert_eq!(merges, [Some((3, 64)), Some((3, 128)), Some((3, 192)), None]);
}

#[test]
fn missing_sources_leave_placements_and_a_self_merge_is_cyclic() {
    let (places, order, sizes, merges) = merged(MergeShape::Missing);
    assert_eq!(
        places,
        [(0, 0, true), (1, 1, false), (2, 2, false), (3, 3, false), (0, 0, false), (1, 1, false), (2, 2, false)]
    );
    assert_eq!((order, sizes), (vec![2, 0, 3, 1], vec![64; 4]));
    assert_eq!(merges, [None; 4]);
    let mut p = fixture(32, MergeShape::None);
    p.deferred_merges = vec![(b".pdata", b".pdata")];
    let error = bald_test_support_par::par(|par| bald_pe_directory_merge::apply(par, &mut p, &[])).unwrap_err();
    assert_eq!(error.to_string(), "cyclic PE directory merge");
}

/// Data sections are zero from the start. Writing their zeros again made a
/// link hold all of a huge zero section in memory, where the output file can
/// have a hole.
#[test]
fn zero_storage_writes_only_over_trap_fill() {
    // Two sections of 64 zero bytes with no contents in the file.
    let mut bytes = vec![0; 20 + 2 * 40];
    Le::put_at::<u16>(&mut bytes, 0, 0x8664u16);
    Le::put_at(&mut bytes, 2, 2u16);
    for at in [20, 60] {
        bytes[at..at + 5].copy_from_slice(b".zero");
        Le::put_at::<u32>(&mut bytes, at + 16, 64u32);
        Le::put_at::<u32>(&mut bytes, at + 36, 0xc0000040u32);
    }
    let objects = [bald_coff::CoffObject::parse("zeros", &bytes).unwrap()];
    let [data, code] = [2, 3].map(OutputSectionId::from_usize_unchecked);
    let mut p = fixture(0, MergeShape::None);
    p.file_align = 512;
    p.merged = vec![None; p.outsecs.len()];
    p.outsecs[data.index()].file_off = 512;
    p.outsecs[code.index()].file_off = 1024;
    p.outsecs[code.index()].chars = 0x60000020;
    p.placements = vec![([data, code].map(|out| Placement { out, ..Default::default() }).to_vec()).into()];
    let mut image = vec![0xcc; 1536];
    bald_test_support_par::par(|par| bald_pe_directory_merge::zero_storage(par, &mut image, &objects, &p)).unwrap();
    assert!(image[..1024].iter().all(|&byte| byte == 0xcc), "data sections are left alone");
    assert_eq!(image[1024..1088], [0; 64]);
    assert!(image[1088..].iter().all(|&byte| byte == 0xcc));
}

#[test]
fn many_rules_do_not_each_read_every_section() {
    const RULES: usize = 20_000;
    let names: Vec<Vec<u8>> = (0..RULES).map(|i| format!(".s{i}").into_bytes()).collect();
    let mut p = fixture(0, MergeShape::None);
    let first = p.outsecs.len();
    for name in &names {
        p.out_index.insert(name, OutputSectionId::from_usize_unchecked(p.outsecs.len()));
        p.outsecs.push(bald_pe_write_plan::OutSec::unplaced(name, 0x4000_0040, 1, 1, true));
        p.original_sizes.push(1);
        p.merged.push(None);
    }
    p.deferred_merges = names.iter().map(|name| (name.as_slice(), b".all".as_slice())).collect();
    let start = std::time::Instant::now();
    bald_test_support_par::par(|par| {
        bald_pe_directory_merge::apply_objects(par, &mut p, &[], &[], CommonAlignment::Msvc)
    })
    .unwrap();
    assert!(start.elapsed().as_secs() < 10, "{:?}", start.elapsed());
    let all = p.out_index[b".all".as_slice()];
    assert_eq!(p.outsecs.len(), first + RULES + 1);
    assert_eq!(p.outsecs[all.index()].size, RULES as u64);
    assert!((first..first + RULES).all(|i| p.merged[i].is_some_and(|merge| merge.target == all)));
}
