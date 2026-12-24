use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_pe_section_plan::SectionPlan;
use bald_pe_section_plan::{DefaultMerges, Discovered};
use bald_pe_write_plan::{OutSec, Placement};
use bald_pe_write_types::{InputSectionRef, OutputSectionId};
use bald_test_support_pe_sections::{fixture, object_bytes};

fn place_sections<'a>(
    objects: &'a [CoffObject<'a>],
    discovered: Discovered<'a>,
    defaults: DefaultMerges,
) -> anyhow::Result<SectionPlan<'a>> {
    bald_test_support_par::par(|par| {
        bald_pe_section_placement::place(
            par,
            objects,
            discovered,
            Vec::new(),
            Default::default(),
            false,
            defaults,
            None,
        )
    })
}

/// One object contributing only merge directives.
fn no_sections() -> Discovered<'static> {
    Discovered {
        long_names: Vec::new(),
        outsecs: Vec::new(),
        out_index: Default::default(),
        placements: vec![Vec::new().into()],
        contributions: Vec::new(),
    }
}

#[test]
fn gnu_import_tables_observe_target_words_without_changing_msvc_alignment() {
    for machine in [0x14cu16, 0x8664, 0xaa64] {
        let word = if machine == 0x14c { 4 } else { 8 };
        for null in [false, true] {
            for declared in [4u64, 8, 32] {
                let mut sections = vec![(b".idata$2", 40u32, 4)];
                if null {
                    sections.push((b".idata$3", 20, 4));
                }
                sections.extend([(b".idata$4", 2 * word, declared), (b".idata$5", 2 * word, declared)]);
                let mut bytes = vec![0u8; 20 + 40 * sections.len()];
                Le::put_at::<u16>(&mut bytes, 0, machine);
                Le::put_at(&mut bytes, 2, sections.len() as u16);
                for (i, (name, size, align)) in sections.iter().enumerate() {
                    let at = 20 + 40 * i;
                    let offset = bytes.len() as u32;
                    bytes[at..at + 8].copy_from_slice(*name);
                    Le::put_at::<u32>(&mut bytes, at + 16, *size);
                    Le::put_at::<u32>(&mut bytes, at + 20, offset);
                    let chars = 0xc0000040u32 | (align.trailing_zeros() + 1) << 20;
                    Le::put_at::<u32>(&mut bytes, at + 36, chars);
                    bytes.resize(bytes.len() + *size as usize, 0);
                }
                let objects = [CoffObject::parse("native-tables", &bytes).unwrap()];
                let out = OutputSectionId::from_usize_unchecked(0);
                for defaults in [DefaultMerges::None, DefaultMerges::Msvc] {
                    let discovered = Discovered {
                        long_names: Vec::new(),
                        outsecs: vec![OutSec {
                            number: None,
                            name: b".idata".to_vec(),
                            chars: 0xc0000040,
                            align: declared,
                            size: 0,
                            rva: 0,
                            file_off: 0,
                            has_raw: true,
                            initialized_size: None,
                        }],
                        out_index: [(b".idata".as_slice(), out)].into_iter().collect(),
                        placements: vec![vec![Placement { out, ..Default::default() }; sections.len()].into()],
                        contributions: (0..sections.len())
                            .map(|i| (InputSectionRef::from_indices_unchecked(0, i), out, 0))
                            .collect(),
                    };
                    let plan = place_sections(&objects, discovered, defaults).unwrap();
                    let table = if null { 2 } else { 1 };
                    let gnu = defaults == DefaultMerges::None;
                    let required = if gnu { declared.max(u64::from(word)) } else { declared };
                    for index in [table, table + 1] {
                        assert_eq!(plan.placements[0][index].off % required, 0);
                    }
                    assert_eq!(plan.traditional_import.unwrap().dir_size, 60);
                    if declared == 4 {
                        assert_eq!(plan.placements[0][table].off, if gnu && word == 8 { 64 } else { 60 });
                    }
                }
            }
        }
    }
    let empty = Discovered {
        long_names: Vec::new(),
        outsecs: Vec::new(),
        out_index: Default::default(),
        placements: Vec::new(),
        contributions: Vec::new(),
    };
    let plan = place_sections(&[], empty, DefaultMerges::None).unwrap();
    assert!(plan.traditional_import.is_none());
    assert!(plan.outsecs.is_empty());
}

fn place(directives: &[u8]) -> anyhow::Result<SectionPlan<'static>> {
    let bytes = Box::leak(object_bytes(directives).into_boxed_slice());
    let objects = Box::leak(Box::new([CoffObject::parse("merges", bytes).unwrap()]));
    let mut d = fixture(7, 3);
    d.out_index.insert(b".bss", OutputSectionId::from_usize_unchecked(7));
    for (i, section) in d.outsecs.iter_mut().enumerate() {
        section.align = 1 << (i % 6);
        section.chars = if i % 2 == 0 { 0x40000040 } else { 0x60000020 };
    }
    place_sections(objects, d, DefaultMerges::None)
}

fn layout(plan: &SectionPlan<'_>) -> (Vec<u64>, Vec<(usize, u64, bool)>) {
    (
        plan.outsecs.iter().map(|out| out.size).collect(),
        plan.placements.iter().flatten().map(|place| (place.out.index(), place.off, place.dropped())).collect(),
    )
}

#[test]
fn merges_append_sources_in_directive_order_and_follow_chains() {
    let merged = place(b" /merge:a=target /merge:b=target").unwrap();
    let (sizes, places) = layout(&merged);
    assert_eq!(sizes, [0, 0, 64, 64, 64, 64, 64, 64, 192, 64]);
    assert_eq!(
        places,
        [(0, 0, true), (8, 129, false), (2, 2, false), (3, 3, false), (4, 0, false), (8, 65, false), (8, 130, false)]
    );
    for name in [b"a".as_slice(), b"b", b"target"] {
        assert_eq!(merged.out_index[name].index(), 8);
    }
    assert!(merged.warnings.is_empty() && merged.deferred_merges.is_empty());
    let chained = place(b" /merge:a=b /merge:b=target").unwrap();
    assert_eq!(layout(&chained), (sizes, places));
}

#[test]
fn missing_sources_conflicts_and_cycles() {
    let (sizes, places) = layout(&place(b" /merge:missing=target").unwrap());
    assert_eq!(sizes, [64; 10]);
    assert_eq!(
        places,
        [(0, 0, true), (1, 1, false), (2, 2, false), (3, 3, false), (4, 0, false), (0, 1, false), (1, 2, false)]
    );
    let conflict = place(b" /merge:a=target /merge:a=c").unwrap();
    assert_eq!(conflict.warnings, [bald_pe_warning::Warning::from("a=c: already merged into target")]);
    assert_eq!(layout(&conflict).0, [0, 64, 64, 64, 64, 64, 64, 64, 128, 64]);
    let error = place(b" /merge:a=b /merge:b=a").err().unwrap();
    assert_eq!(format!("{error:#}"), "cyclic /MERGE directives");
}

#[test]
fn msvc_defaults_follow_user_chains_without_overriding_explicit_sources() {
    let bytes = object_bytes(b"/merge:.rdata=CONST /merge:.idata=USER");
    let objects = [CoffObject::parse("<command line>", &bytes).unwrap()];
    let plan = place_sections(&objects, no_sections(), DefaultMerges::Msvc).unwrap();
    assert!(plan.deferred_merges.contains(&(b".idata".as_slice(), b"USER".as_slice())));
    assert!(plan.deferred_merges.contains(&(b".didat".as_slice(), b"CONST".as_slice())));
    for from in [b".xdata".as_slice(), b".00cfg"] {
        assert!(plan.deferred_merges.contains(&(from, b"CONST".as_slice())));
    }
    assert!(!plan.deferred_merges.iter().any(|(from, _)| *from == b".bss"));
    let destination = &plan.outsecs[plan.out_index[b"CONST".as_slice()].index()];
    assert_eq!(destination.chars, 0x40000040);
    let gnu = place_sections(&objects, no_sections(), DefaultMerges::None).unwrap();
    assert!(!gnu.deferred_merges.iter().any(|(from, _)| *from == b".didat"));
}

#[test]
fn lld_mingw_adds_constructor_merges_and_preserves_user_priority() {
    let bytes = object_bytes(b"/merge:.CRT=USER /merge:.rdata=CONST");
    let objects = [CoffObject::parse("<command line>", &bytes).unwrap()];
    let plan = place_sections(&objects, no_sections(), DefaultMerges::MinGw).unwrap();
    for from in [b".idata".as_slice(), b".didat", b".edata", b".ctors", b".dtors"] {
        assert!(plan.deferred_merges.contains(&(from, b"CONST".as_slice())), "missing merge for {from:?}");
    }
    for (from, to) in [(b".CRT".as_slice(), b"USER".as_slice()), (b".xdata", b"CONST"), (b".00cfg", b"CONST")] {
        assert!(plan.deferred_merges.contains(&(from, to)));
    }
    assert!(!plan.deferred_merges.iter().any(|(from, _)| *from == b".bss"));
}

#[test]
fn lld_defaults_precede_native_object_directives() {
    let bytes = object_bytes(b"/merge:.CRT=USER /merge:.idata=USER /merge:.rdata=CONST");
    let objects = [CoffObject::parse("native-directives.obj", &bytes).unwrap()];
    let plan = place_sections(&objects, no_sections(), DefaultMerges::MinGw).unwrap();
    assert!(plan.deferred_merges.contains(&(b".idata".as_slice(), b"CONST".as_slice())));
    assert_eq!(plan.warnings.len(), 2);
    assert!(plan.warnings.iter().all(|warning| warning.to_string().ends_with("already merged into .rdata")));
}

#[test]
fn default_ordinary_aliases_wait_for_directory_reservations() {
    let bytes = object_bytes(b"");
    let objects = [CoffObject::parse("ordinary.obj", &bytes).unwrap()];
    let names: [&[u8]; 5] = [b".bss", b".xdata", b".CRT", b".data", b".rdata"];
    let outsecs = names
        .iter()
        .enumerate()
        .map(|(i, name)| OutSec {
            number: None,
            name: name.to_vec(),
            chars: if i == 0 || i == 3 { 0xc0000040 } else { 0x40000040 },
            align: 8,
            size: 16,
            rva: 0,
            file_off: 0,
            has_raw: i != 0,
            initialized_size: None,
        })
        .collect();
    let out_index =
        names.iter().enumerate().map(|(i, &name)| (name, OutputSectionId::from_usize_unchecked(i))).collect();
    let plan = place_sections(
        &objects,
        Discovered {
            long_names: Vec::new(),
            outsecs,
            out_index,
            placements: vec![
                (0..5)
                    .map(|i| Placement { out: OutputSectionId::from_usize_unchecked(i), ..Default::default() })
                    .collect(),
            ],
            contributions: Vec::new(),
        },
        DefaultMerges::MinGw,
    )
    .unwrap();
    // Zero storage follows individual native chunks; readonly aliases follow
    // generated debug/directory chunks, as observed with lld-link 23.
    assert_eq!(plan.out_index[b".bss".as_slice()], plan.out_index[b".data".as_slice()]);
    assert!(!plan.deferred_merges.iter().any(|(from, _)| *from == b".bss"));
    for source in [b".xdata".as_slice(), b".CRT"] {
        assert_ne!(plan.out_index[source], plan.out_index[b".rdata".as_slice()]);
        assert!(plan.deferred_merges.contains(&(source, b".rdata".as_slice())));
        assert_eq!(plan.outsecs[plan.out_index[source].index()].size, 16);
    }
    assert_eq!(plan.outsecs[plan.out_index[b".rdata".as_slice()].index()].size, 16);
    assert_eq!(plan.placements[0][0].out, plan.out_index[b".data".as_slice()]);
    assert_eq!(plan.placements[0][1].out, plan.out_index[b".xdata".as_slice()]);
    assert_eq!(plan.placements[0][2].out, plan.out_index[b".CRT".as_slice()]);
    assert!(plan.deferred_merges.contains(&(b".idata".as_slice(), b".rdata".as_slice())));
}

#[test]
fn early_bss_merges_keep_initialized_input_extent_and_virtual_tail() {
    for bss_size in [0u32, 64] {
        let mut bytes = vec![0u8; 100 + 32768];
        Le::put_at::<u16>(&mut bytes, 0, 0xaa64u16);
        Le::put_at(&mut bytes, 2, 2u16);
        for (i, (name, size, pointer, chars)) in
            [(b".data".as_slice(), 32768u32, 100u32, 0xc0300040u32), (b".bss".as_slice(), bss_size, 0, 0xc0300080)]
                .into_iter()
                .enumerate()
        {
            let at = 20 + 40 * i;
            bytes[at..at + name.len()].copy_from_slice(name);
            Le::put_at::<u32>(&mut bytes, at + 16, size);
            Le::put_at::<u32>(&mut bytes, at + 20, pointer);
            Le::put_at::<u32>(&mut bytes, at + 36, chars);
        }
        let objects = [CoffObject::parse("ordinary-data", &bytes).unwrap()];
        let mut outsecs = Vec::new();
        let mut out_index = rustc_hash::FxHashMap::default();
        let mut placements = Vec::new();
        let mut contributions = Vec::new();
        for (i, name) in [b".data".as_slice(), b".bss"].into_iter().enumerate() {
            let id = OutputSectionId::from_usize_unchecked(i);
            outsecs.push(OutSec {
                number: None,
                name: name.to_vec(),
                chars: objects[0].sections[i].characteristics & 0xfe0000e0,
                align: 4,
                size: 0,
                rva: 0,
                file_off: 0,
                has_raw: false,
                initialized_size: None,
            });
            out_index.insert(name, id);
            placements.push(Placement { out: id, ..Default::default() });
            contributions.push((InputSectionRef::from_indices_unchecked(0, i), id, 0));
        }
        let plan = place_sections(
            &objects,
            Discovered {
                long_names: Vec::new(),
                outsecs,
                out_index,
                placements: vec![placements.into()],
                contributions,
            },
            DefaultMerges::Msvc,
        )
        .unwrap();
        let data = &plan.outsecs[plan.out_index[b".data".as_slice()].index()];
        assert_eq!(data.size, 32768 + u64::from(bss_size));
        assert_eq!(data.raw_size(), 32768);
    }
}

/// Processor time this process has used, in clock ticks.
#[cfg(target_os = "linux")]
fn processor_ticks() -> u64 {
    let stat = std::fs::read_to_string("/proc/self/stat").unwrap();
    let fields: Vec<_> = stat[stat.rfind(')').unwrap() + 2..].split(' ').collect();
    fields[11].parse::<u64>().unwrap() + fields[12].parse::<u64>().unwrap()
}

/// Each rule once visited every placement and every section name, and the
/// first section of a new `.rdata` was sought with a walk of as many steps as
/// there are rules from each rule: half a minute for these.
#[test]
#[cfg(target_os = "linux")]
fn thousands_of_merges_visit_the_placements_once() {
    const RULES: usize = 20_000;
    let names: &'static [String] = Box::leak((0..RULES).map(|i| format!(".d{i}")).collect());
    let directives: String = names.iter().map(|name| format!(" /merge:{name}=target")).collect();
    let bytes = object_bytes(directives.as_bytes());
    let objects = [CoffObject::parse("many", &bytes).unwrap()];
    let mut d = fixture(0, 0);
    let first = d.outsecs.len();
    let mut row = Vec::new();
    for name in names {
        let id = OutputSectionId::from_usize_unchecked(d.outsecs.len());
        d.outsecs.push(OutSec::unplaced(name.as_bytes(), d.outsecs[0].chars, 64, 64, true));
        d.out_index.insert(name.as_bytes(), id);
        row.push(Placement { out: id, off: 1, ..Default::default() });
    }
    d.placements = vec![row.into()];
    let start = processor_ticks();
    let plan = place_sections(&objects, d, DefaultMerges::Msvc).unwrap();
    assert!(processor_ticks() - start < 500, "merging took over five seconds of processor time");
    let target = plan.out_index[b"target".as_slice()];
    let mut offsets: Vec<_> = plan.placements.iter().flatten().map(|place| (place.out, place.off)).collect();
    offsets.sort_unstable_by_key(|&(_, off)| off);
    assert!(offsets.iter().enumerate().all(|(i, &place)| place == (target, 64 * (i as u64 + 1) + 1)));
    assert_eq!(plan.outsecs[target.index()].size, 64 * (RULES as u64 + 1));
    assert!(plan.outsecs[first..first + RULES].iter().all(|section| section.size == 0));
}
