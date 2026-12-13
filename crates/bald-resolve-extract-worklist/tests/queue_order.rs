use bald_input_name::NameHashContext;
use bald_input_types::{GsymMeta, LazySym, LoadedFile, MemberUnit};
use bald_resolve_extract_queue::QueueEntry;
use bald_resolve_extract_seed_inputs::FileSeed;
use bald_resolve_extract_shadows::DsoShadows;
use bald_resolve_extract_types::WhyReferrer;
use bald_resolve_extract_worklist::{HeldReferences, queue_file_seeds};
use bald_resolve_lazy_table::build_lazy_table;
use bald_resolve_types::{name_confirm, name_hash};

#[test]
fn serial_and_parallel_merges_preserve_order_causes_and_held_libraries() {
    let context = NameHashContext::default();
    let keys = context.keys();
    let names: [&[u8]; 3] = [b"first", b"held", b"last"];
    let metadata: Vec<_> = names
        .iter()
        .map(|name| GsymMeta { len: name.len() as u32, flags: 0, h: name_hash(name), c: name_confirm(keys, name) })
        .collect();
    let symbols = names.map(LazySym::StrongDef);
    let member = MemberUnit {
        grouped: false.into(),
        has_deplibs: false,
        name: "archive(member)",
        archive_name_len: 0,
        rank: 0,
        read_until: Default::default(),
        data: &[],
        symbols: bald_input_types::MemberSymbols::checked(&symbols, &metadata),
    };
    let lazy =
        bald_test_support_par::par(|par| build_lazy_table(par, keys, &[LoadedFile::Lazy(&member)], &[(&metadata, 3)]));
    let entries = names.map(|name| lazy.entry_by_name(keys, name).unwrap());
    for trace in [false, true] {
        let mut seed = FileSeed::new(trace);
        let mut writer = seed.writer();
        for (entry, name) in entries.into_iter().zip(names) {
            writer.push(QueueEntry::new::<false>(&lazy, entry), || {
                assert!(trace);
                name
            });
        }
        writer.retain(|entry| entry.entry.key() != entries[1].key());
        writer.push(QueueEntry::new::<false>(&lazy, entries[1]), || {
            assert!(trace);
            names[1]
        });
        assert_eq!(seed.queue().len(), 3);
        if trace {
            assert_eq!(seed.names(), [names[0], names[2], names[1]]);
        } else {
            assert!(seed.names().is_empty());
        }
        seed.writer().push(QueueEntry::new::<true>(&lazy, entries[2]), || names[2]);
        let mut seen = Vec::new();
        seed.take_references(|entry, name| seen.push((entry.entry.key(), name)));
        assert_eq!(seen, [0, 2, 1].map(|i| (entries[i].key(), if trace { names[i] } else { &[][..] })));
        assert_eq!(seed.queue().len(), 1);
        assert!(seed.queue()[0].upgrade_common);
        assert_eq!(seed.names(), if trace { &names[2..] } else { &[][..] });
    }
    // The larger case crosses the production parallel-merge threshold.
    for count in [4, 32_768] {
        for (want_why, report) in [(false, false), (true, true), (true, false)] {
            let mut seeds: Vec<_> = (0..3)
                .map(|index| {
                    let count = if index == 1 { 1 } else { count };
                    let mut seed = FileSeed::new(report);
                    seed.as_needed = index == 1;
                    let mut writer = seed.writer();
                    for _ in 0..count {
                        writer.push(QueueEntry::new::<false>(&lazy, entries[index]), || names[index]);
                    }
                    seed
                })
                .collect();
            for reverse in [false, true] {
                if reverse {
                    seeds.reverse();
                }
                let held = [HeldReferences { library: 1, seed: &seeds[1] }];
                let mut queue = Vec::new();
                let mut causes = Vec::new();
                bald_test_support_par::par(|par| {
                    queue_file_seeds(
                        par,
                        &seeds,
                        &DsoShadows::default(),
                        &Default::default(),
                        &lazy,
                        want_why,
                        &held,
                        &mut queue,
                        &mut causes,
                    )
                });
                assert_eq!(queue.len(), count * 2);
                assert_eq!(causes.len(), if want_why { queue.len() } else { 0 });
                for (index, entry) in queue.iter().enumerate() {
                    let file = if index < count { 0 } else { 2 };
                    let source = if reverse { 2 - file } else { file };
                    assert_eq!(entry.entry.key(), entries[source].key());
                    if want_why {
                        let (name, referrer) = causes[index];
                        assert_eq!(name, if report { names[source] } else { &[][..] });
                        assert!(matches!(referrer, WhyReferrer::File(id) if id.index() == file));
                    }
                }
                if reverse {
                    seeds.reverse();
                }
            }
        }
    }
}
