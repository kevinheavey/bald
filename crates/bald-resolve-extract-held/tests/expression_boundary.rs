//! An expression's reference at a DSO boundary, queued apart from the
//! references an as-needed library holds.
use bald_input_name::NameHashContext;
use bald_input_types::{GsymMeta, LazySym, LoadedFile, MemberUnit};
use bald_resolve_extract_queue::QueueEntry;
use bald_resolve_extract_seed_inputs::FileSeed;
use bald_resolve_extract_shadows::DsoShadows;
use bald_resolve_extract_worklist::queue_file_seeds;
use bald_resolve_lazy_table::build_lazy_table;
use bald_resolve_types::{name_confirm, name_hash};

#[test]
fn expression_at_a_dso_boundary_is_queued_independently_of_its_held_references() {
    let context = NameHashContext::default();
    let keys = context.keys();
    let metadata = [GsymMeta { len: 4, flags: 0, h: name_hash(b"hook"), c: name_confirm(keys, b"hook") }];
    let symbols = [LazySym::StrongDef(b"hook")];
    let member = MemberUnit {
        grouped: false.into(),
        has_deplibs: false,
        name: "a.a(member)",
        archive_name_len: 0,
        rank: 0,
        read_until: Default::default(),
        data: &[],
        symbols: bald_input_types::MemberSymbols::checked(&symbols, &metadata),
    };
    let lazy =
        bald_test_support_par::par(|par| build_lazy_table(par, keys, &[LoadedFile::Lazy(&member)], &[(&metadata, 1)]));
    let entry = lazy.entry_by_name(keys, b"hook").unwrap();
    let ordinary = QueueEntry::new::<false>(&lazy, entry);
    let expression = QueueEntry { expression: true, ..ordinary };
    let shadows = DsoShadows::default();
    for keep_library in [false, true] {
        let mut seed = FileSeed::default();
        seed.dso = true;
        seed.as_needed = true;
        let mut writer = seed.writer();
        if keep_library {
            writer.push(ordinary, || unreachable!());
        }
        writer.push(expression, || unreachable!());
        let seeds = [seed];
        let held = bald_resolve_extract_worklist::hold_as_needed_libraries((&shadows, &lazy), &seeds);
        assert_eq!(held.len(), usize::from(keep_library));
        let mut queue = Vec::new();
        bald_test_support_par::par(|par| {
            queue_file_seeds(
                par,
                &seeds,
                &shadows,
                &Default::default(),
                &lazy,
                false,
                &held,
                &mut queue,
                &mut Vec::new(),
            )
        });
        assert_eq!(queue.len(), 1);
        assert!(queue[0].expression);
        assert!(!bald_resolve_extract_held::keeps(&lazy, &expression, &Default::default()));
    }
}
