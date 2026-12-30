use super::*;
use bald_input_name::{NameHashContext, name_bytes_hash, name_confirm};
use bald_input_types::{GsymMeta, LoadedFile, MemberUnit};
use bald_resolve_lazy_table::build_lazy_table;

fn x_member(metadata: &[GsymMeta], rank: u32) -> MemberUnit<'_> {
    MemberUnit {
        name: "lib.a(x)",
        archive_name_len: 5,
        rank,
        read_until: Default::default(),
        data: &[],
        symbols: bald_input_types::MemberSymbols::checked(&[LazySym::StrongDef(b"x")], metadata),
        grouped: false.into(),
        has_deplibs: false,
    }
}

fn tracker(key: Key, at: Visit, external: bool) -> State {
    let mut facts = FactTable::default();
    facts.ensure(key);
    State {
        end: usize::MAX,
        providers: vec![Provider {
            key,
            operands: Vec::new(),
            at,
            position: 1,
            scan_position: 1,
            external: external.then(|| "x".into()),
            expression: false,
            provide: !external,
            accepted: false,
            group: false,
            group_end: 1,
            order: 0,
            cause: None,
        }],
        facts,
        ..Default::default()
    }
}
#[test]
fn accepted_opening_survives_a_later_rhs_without_suppressing_archive_demand() {
    let files: [LoadedFile<'_>; 0] = [];
    let order = ScanOrder::new(&files);
    let key = Key::Missing(0);
    let mut state = tracker(key, Visit::default(), false);
    state.names.insert(b"hook".to_vec(), key);
    state.facts.get_mut(&key).unwrap().reference = Some(0);
    let operand = Key::Missing(1);
    state.facts.ensure(operand);
    state.providers[0].operands.push(operand.into());
    state.finish(&order);
    assert!(state.active.is_empty(), "the unresolved RHS still permits ordinary archive reads");
    assert_eq!(state.provided(), Some(vec![(b"hook".to_vec(), 1)]));
    let mut defined = tracker(key, Visit::default(), false);
    defined.names.insert(b"hook".to_vec(), key);
    let fact = defined.facts.get_mut(&key).unwrap();
    fact.reference = Some(0);
    fact.definition = Some(0);
    defined.finish(&order);
    assert_eq!(defined.provided(), Some(vec![]), "retain the negative opening proof for later scans");
}
#[test]
fn deferred_opening_keeps_actual_reads_and_late_extern_cause_suppression() {
    let context = NameHashContext::default();
    let keys = context.keys();
    let metadata = [GsymMeta { h: name_bytes_hash(b"x"), c: name_confirm(keys, b"x"), len: 1, flags: 0 }];
    let member = x_member(&metadata, 2);
    let files = [LoadedFile::Lazy(&member)];
    let lazy = bald_test_support_par::par(|par| build_lazy_table(par, keys, &files, &[(metadata.as_slice(), 1)]));
    let entry = lazy.entry_by_name(keys, b"x").unwrap();
    let key = Key::Table(entry.key());
    let at = lazy.order().boundary(files.len(), None);
    let before = lazy.order().read(0);
    for promoted in [false, true] {
        let missing = Key::Missing(entry.key());
        let mut state = tracker(missing, at, false);
        state.names.insert(b"x".to_vec(), missing);
        if promoted {
            state.facts.ensure(key);
        }
        state.extracted(before, &[LazySym::StrongUndef(b"x")], &[Some(entry)]);
        assert!(state.facts.get(&missing).unwrap().member_reference.is_none());
        state.extracted(before, &[LazySym::WeakUndef(b"x")], &[None]);
        state.extracted(before, &[LazySym::StrongUndef(b"x")], &[None]);
        state.extracted(before, &[LazySym::Common(b"x")], &[None]);
        let observed = state.facts.get(&missing).unwrap();
        assert_eq!(observed.member_reference, Some(before));
        assert_eq!(observed.member_weak_reference, Some(before));
        assert_eq!(observed.member_definition, Some(before));
    }
    for external in [false, true] {
        let mut state = tracker(key, at, external);
        state.advance(lazy.order(), before);
        assert_eq!(state.next, 0);
        assert!(state.active.is_empty());
        // An actual selected member introduces demand before the opening.
        state.extracted(before, &[LazySym::StrongUndef(b"x")], &[Some(entry)]);
        let cause: &[u8] = b"script cause";
        state.note_cause(0, cause.as_ptr() as usize);
        let mut queued = QueueEntry::new::<false>(&lazy, entry);
        assert!(state.allows(lazy.order(), &queued, Some(cause)));
        assert_eq!(state.next, 0);
        queued.after_provider = true;
        assert!(!state.allows(lazy.order(), &queued, Some(cause)));
        assert_eq!(state.next, 1);
        state.advance(lazy.order(), at);
        assert_eq!(state.next, 1);
        if external {
            assert_eq!(state.finish(lazy.order()).unwrap(), [Name::from("x")]);
            assert!(state.suppressed.contains(&(cause.as_ptr() as usize)));
        } else {
            assert!(state.finish(lazy.order()).is_none());
            assert_eq!(state.active.get(&key), Some(&1));
        }
    }
}
#[test]
fn boundary_advancement_processes_ready_providers_once() {
    let order = ScanOrder::new::<LoadedFile<'_>>(&[]);
    let at = order.boundary(0, None);
    let key = Key::Missing(0);
    let mut state = tracker(key, at, false);
    state.facts.ensure(key).reference = Some(0);
    state.advance(&order, Visit::default());
    assert_eq!(state.next, 0);
    state.advance(&order, at);
    assert_eq!(state.next, 1);
    assert_eq!(state.active.get(&key), Some(&1));
    state.advance(&order, at);
    assert_eq!(state.next, 1);
}
#[test]
fn tracked_expression_seeds_observe_already_applied_regular_definitions() {
    use bald_resolve_lazy_table::{Definition, raise_definition_state};
    let context = NameHashContext::default();
    let keys = context.keys();
    let metadata = [GsymMeta { h: name_bytes_hash(b"x"), c: name_confirm(keys, b"x"), len: 1, flags: 0 }];
    let member = x_member(&metadata, 2);
    let files = [LoadedFile::Lazy(&member)];
    let lazy_metadata = [(&metadata[..], 1)];
    let table = bald_test_support_par::par(|par| build_lazy_table(par, keys, &files, &lazy_metadata));
    let entry = table.entry_by_name(keys, b"x").unwrap();
    let mut expression = tracker(Key::Table(entry.key()), table.order().read(0), true);
    expression.providers[0].expression = true;
    expression.providers[0].position = 0;
    expression.providers[0].scan_position = 0;
    assert_eq!(expression.seeds(keys, &table).len(), 1, "undefined expression read still requests its provider");
    for definition in [Definition::Weak, Definition::Common, Definition::Real] {
        bald_test_support_par::par(|par| table.reset_states(par));
        raise_definition_state(entry.state(&table), definition);
        assert!(expression.seeds(keys, &table).is_empty(), "an earlier regular definition settles an alias read");
        expression.providers[0].expression = false;
        assert_eq!(expression.seeds(keys, &table).len(), 1, "explicit EXTERN keeps its independent root policy");
        expression.providers[0].expression = true;
    }
}
#[test]
fn unresolved_or_later_operands_do_not_settle_a_positional_provide() {
    let order = ScanOrder::new::<LoadedFile<'_>>(&[]);
    let at = order.boundary(0, None);
    for definition in [None, Some(0), Some(1)] {
        let key = Key::Missing(0);
        let operand = Key::Missing(1);
        let mut state = tracker(key, at, false);
        state.facts.ensure(key).reference = Some(0);
        state.facts.ensure(operand).definition = definition;
        state.providers[0].operands.push(operand.into());
        state.advance(&order, at);
        assert_eq!(state.active.contains_key(&key), definition == Some(0));
    }
}
#[test]
fn grouped_default_becomes_visible_after_its_first_pass_members() {
    let order = ScanOrder::new::<LoadedFile<'_>>(&[]);
    let at = order.boundary(0, None);
    let key = Key::Missing(0);
    let operand = Key::Missing(1);
    let mut state = tracker(key, at, false);
    state.providers[0].group = true;
    state.providers[0].group_end = 3;
    state.providers[0].operands.push(operand.into());
    state.facts.ensure(key).reference = Some(0);
    state.facts.ensure(operand).definition = Some(2);
    state.advance(&order, at);
    assert_eq!(state.active.get(&key), Some(&3), "a rescan default must not retroactively close first-pass archives");
}
/// Quadratic work on this many names takes minutes.
#[test]
fn each_member_of_a_group_settles_the_providers_that_wait_for_it_alone() {
    const COUNT: usize = 50_000;
    let order = ScanOrder::new::<LoadedFile<'_>>(&[]);
    let mut state = State::default();
    let name = |kind: &str, index: usize| format!("{kind}{index}").into_bytes();
    let (first, second) = (Visit::default(), Visit::default().next_group_pass());
    for index in 0..COUNT {
        let (key, operand) = (Key::Missing(2 * index), Key::Missing(2 * index + 1));
        state.names.extend([(name("p", index), key), (name("c", index), operand)]);
        state.facts.ensure(key).reference = Some(0);
        state.facts.ensure(operand);
        state.settling.group(key, index);
        state.providers.push(Provider {
            operands: vec![operand.into()],
            group: true,
            group_end: 3,
            ..tracker(key, first, false).providers.remove(0)
        });
    }
    state.advance(&order, first);
    assert!(state.active.is_empty());
    for index in 0..COUNT / 2 {
        let member = name("c", index);
        state.extracted(first, &[LazySym::StrongDef(&member)], &[None]);
        state.advance(&order, first);
        assert_eq!(state.active.len(), index + 1);
    }
    assert!(state.active.values().all(|&position| position == 3), "the group's first pass is not over");
    for index in COUNT / 2..COUNT {
        state.advance(&order, second);
        assert_eq!(state.active.get(&Key::Missing(2 * (index - COUNT / 2))), Some(&1));
        let member = name("c", index);
        state.extracted(second, &[LazySym::StrongDef(&member)], &[None]);
        state.advance(&order, second);
    }
    assert_eq!(state.active.len(), COUNT);
}
#[test]
fn many_externs_are_each_undefined_once() {
    const COUNT: usize = 100_000;
    let order = ScanOrder::new::<LoadedFile<'_>>(&[]);
    let mut state = State::default();
    for index in 0..2 * COUNT {
        let key = Key::Missing(index % COUNT);
        state.facts.ensure(key);
        let external = Some(format!("name{}", index % COUNT).as_str().into());
        state.providers.push(Provider { external, ..tracker(key, Visit::default(), true).providers.remove(0) });
    }
    let expected: Vec<Name> = (0..COUNT).map(|index| format!("name{index}").as_str().into()).collect();
    assert!(state.finish(&order).unwrap() == expected);
}
#[test]
fn retained_definition_after_script_settles_only_a_later_archive_fallback() {
    let context = NameHashContext::default();
    let keys = context.keys();
    let metadata = [GsymMeta { h: name_bytes_hash(b"x"), c: name_confirm(keys, b"x"), len: 1, flags: 0 }];
    let member = x_member(&metadata, 3);
    let empty = MemberUnit {
        name: "empty.a()",
        archive_name_len: 7,
        symbols: bald_input_types::MemberSymbols::EMPTY,
        ..x_member(&[], 1)
    };
    let files = [LoadedFile::Lazy(&empty), LoadedFile::Lazy(&empty), LoadedFile::Lazy(&member)];
    let lazy = bald_test_support_par::par(|par| {
        build_lazy_table(par, keys, &files, &[(&[][..], 0), (&[][..], 0), (&metadata[..], 1)])
    });
    let entry = lazy.entry_by_name(keys, b"x").unwrap();
    let key = Key::Table(entry.key());
    let mut state = tracker(key, lazy.order().boundary(1, None), true);
    state.providers[0].expression = true;
    state.providers[0].scan_position = 1;
    for definition in [None, Some(1), Some(2), Some(3)] {
        state.facts.ensure(key).definition = definition;
        let roots = state.seeds(keys, &lazy);
        assert_eq!(
            roots.is_empty(),
            definition == Some(1),
            "only a retained definition before the archive settles its read"
        );
        state.providers[0].expression = false;
        assert_eq!(state.seeds(keys, &lazy).len(), 1, "EXTERN keeps its independent root policy");
        state.providers[0].expression = true;
    }
}

#[test]
fn a_library_is_asked_for_few_or_many_names_alike() {
    use bald_dynamic::{DsoRef, DsoRefKind, SharedObject};
    let storage = bald_input_storage::LinkStorage::new();
    let image = bald_test_support_elf_images::shared_image(0x12);
    let parse = |par: &_| SharedObject::parse(par, &storage, "l.so".into(), "l.so", &image, false).unwrap();
    let mut dso = bald_test_support_par::par(parse);
    dso.refs = [(&b"r"[..], DsoRefKind::Strong), (b"n", DsoRefKind::Needed)]
        .map(|(name, kind)| DsoRef { variant_cc: false, symbol_index: 0, versioned: false, name, kind, sym_type: 0 })
        .into();
    for others in [0, 31, 32, 33, 1000] {
        let mut names: FxHashMap<_, _> =
            (0..others).map(|at| (format!("p{at}").into_bytes(), Key::Missing(at))).collect();
        for (name, known) in [(&b"q"[..], false), (b"f1", true), (b"r", true), (b"n", true)] {
            names.insert(name.to_vec(), Key::Missing(others));
            assert_eq!(names_any(&dso, &names), known, "{others} names and {name:?}");
            names.remove(name);
        }
    }
}
