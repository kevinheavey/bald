use bald_input_storage::{ArenaAlloc, LinkStorage};
use bald_input_types::{FileId, InputSymbolId, SymbolId};
use bald_resolve_types::{
    Definition, NSHARDS, RANK_STRONG, RANK_WEAK, Shard, StrongReference, intern_extra, lookup_gidx,
};

#[test]
fn strong_ir_binding_survives_codegen_weakening_without_promoting_the_definition() {
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let mut shards = bald_resolve_types::NameIndex::new(
        (0..NSHARDS).map(|_| Shard::with_capacity_in(0, ArenaAlloc::new(&storage))).collect(),
        None,
    );
    let mut globals = Vec::new();
    let original = intern_extra(&mut shards, &mut globals, keys, b"foo");
    let file = FileId::from_u32(0);
    globals[original.index()].rank = RANK_WEAK;
    globals[original.index()].def = Definition::Section(InputSymbolId::new(file, SymbolId::from_u32(1)));
    super::intern(&storage, keys, &mut shards, &mut globals, &["foo".to_owned()], &[b"foo".to_vec()], |_| None);
    let wrapper = lookup_gidx(&shards, keys, b"__wrap_foo").unwrap();
    assert_eq!(globals[wrapper.index()].strong_reference(), Some(StrongReference::File(file)));
    assert_eq!(globals[original.index()].rank, RANK_WEAK);
    assert!(globals[original.index()].strong_reference().is_none());
}

#[test]
fn weak_binding_and_independent_wrapper_demands_survive_interning() {
    let file = FileId::from_usize_unchecked(0);
    for rank in [RANK_WEAK, RANK_STRONG] {
        for section in [false, true] {
            for original_demand in [None, Some(StrongReference::File(file)), Some(StrongReference::Forced)] {
                for direct in [None, Some(StrongReference::File(file)), Some(StrongReference::Forced)] {
                    let storage = LinkStorage::new();
                    let keys = storage.name_hash().keys();
                    let mut shards = bald_resolve_types::NameIndex::new(
                        (0..NSHARDS).map(|_| Shard::with_capacity_in(0, ArenaAlloc::new(&storage))).collect(),
                        None,
                    );
                    let mut globals = Vec::new();
                    let original = intern_extra(&mut shards, &mut globals, keys, b"foo");
                    let wrapper = intern_extra(&mut shards, &mut globals, keys, b"__wrap_foo");
                    globals[original.index()].rank = rank;
                    globals[original.index()].set_strong_ref(original_demand);
                    globals[original.index()].def = if section {
                        Definition::Section(InputSymbolId::new(file, SymbolId::from_u32(1)))
                    } else {
                        Definition::Absolute { value: 1, size: 0, sym_type: 0, version_name: false }
                    };
                    globals[wrapper.index()].set_strong_ref(direct);
                    super::intern(&storage, keys, &mut shards, &mut globals, &["foo".to_owned()], &[], |_| None);
                    assert_eq!(lookup_gidx(&shards, keys, b"__wrap_foo"), Some(wrapper));
                    let transferred = if rank == RANK_WEAK {
                        None
                    } else if section {
                        original_demand.or(Some(StrongReference::File(file)))
                    } else {
                        original_demand
                    };
                    assert_eq!(globals[wrapper.index()].strong_ref(), direct.or(transferred));
                }
            }
        }
    }
}

#[test]
fn forcing_a_real_alias_promotes_the_original_after_capturing_wrapper_binding() {
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let mut shards = bald_resolve_types::NameIndex::new(
        (0..NSHARDS).map(|_| Shard::with_capacity_in(0, ArenaAlloc::new(&storage))).collect(),
        None,
    );
    let mut globals = Vec::new();
    let original = intern_extra(&mut shards, &mut globals, keys, b"foo");
    globals[original.index()].rank = RANK_WEAK;
    globals[original.index()].def = Definition::Section(InputSymbolId::new(FileId::from_u32(0), SymbolId::from_u32(1)));
    super::intern(&storage, keys, &mut shards, &mut globals, &["foo".to_owned()], &[], |_| None);
    let wrapper = lookup_gidx(&shards, keys, b"__wrap_foo").unwrap();
    assert!(globals[wrapper.index()].strong_reference().is_none());
    assert!(super::roots::real(&shards, keys, &mut globals, &[], &["foo".into()], &["foo".to_owned()]).is_none());
    assert_eq!(globals[original.index()].rank, RANK_WEAK);
    let roots =
        super::roots::real(&shards, keys, &mut globals, &[], &["__real_foo".into()], &["foo".to_owned()]).unwrap();
    assert_eq!(roots[0].as_bytes(), b"foo");
    assert_eq!(globals[original.index()].rank, RANK_STRONG);
    assert!(globals[wrapper.index()].strong_reference().is_none());
}

#[test]
fn an_unreferenced_strong_common_makes_its_wrapper_strong() {
    let file = FileId::from_u32(0);
    for (owner, demand, expected) in [
        (Some(file), None, Some(StrongReference::File(file))),
        (None, None, None),
        (None, Some(StrongReference::Forced), Some(StrongReference::Forced)),
    ] {
        let storage = LinkStorage::new();
        let keys = storage.name_hash().keys();
        let mut shards = bald_resolve_types::NameIndex::new(
            (0..NSHARDS).map(|_| Shard::with_capacity_in(0, ArenaAlloc::new(&storage))).collect(),
            None,
        );
        let mut globals = Vec::new();
        let original = intern_extra(&mut shards, &mut globals, keys, b"foo");
        globals[original.index()].def = Definition::Common { size: 8, align: 8 };
        globals[original.index()].set_strong_ref(demand);
        super::intern(&storage, keys, &mut shards, &mut globals, &["foo".to_owned()], &[], |global| {
            assert_eq!(global, original);
            owner
        });
        let wrapper = lookup_gidx(&shards, keys, b"__wrap_foo").unwrap();
        assert_eq!(globals[wrapper.index()].strong_ref(), expected);
    }
}

/// Each root asks about its own name: a name among the roots is one that
/// nothing resolved, as without inputs nothing refers to it.
#[test]
fn many_unresolved_real_roots_keep_their_order_and_spelling() {
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let shards = bald_resolve_types::NameIndex::new(
        (0..NSHARDS).map(|_| Shard::with_capacity_in(0, ArenaAlloc::new(&storage))).collect(),
        None,
    );
    let wrap = ["a", "b", "c"].map(str::to_owned);
    let roots = ["__real_a", "x", "b", "__real_b", "__real_d", "__real_a"].map(Into::into);
    let found = super::roots::real(&shards, keys, &mut [], &[], &roots, &wrap).unwrap();
    let found: Vec<_> = found.iter().map(|name| name.as_bytes()).collect();
    assert_eq!(found, [b"__real_a".as_slice(), b"x", b"b", b"b", b"__real_d", b"__real_a"]);
    assert!(super::roots::real(&shards, keys, &mut [], &[], &roots, &[]).is_none());
    assert!(super::roots::real(&shards, keys, &mut [], &[], &roots[1..3], &wrap).is_none());
}
