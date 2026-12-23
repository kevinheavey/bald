use bald_elf_absolute_assignments::absolute_assignments;
use bald_input_storage::{ArenaAlloc, LinkStorage};
use bald_resolve_types::{Definition, NSHARDS, Shard, intern_extra};
use bald_script_expr::{Assign, AssignId, Expr};
use bald_script_sections::{Command, Sections};
use bald_test_support_resolution::empty_resolution;

#[test]
fn probes_cache_final_values_and_leave_unseeded_cycles_unknown() {
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let mut resolution = empty_resolution(keys, Vec::new());
    resolution.shards = bald_resolve_types::NameIndex::new(
        (0..NSHARDS).map(|_| Shard::new_in(ArenaAlloc::new(&storage))).collect(),
        None,
    );
    let mut script = Sections::default();
    let mut ids = Vec::new();
    for (name, expr) in [
        ("forward", Expr::Sym("constant".into())),
        ("a", Expr::Sym("b".into())),
        ("b", Expr::Sym("a".into())),
        ("missing1", Expr::Sym("absent".into())),
        ("missing2", Expr::Sym("absent".into())),
        ("constant", Expr::Num(42)),
    ] {
        let id = intern_extra(&mut resolution.shards, &mut resolution.globals, keys, name.as_bytes());
        resolution.globals[id.index()].def = Definition::LinkerDefined;
        script.edit_commands(|commands| {
            commands.push(Command::Assign(Assign {
                expr,
                id: AssignId::from_u32(ids.len() as u32),
                name: name.into(),
                wrapped_name: None,
                overlay_boundary: false,
                provide: false,
                hidden: false,
            }))
        });
        ids.push(id);
    }
    for lld in [false, true] {
        let kinds = absolute_assignments(&script, &[], &resolution, &[], lld);
        assert_eq!(kinds.absolute, [ids[0], ids[5]]);
        assert_eq!(kinds.fixed, kinds.absolute);
    }
}

/// GNU ld PR 32867: inside a section a location symbol (`loc = .` between
/// sections) is an address, as layout reads it, so `r = loc + 4` there is
/// absolute and moves with the image; `s = lit + 4` stays in its section.
/// LLD keeps `r` in the section.
#[test]
fn location_symbols_are_addresses_inside_sections() {
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let mut resolution = empty_resolution(keys, Vec::new());
    resolution.shards = bald_resolve_types::NameIndex::new(
        (0..NSHARDS).map(|_| Shard::new_in(ArenaAlloc::new(&storage))).collect(),
        None,
    );
    let source = "lit = 16;\nSECTIONS {\n .a : { *(.a) }\n loc = .;\n .b : { *(.b) r = loc + 4; s = lit + 4; }\n}\n";
    let script = bald_script_parse::parse(source).unwrap().sections.unwrap();
    let ids: Vec<_> = ["lit", "loc", "r", "s"]
        .iter()
        .map(|name| {
            let id = intern_extra(&mut resolution.shards, &mut resolution.globals, keys, name.as_bytes());
            resolution.globals[id.index()].def = Definition::LinkerDefined;
            id
        })
        .collect();
    let gnu = absolute_assignments(&script, &[], &resolution, &[], false);
    assert_eq!(gnu.absolute, [ids[0], ids[2]]);
    assert_eq!(gnu.fixed, [ids[0]]);
    let lld = absolute_assignments(&script, &[], &resolution, &[], true);
    assert!(!lld.absolute.contains(&ids[2]), "{:?}", lld.absolute);
}

#[test]
fn provide_identity_and_section_rejection_are_separate_decisions() {
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let mut resolution = empty_resolution(keys, Vec::new());
    resolution.shards = bald_resolve_types::NameIndex::new(
        (0..NSHARDS).map(|_| Shard::new_in(ArenaAlloc::new(&storage))).collect(),
        None,
    );
    let mut define = |name| {
        let id = intern_extra(&mut resolution.shards, &mut resolution.globals, keys, name);
        resolution.globals[id.index()].def = Definition::LinkerDefined;
        id
    };
    let kept = define(b"kept".as_slice());
    let dropped = define(b"dropped");
    let script = bald_script_parse::parse(
        "SECTIONS {
             PROVIDE(kept = 1);
             .drop : ONLY_IF_RW { *(.rodata) PROVIDE(kept = .); PROVIDE(dropped = 3); }
             PROVIDE(dropped = 4);
             PROVIDE(unreferenced = 5);
         }",
    )
    .unwrap()
    .sections
    .unwrap()
    .freeze();
    script.decide_constraints(&[(false, vec![1])]);
    assert!(script.dropped(1));
    let ids: Vec<_> = script.symbol_assignments().map(|a| a.id).collect();
    let active = bald_script_type_choices::active_provides(&script, &resolution);
    assert_eq!(active, [ids[0], ids[2]].into_iter().collect());
    for lld in [false, true] {
        let kinds = absolute_assignments(&script, &[], &resolution, &[], lld);
        assert_eq!(kinds.fixed, [kept]);
        assert!(!kinds.absolute.contains(&dropped));
    }
}

/// Only the script names `_end` and `__executable_start`, so resolution holds
/// no symbol for them. They still move with the image; their distance is a
/// number.
#[test]
fn linker_made_operands_that_only_a_script_names_move() {
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let mut resolution = empty_resolution(keys, Vec::new());
    resolution.shards = bald_resolve_types::NameIndex::new(
        (0..NSHARDS).map(|_| Shard::new_in(ArenaAlloc::new(&storage))).collect(),
        None,
    );
    let source = "size = _end - __executable_start; end = _end; bytes = .sizeof.data;";
    let script = bald_script_parse::parse(source).unwrap().sections.unwrap();
    let ids: Vec<_> = ["size", "end", "bytes"]
        .iter()
        .map(|name| {
            let id = intern_extra(&mut resolution.shards, &mut resolution.globals, keys, name.as_bytes());
            resolution.globals[id.index()].def = Definition::LinkerDefined;
            id
        })
        .collect();
    for lld in [false, true] {
        let kinds = absolute_assignments(&script, &[], &resolution, &[], lld);
        assert_eq!(kinds.fixed, [ids[0], ids[2]]);
        assert!(!kinds.absolute.contains(&ids[1]));
    }
}
