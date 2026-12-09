use bald_elf_absolute_assignments::absolute_assignments;
use bald_global_record::Definition;
use bald_input_storage::{ArenaAlloc, LinkStorage};
use bald_resolve_types::{NSHARDS, Shard, intern_extra};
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
        resolution.globals.at_mut(id.index()).set_def(Definition::LinkerDefined);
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
        let kinds = absolute_assignments(&script, &[], &resolution, lld);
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
            resolution.globals.at_mut(id.index()).set_def(Definition::LinkerDefined);
            id
        })
        .collect();
    let gnu = absolute_assignments(&script, &[], &resolution, false);
    assert_eq!(gnu.absolute, [ids[0], ids[2]]);
    assert_eq!(gnu.fixed, [ids[0]]);
    let lld = absolute_assignments(&script, &[], &resolution, true);
    assert!(!lld.absolute.contains(&ids[2]), "{:?}", lld.absolute);
}
