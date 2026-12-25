use bald_binary_read::endian::{ByteOrder, Le};
use bald_macho_core::DylibUse;
use bald_macho_ids::DylibOrdinal;
use bald_macho_input::parse_bytes;
use bald_macho_name_map::NameSet;
use bald_macho_names::{NameTable, ObjectNamesBuilder};
use bald_macho_symbol_plan::import_facts;
use bald_macho_types::{CPU_TYPE_ARM64, MH_MAGIC_64, MH_OBJECT, N_EXT, N_UNDF, N_WEAK_REF, Nlist64};

#[test]
fn tracked_and_untracked_facts_preserve_strength_across_remapped_names() {
    let mut header = [0u8; 32];
    Le::put_at::<u32>(&mut header, 0, MH_MAGIC_64);
    Le::put_at(&mut header, 4, CPU_TYPE_ARM64);
    Le::put_at::<u32>(&mut header, 12, MH_OBJECT);
    let mut names = NameTable::default();
    let [optional, promoted, required, forced] =
        [b"_optional".as_slice(), b"_promoted", b"_required", b"_forced"].map(|name| names.intern_unchecked(name));
    let mut objects = Vec::new();
    let mut object_names = ObjectNamesBuilder::default();
    for bindings in
        [vec![(optional, true), (promoted, true), (forced, false)], vec![(promoted, false), (required, false)]]
    {
        let mut object = parse_bytes("references.o".into(), &header).unwrap();
        let mut row = object_names.start_object();
        for (name, weak) in bindings {
            row.push(name);
            object.symbols.push(Nlist64 {
                n_strx: 0,
                n_type: N_UNDF | N_EXT,
                n_sect: 0,
                n_desc: if weak { N_WEAK_REF } else { 0 },
                n_value: 0,
            });
        }
        objects.push(object);
    }
    let mut object_names = object_names.finish();
    let ordinals = [
        (optional, DylibOrdinal::from_raw(1)),
        (promoted, DylibOrdinal::from_raw(1)),
        (required, DylibOrdinal::from_raw(1)),
        (forced, DylibOrdinal::from_raw(2)),
    ]
    .into_iter()
    .collect();
    let uses = [DylibUse::default(), DylibUse { weak: true, ..DylibUse::default() }];
    let expected: NameSet = [optional, forced].into_iter().collect();
    for tracked in [false, true] {
        let facts = bald_test_support_par::par(|par| {
            import_facts(par, &objects, &uses, &ordinals, &object_names, tracked.then_some(&names))
        });
        assert_eq!(facts.weak_imports, expected);
        if tracked {
            assert_eq!(facts.resolved_imports, [optional, promoted, required, forced]);
            assert!(facts.resolved_imports.contains(&required));
        } else {
            // Those to the dylib `_optional` may let load weakly, not `_forced`'s.
            assert_eq!(facts.resolved_imports, [promoted, required, optional]);
        }
    }
    // Alias remapping recomputes strength through the original weak-only
    // path. It must not create an unfiltered replacement history vector.
    object_names.remap(|name| if name == optional { required } else { name });
    let facts = bald_test_support_par::par(|par| import_facts(par, &objects, &uses, &ordinals, &object_names, None));
    assert_eq!(facts.weak_imports, [forced].into_iter().collect());
    assert_eq!(facts.resolved_imports.capacity(), 0);
}
