use bald_dso_selection_policy::regular_demand;
use bald_input_storage::{ArenaAlloc, LinkStorage};
use bald_input_types::FileId;
use bald_resolve_types::{NSHARDS, NameIndex, Resolution, Shard, StrongReference, intern_extra};
use bald_test_support_elf_images::object_bytes;
use bald_test_support_resolution::empty_resolution;

/// The scan of every symbol that one lookup per root replaces.
fn scanned(name: &[u8], files: &[bald_input_types::FileRef<'_>], resolution: &Resolution<'_>) -> bool {
    files.iter().enumerate().any(|(fi, o)| {
        o.symbols[o.first_global..].iter().enumerate().any(|(si, s)| {
            s.is_undef()
                && s.binding() != bald_elf_types::STB_WEAK
                && resolution.globals[resolution.file_globals[fi][si].index()].name() == name
        })
    })
}

#[test]
fn a_forced_root_is_demanded_only_by_a_strong_reference_of_some_file() {
    let storage = LinkStorage::new();
    let keys = storage.name_hash().keys();
    let mut images = [
        object_bytes(&[(b"defined", false), (b"weak", true), (b"first", true)]),
        object_bytes(&[(b"both", true), (b"first", true), (b"other", true)]),
        object_bytes(&[(b"both", true), (b"defined", false), (b"last", true)]),
    ];
    // `weak`, the second global of the first object.
    images[0][392 + 2 * 24 + 4] = 0x20;
    let objects = bald_test_support_par::par(|par| {
        images.each_ref().map(|image| bald_input_parse::parse_object(par, &storage, "o", image).unwrap())
    });
    let files: Vec<bald_input_types::FileRef<'_>> = objects.iter().map(|object| &**object).collect();
    let mut resolution = Resolution {
        shards: NameIndex::new((0..NSHARDS).map(|_| Shard::new_in(ArenaAlloc::new(&storage))).collect(), None),
        ..empty_resolution(keys, Vec::new())
    };
    let mut ids: Vec<Vec<_>> = Vec::new();
    for file in &files {
        let names = file.symbols[file.first_global..].iter().map(|symbol| file.sym_name(symbol));
        ids.push(names.map(|n| intern_extra(&mut resolution.shards, &mut resolution.globals, keys, n)).collect());
    }
    intern_extra(&mut resolution.shards, &mut resolution.globals, keys, b"absent");
    resolution.file_globals = ids.iter_mut().map(Vec::as_mut_slice).collect();
    for global in &mut resolution.globals {
        let other = global.name() == b"other";
        global.set_strong_ref(Some(if other {
            StrongReference::File(FileId::from_u32(1))
        } else {
            StrongReference::Forced
        }));
    }
    let mut forced = None;
    let mut demanded = Vec::new();
    for global in &resolution.globals {
        let demand = regular_demand(global, &files, &resolution, &mut forced);
        assert_eq!(demand, scanned(global.name(), &files, &resolution), "{}", global.name().escape_ascii());
        if demand {
            demanded.push(global.name());
        }
    }
    assert_eq!(demanded, [&b"first"[..], b"both", b"other", b"last"]);
}
