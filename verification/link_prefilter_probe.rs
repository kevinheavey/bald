//! Run the production ELF entry point and query its own saved cache.
//! A different executable cannot open those cache generations.
use bald_elf_replace_copies::entry::Pinned;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_state::State;
use bald_fast_relink_plan::ForeignChanges;
use bald_input_load::InputContext;
use bald_input_storage::LinkStorage;
use rustc_hash::FxHashSet;
use std::path::Path;

#[global_allocator]
static GLOBAL: bald_bumpalloc::Bump = bald_bumpalloc::Bump;

fn pins() {
    let pin = |address, shared| Pinned {
        address,
        room: 32,
        function: false,
        size: 16,
        weak: false,
        visibility: None,
        shared,
    };
    for old in [None, Some(pin(10, false)), Some(pin(10, true))] {
        for alias in [None, Some(pin(20, false)), Some(pin(20, true))] {
            for goes in [false, true] {
                for fresh in [false, true] {
                    let e = Pinned::publish(old.as_ref(), || alias.as_ref(), goes, fresh, (30, 64));
                    let (at, room) = e.retired.unwrap_or_default();
                    println!("{} {at} {room}", e.address);
                }
            }
        }
    }
}

fn main() {
    bald_par::Par::enter(|par| {
        if std::env::args().nth(1).as_deref() == Some("--query-pins") {
            return pins();
        }
        if std::env::args().nth(1).as_deref() != Some("--query-shelf") {
            bald_native_process::main_with_version::<false>(par, "1.0.0", bald_elf_frontend::link, None);
            return;
        }
        let mut args = std::env::args().skip(2);
        let names: FxHashSet<Vec<u8>> = args
            .by_ref()
            .take_while(|arg| arg != "--")
            .map(|s| s.split('.').map(|b| b.parse().unwrap()).collect())
            .collect();
        let order = args.enumerate().map(|(i, path)| (path, i)).collect();
        let storage = LinkStorage::new();
        let loaded = bald_input_cache_format::load(&storage, Path::new("cache")).unwrap();
        let changes = ForeignChanges::new(Default::default(), vec![]);
        let path = Path::new("replace");
        let state = if path.metadata().unwrap().len() == 0 {
            assert_eq!(loaded.elf_state, None);
            None
        } else {
            State::read_for_image(path, &loaded.generation, loaded.out_size, loaded.elf_state).unwrap()
        };
        let context = InputContext::new(&storage, Default::default(), false, false, None).with_lld(true);
        let keys = storage.name_hash().keys();
        let shelf = Shelf::new(&loaded, &changes, state.as_ref(), keys, &context, 62, &order);
        let wanted: FxHashSet<_> = names.iter().map(|n| bald_input_name::name_key(keys, n)).collect();
        for (key, entry) in loaded.index.iter() {
            let key = std::str::from_utf8(key).unwrap();
            assert_eq!(bald_elf_replace_old::stable(key), key);
            let placed = state.as_ref().is_some_and(|s| s.objects.iter().any(|o| o.key == key));
            let hit = entry.meta().iter().any(|m| wanted.contains(&(m.len, m.h, m.c)));
            println!("entry {key} {} {} {}", u8::from(entry.meta().is_empty()), u8::from(hit), u8::from(placed));
        }
        let tables = shelf.holding(par, &names);
        let users = tables.users(par, &names).unwrap();
        for table in tables.tables() {
            if let Some(key) = &table.member.recorded {
                println!("table {key}");
            }
        }
        for (key, _) in &users {
            println!("user {key}");
        }
        assert_eq!(users, shelf.tables(par).users(par, &names).unwrap());
    });
}
