//! Compare the state record, symbol table and two possible final placements.
use bald_elf_replace_copies::{Incumbent, names_of};
use bald_elf_replace_elf::TlsCalls;
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_plan_definitions::{definitions_of, keep_jumps};
use bald_elf_replace_state::State;
use rustc_hash::{FxHashMap, FxHashSet};

fn main() {
    let bytes = std::fs::read("prog").unwrap();
    let input = std::fs::read("body.o").unwrap();
    let state = State::decode(&std::fs::read("cache.elf-replace").unwrap()).unwrap();
    let mut image = Image::parse(&bytes, TlsCalls::Relax).unwrap();
    let name = b"candidate".as_slice();
    let names = state.objects.iter().flat_map(|o| &o.names);
    let mut matches = names.clone().filter(|r| r.name == name);
    let record = matches.next().unwrap();
    assert!(matches.next().is_none());
    image.pinned = names
        .filter(|r| r.address.0 != r.body.0)
        .map(|r| (r.name.clone(), (r.address.0, r.body.0)))
        .collect();
    let (entry, dest) = image.pinned[name];
    assert_eq!((record.address.0, record.body.0), (entry, dest));
    bald_test_support_par::par(|par| {
        let object = Object::parse(par, &input).unwrap();
        let names = names_of(std::iter::once(&object));
        let globals = image
            .globals(par, &names)
            .into_iter()
            .map(|(n, s)| (n, s.unwrap()))
            .collect::<FxHashMap<_, _>>();
        assert_eq!(globals[name].value, entry);
        let symbol = object.symbols[(0..object.symbols.len())
            .find(|&i| object.symbol_name(i) == name)
            .unwrap()];
        assert_eq!(symbol.value, 0);
        let section = symbol.shndx as usize;
        let present = FxHashMap::from_iter([(section, dest)]);
        let mut claimed = FxHashSet::default();
        let result = definitions_of(
            par,
            (&object, Some(&present)),
            &vec![false; object.elf.sections.len()],
            &FxHashMap::default(),
            &|_| Incumbent::Absent,
            &mut claimed,
            (&globals, &FxHashMap::default(), &image.pinned),
            (&|_| false, (&image, &|_| None)),
        )
        .unwrap_or_else(|_| panic!("planner refused"));
        assert!(claimed.contains(name));
        assert_eq!(result.defined[name].section, section);
        assert_eq!(result.defined[name].value, 0);
        for at in [Some(dest), Some(dest + 1), None] {
            let mut address = vec![None; object.elf.sections.len()];
            address[section] = at;
            let mut thunks = Vec::new();
            for _ in 0..2 {
                keep_jumps(
                    &present,
                    &result.defined,
                    &address,
                    &image.pinned,
                    &mut thunks,
                );
                if at == Some(dest) {
                    assert_eq!(thunks, [(entry, dest)]);
                } else {
                    assert!(thunks.is_empty());
                }
            }
        }
        println!("{entry} {dest} {section}");
    });
}
