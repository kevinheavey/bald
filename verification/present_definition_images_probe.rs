//! Read both objects against one image to exercise a fresh query and a cached one.
use bald_elf_replace_copies::{Incumbent, names_of};
use bald_elf_replace_elf::TlsCalls;
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_plan_definitions::definitions_of;
use rustc_hash::{FxHashMap, FxHashSet};

fn main() {
    let bytes = std::fs::read("prog").unwrap();
    let image = Image::parse(&bytes, TlsCalls::Relax).unwrap();
    bald_test_support_par::par(|par| {
        let anchor = b"anchor".as_slice();
        let candidate = b"candidate".as_slice();
        for path in ["pair0.o", "pair1.o"] {
            let data = std::fs::read(path).unwrap();
            let object = Object::parse(par, &data).unwrap();
            let names = names_of(std::iter::once(&object));
            let globals =
                image.globals(par, &names).into_iter().map(|(n, s)| (n, s.unwrap())).collect::<FxHashMap<_, _>>();
            let symbol = |name: &[u8]| {
                object.symbols[(0..object.symbols.len()).find(|&i| object.symbol_name(i) == name).unwrap()]
            };
            let first = symbol(anchor);
            assert_eq!(first.value, 0);
            assert_eq!(first.shndx, symbol(candidate).shndx);
            let section = first.shndx as usize;
            let base = globals[anchor].value;
            let present = FxHashMap::from_iter([(section, base)]);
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
            for name in [anchor, candidate] {
                let supplied = result.defined.get(name);
                assert_eq!(claimed.contains(name), supplied.is_some());
                if let Some(p) = supplied {
                    assert_eq!(p.section, section);
                    assert_eq!(p.value, symbol(name).value);
                }
                println!("{} {} {} {}", globals[name].value, section, symbol(name).value, supplied.is_some());
            }
        }
    });
}
