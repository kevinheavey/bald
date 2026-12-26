//! Compare the present branch of definitions_of with PresentDefinitions.lean.
use bald_elf_replace_copies::Incumbent;
use bald_elf_replace_elf::{Symbol, TlsCalls};
use bald_elf_replace_image::Image;
use bald_elf_replace_object::{Object, empty};
use bald_elf_replace_plan_definitions::definitions_of;
use bald_elf_types::{STB_WEAK, STT_FUNC};
use bald_par::Par;
use rustc_hash::{FxHashMap, FxHashSet};

#[test]
#[expect(clippy::disallowed_methods, reason = "test entry point for definitions_of")]
fn present_definitions() {
    Par::enter(|par| {
        let mut object = Object::parse(par, empty()).unwrap();
        let image = Image::parse(empty(), TlsCalls::Relax).unwrap();
        // Use the existing section-name strings as symbol names. Two weak copies
        // of the same name at offsets 4 and 8 compete in table order.
        object.elf.sections[1].link = 3;
        let first = Symbol { name: 1, info: STB_WEAK << 4 | STT_FUNC, shndx: 2, value: 4, ..Symbol::default() };
        object.symbols = vec![first, Symbol { value: 8, ..first }];
        let name = object.symbol_name(0);
        assert_eq!(name, b".symtab");
        for base in [100, u64::MAX - 3] {
            let present = FxHashMap::from_iter([(2, base)]);
            for global in [None, Some(104), Some(108), Some(200), Some(0)] {
                let globals = FxHashMap::from_iter(global.map(|value| (name.to_vec(), Symbol { value, ..first })));
                for jump in [None, Some((200, 104)), Some((200, 108)), Some((201, 104)), Some((200, 105))] {
                    let mut jumps = FxHashMap::from_iter(jump.map(|pair| (name.to_vec(), pair)));
                    jumps.insert(b"other".to_vec(), (200, 104));
                    for prior in [false, true] {
                        let mut claimed = FxHashSet::from_iter(prior.then_some(name));
                        let result = definitions_of(
                            par,
                            (&object, Some(&present)),
                            &[false; 4],
                            &FxHashMap::default(),
                            &|_| Incumbent::Absent,
                            &mut claimed,
                            (&globals, &FxHashMap::default(), &jumps),
                            (&|_| false, (&image, &|_| None)),
                        )
                        .unwrap_or_else(|_| panic!("present definitions refused"));
                        let value = result.defined.get(name).map_or(0, |p| {
                            assert_eq!(p.section, 2);
                            p.value
                        });
                        assert_eq!(claimed.contains(name), prior || value != 0);
                        if global.is_none() || prior || (global == Some(200) && jump.is_none()) {
                            assert_eq!(value, 0);
                        }
                        if !prior && base == 100 && global == Some(108) && jump.is_none() {
                            assert_eq!(value, 8);
                        }
                        println!("present {base} {global:?} {jump:?} {prior} {value} {}", claimed.contains(name));
                    }
                }
            }
        }
    });
}
