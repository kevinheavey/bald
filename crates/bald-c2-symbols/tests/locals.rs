use bald_c2_symbols::Symbols;
use std::rc::Rc;

fn resolve(emitted: &[u32], anchors: &[(u32, u32)], repeated: bool) -> Vec<u32> {
    let mut symbols = Symbols::default();
    for i in 1..=3 {
        symbols.module(std::ptr::without_provenance(i)).unwrap();
        if i != 2 || repeated {
            symbols.local_name(Rc::from(&b"inside"[..]));
        }
    }
    let mut map = symbols.resolve(&Default::default(), false).owners;
    let code = anchors.iter().flat_map(|&(m, s)| [m, 0, s]).flat_map(u32::to_le_bytes).collect::<Vec<_>>();
    map.collect(6, &code, &[]).unwrap();
    for &i in emitted {
        map.comdat(i, true, b"inside");
        map.function(i, true, b"inside");
    }
    map.finish().as_chunks::<4>().0.iter().map(|v| u32::from_le_bytes(*v)).collect()
}

#[test]
fn complete_compiler_local_names_cross_boundaries_without_relying_on_symbol_order() {
    assert_eq!(resolve(&[5, 2], &[(2, 3)], false), [3, 0, 1, 2, 0, 3, 0]);
    assert_eq!(resolve(&[6, 1, 4], &[(2, 3)], true), [3, 1, 0, 2, 2, 0, 3]);
    for emitted in [&[5][..], &[5, 5], &[5, 6], &[1, 2, 5]] {
        assert_eq!(resolve(emitted, &[(2, 3)], false), [3, 0, 0, 2, 0, 0, 0]);
    }
    assert_eq!(resolve(&[2, 5], &[(3, 1), (1, 6)], false), [3, 3, 0, 0, 0, 0, 1]);
    assert_eq!(resolve(&[2, 5], &[(2, 2)], false), [3, 0, 2, 0, 0, 0, 0]);
}

#[test]
fn instrumentation_uses_named_code_when_c2_supplies_no_pairs() {
    for known in [true, false] {
        let mut symbols = Symbols::default();
        for (i, name) in [(1, b"left".as_slice()), (2, b"right")] {
            symbols.module(std::ptr::without_provenance(i)).unwrap();
            symbols.local_name(Rc::from(&b"inside"[..]));
            symbols.define(Rc::from(name), std::ptr::without_provenance(i + 2), false, 2).unwrap();
        }
        let mut map = symbols.resolve(&Default::default(), false).owners;
        map.collect(4, &[], &[]).unwrap();
        if known {
            for (section, name) in [(1, b"left".as_slice()), (4, b"right")] {
                map.comdat(section, false, name);
                map.function(section, false, name);
            }
        }
        for section in [3, 2] {
            map.comdat(section, true, b"inside");
            map.function(section, true, b"inside");
        }
        let sections = map.finish();
        let owners: Vec<_> = sections.as_chunks::<4>().0.iter().map(|v| u32::from_le_bytes(*v)).collect();
        assert_eq!(owners, if known { [2, 1, 1, 2, 2] } else { [2, 0, 0, 0, 0] });
    }
}
