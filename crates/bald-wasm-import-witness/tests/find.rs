//! Witnesses of links with many imports, and with chains too long to record.
use bald_wasm_binary::binary::{blob, name, section, uint};
use bald_wasm_import_witness::find;
use bald_wasm_replace_state::{Target, Witness};
use std::collections::BTreeMap;

/// The witnesses of an object with `imports` undefined functions `i0`, `i1`
/// and so on, symbols numbered first, and a function for each list of symbols
/// it calls. The first function is exported.
fn witnesses(imports: usize, functions: &[Vec<usize>]) -> Option<Vec<Witness>> {
    let mut bytes = b"\0asm\x01\0\0\0".to_vec();
    section(&mut bytes, 1, &[1, 0x60, 0, 0]);
    let mut p = Vec::new();
    uint(&mut p, imports as u32);
    for i in 0..imports {
        name(&mut p, "env");
        name(&mut p, &format!("i{i}"));
        p.extend([0, 0]);
    }
    section(&mut bytes, 2, &p);
    p.clear();
    uint(&mut p, functions.len() as u32);
    p.resize(p.len() + functions.len(), 0);
    section(&mut bytes, 3, &p);
    p.clear();
    uint(&mut p, functions.len() as u32);
    let (mut relocs, mut count) = (Vec::new(), 0);
    for calls in functions {
        uint(&mut p, 2 + 6 * calls.len() as u32);
        p.push(0);
        for &callee in calls {
            p.push(0x10);
            relocs.push(0);
            uint(&mut relocs, p.len() as u32);
            uint(&mut relocs, callee as u32);
            count += 1;
            p.extend([0x80, 0x80, 0x80, 0x80, 0]);
        }
        p.push(0x0b);
    }
    section(&mut bytes, 10, &p);
    let mut symbols = Vec::new();
    uint(&mut symbols, (imports + functions.len()) as u32);
    for i in 0..imports + functions.len() {
        symbols.extend([0, if i < imports { 0x10 } else { 0 }]);
        uint(&mut symbols, i as u32);
        if i >= imports {
            name(&mut symbols, &format!("f{}", i - imports));
        }
    }
    p.clear();
    name(&mut p, "linking");
    p.extend([2, 8]);
    blob(&mut p, &symbols);
    section(&mut bytes, 0, &p);
    p.clear();
    name(&mut p, "reloc.CODE");
    p.push(3);
    uint(&mut p, count);
    p.extend(relocs);
    section(&mut bytes, 0, &p);
    let object = bald_wasm_parse::parse::parse("a.o".into(), &bytes).unwrap();
    let exports = BTreeMap::from([("f0".to_owned(), (0, imports))]);
    let names: Vec<_> = (0..imports).map(|i| format!("i{i}")).collect();
    let mut imported = names.iter().map(|name| ("env", name.as_str()));
    find(&[object], &[true], &|r| r, (&exports, &[]), &|_, _| true, &mut imported)
}

#[test]
fn each_of_many_imports_has_its_own_witness() {
    let imports = 100_000;
    let found = witnesses(imports, &[(0..imports).collect()]).unwrap();
    assert_eq!(found.len(), imports);
    for (i, w) in found.iter().enumerate() {
        assert_eq!(w.target, Target::Import { module: "env".into(), name: format!("i{i}") });
        assert_eq!((w.nodes.len(), w.nodes[0].name.as_str()), (1, "f0"));
        assert_eq!(w.import, format!("i{i}"));
    }
}

/// `f0` calls `f1`, which calls `f2`, and so on, and each calls its import.
fn chain(length: usize) -> Option<Vec<Witness>> {
    let calls = |i| if i + 1 < length { vec![i, length + i + 1] } else { vec![i] };
    witnesses(length, &(0..length).map(calls).collect::<Vec<_>>())
}

#[test]
fn chains_too_long_to_record_have_none() {
    let found = chain(100).unwrap();
    assert_eq!(found.len(), 100);
    assert!(found.iter().enumerate().all(|(i, w)| w.nodes.len() == i + 1));
    assert!(chain(50_000).is_none());
}
