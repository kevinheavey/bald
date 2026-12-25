mod support;

use bald_llvm_wasm_metadata::wasm_metadata::COMDAT;
use bald_wasm_archive_lto::stubs::comdat_order;
use bald_wasm_lto::lto::Lto;
use bald_wasm_object::object::{Import, Object, Symbol};
use bald_wasm_options::Options;
use bald_wasm_replay_variants::imports::defined_before_constraints;
use hashbrown::HashMap;
use support::input;

#[test]
fn a_later_comdat_does_not_override_an_earlier_non_comdat_weak_definition() {
    let opts = Options::default();
    let mut lto = Lto::new();
    for (name, flags) in [("weak.bc", 0x300), ("inline.bc", 0x300 | COMDAT)] {
        lto.add_metadata(name, b"", input(flags), &opts).unwrap();
    }
    let mut first = HashMap::from([("hook".to_owned(), Some(0))]);
    comdat_order(&lto, &[0, 1], &mut first);
    assert_eq!(first["hook"], Some(0));
    comdat_order(&lto, &[1, 0], &mut first);
    assert_eq!(first["hook"], Some(1), "a COMDAT met first still owns its symbol");
    first.insert("hook".to_owned(), None);
    comdat_order(&lto, &[1, 0], &mut first);
    assert_eq!(first["hook"], None, "an earlier native definition remains first");
}

fn object(name: &str, module: &'static str) -> Object<'static> {
    Object {
        name: name.into(),
        imports: vec![Import { module, name: "hook", ty: 0 }],
        import_constraints: if module == "env" { vec![] } else { vec![0] },
        symbols: vec![Symbol { name: "hook", kind: 0, flags: 0x10, index: 0, offset: 0, size: 0, alignment: 0 }],
        ..Object::default()
    }
}

#[test]
fn only_declarations_after_the_original_ir_definition_drop_import_constraints() {
    let mut lto = Lto::new();
    lto.add_metadata("definition.bc", b"", input(0x100), &Options::default()).unwrap();
    let order = HashMap::from([("first.o".to_owned(), 0), ("definition.bc".to_owned(), 1), ("later.o".to_owned(), 2)]);
    for module in ["env", "custom"] {
        let mut objects = [object("first.o", module), object("later.o", "custom")];
        defined_before_constraints(&mut objects, &[true, true], &lto, &order);
        assert!(objects[0].redirected_imports.is_empty());
        assert_eq!(objects[1].redirected_imports, [0]);
        assert_eq!(objects[1].imports[0].module, "custom", "input attributes remain intact");
    }
    let mut objects = [object("later.o", "custom")];
    defined_before_constraints(&mut objects, &[false], &lto, &order);
    assert!(objects[0].redirected_imports.is_empty(), "inactive inputs introduce no constraints");
    lto.remove(0);
    defined_before_constraints(&mut objects, &[true], &lto, &order);
    assert!(objects[0].redirected_imports.is_empty(), "retired IR cannot leave binding history");
}

#[test]
fn duplicate_names_return_to_their_own_ordinals_and_can_be_selected_again() {
    let mut lazy: Vec<_> = [0x100, 0x200, 0x300]
        .into_iter()
        .map(|flags| bald_wasm_archive::archive::Lazy::bitcode("same.bc", b"", input(flags)).unwrap())
        .collect();
    let opts = Options::default();
    let mut lto = Lto::new();
    let mut selected = bald_wasm_archive_lto::SelectedBitcode::new(lazy.len());
    for index in [2, 1, 0] {
        selected.admit(index, &mut lazy, &mut lto, &opts).unwrap();
    }
    assert!(selected.admit(0, &mut lazy, &mut lto, &opts).is_err());
    assert_eq!(lto.input_count(), 3);
    let mut returned = Vec::new();
    assert!(selected.return_unreached(&[2, 0, 2], &mut lazy, &mut lto, |index| returned.push(index)).unwrap());
    assert_eq!(returned, [0, 2]);
    assert_eq!(selected.positions(), &[None, Some(0), None]);
    assert_eq!(lazy[2].bitcode_metadata().unwrap().symbols[0].1, 0x300);
    selected.admit(0, &mut lazy, &mut lto, &opts).unwrap();
    assert_eq!(selected.positions(), &[Some(1), Some(0), None]);
    assert_eq!(lto.input_symbols().map(|symbols| symbols[0].1).collect::<Vec<_>>(), [0x200, 0x100]);
}

#[test]
fn provider_names_and_one_time_admission() {
    use bald_wasm_archive::archive::Lazy;
    let mut native = Lazy::new("native.o", b"\0asm\x01\0\0\0\0\x09\x07linking\x02").unwrap();
    assert!(native.select_bitcode().is_err());
    assert!(native.is_native());
    assert_eq!(native.definitions().count(), 0);

    for flags in [0x100, 0x400, 0x500] {
        let mut metadata = input(flags);
        metadata.symbols[0].0 = std::borrow::Cow::Borrowed(b"\xff");
        let member = Lazy::bitcode("bad.bc", b"", metadata);
        if flags == 0x100 {
            assert!(member.is_err());
        } else {
            assert_eq!(member.unwrap().definitions().count(), 0);
        }
    }

    let mut lazy = [Lazy::bitcode("narrow.bc", b"", input(0x100)).unwrap()];
    let mut selected = bald_wasm_archive_lto::SelectedBitcode::new(1);
    let mut lto = Lto::new();
    let wide = Options { memory64: Some(true), ..Options::default() };
    assert!(selected.admit(0, &mut lazy, &mut lto, &wide).is_err());
    assert_eq!(selected.positions(), &[None]);
    assert!(selected.admit(0, &mut lazy, &mut lto, &Options::default()).is_err());
    assert_eq!(lto.input_count(), 0);
}
