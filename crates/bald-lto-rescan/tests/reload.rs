use bald_binary_read::endian::{ByteOrder, Le};
use bald_dynamic::SharedObject;
use bald_input_parse::parse_object;
use bald_input_storage::LinkStorage;
use bald_input_types::{LazySym, RawInput};
use bald_lto_abi::{CommonProvider, IrFacts, LDPK_COMMON, LDPK_DEF, LDPK_WEAKDEF, LDPK_WEAKUNDEF, PluginSym};
use bald_lto_comdat::Place;
use bald_lto_initial_bindings::Retained;
use bald_lto_rescan::reload::{preserve, preserve_with_roots, record_shared, reopen_commons};
use bald_lto_resolution::{ClaimedFile, NativeSymbols, Winner};

fn claimed(kind: u8, position: usize) -> ClaimedFile<'static> {
    ClaimedFile {
        id: bald_lto_abi::PluginId(0).claim(bald_lto_abi::LocalHandle(0)),
        mode: bald_lto_resolution::ClaimMode::Loaded,
        name: "ir.o",
        position: Place::at(position),
        symbols: vec![PluginSym { name: b"ir_hook".to_vec(), kind, visibility: 0, size: 0, has_comdat: false }],
        excluded: false,
    }
}

#[track_caller]
fn parse_library<'a>(storage: &'a LinkStorage, name: &str, image: &'a [u8], as_needed: bool) -> SharedObject<'a> {
    bald_test_support_par::par(|par| SharedObject::parse(par, storage, name.into(), name, image, as_needed)).unwrap()
}

fn library_image() -> Vec<u8> {
    let mut bytes = vec![0; 392];
    bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    for (at, value) in [(16, 3u16), (18, 62), (52, 64), (58, 64), (60, 4)] {
        Le::put_at::<u16>(&mut bytes, at, value);
    }
    Le::put_at(&mut bytes, 20, 1u32);
    Le::put_at(&mut bytes, 40, 64u64);
    bytes[320..328].copy_from_slice(b"\0target\0");
    for (index, kind, flags, offset, size, link, entry) in
        [(1, 3u32, 0u64, 320u64, 8u64, 0u32, 0u64), (2, 11, 2, 336, 48, 1, 24), (3, 1, 3, 384, 8, 0, 0)]
    {
        let at = 64 + index * 64;
        Le::put_at::<u32>(&mut bytes, at + 4, kind);
        Le::put_at::<u64>(&mut bytes, at + 8, flags);
        Le::put_at::<u64>(&mut bytes, at + 24, offset);
        Le::put_at::<u64>(&mut bytes, at + 32, size);
        Le::put_at::<u32>(&mut bytes, at + 40, link);
        Le::put_at(&mut bytes, at + 48, 1u64);
        Le::put_at::<u64>(&mut bytes, at + 56, entry);
    }
    Le::put_at(&mut bytes, 360, 1u32);
    bytes[364] = 0x11;
    Le::put_at(&mut bytes, 366, 3u16);
    Le::put_at(&mut bytes, 376, 8u64);
    bytes
}

fn object_image(undefined: bool, weak: bool) -> Vec<u8> {
    let mut bytes = library_image();
    Le::put_at(&mut bytes, 16, 1u16);
    // Reuse the target string table for section names, with empty names.
    Le::put_at(&mut bytes, 62, 1u16);
    Le::put_at(&mut bytes, 196, 2u32);
    Le::put_at(&mut bytes, 236, 1u32);
    bytes[364] = if weak { 0x21 } else { 0x11 };
    Le::put_at::<u16>(&mut bytes, 366, if undefined { 0u16 } else { 3 });
    bytes
}

#[test]
fn later_native_definition_and_strong_use_retain_only_a_reloadable_library() {
    for (first_ir, definition_at, weak_reference, expected) in
        [(0, 2, false, true), (4, 2, false, false), (0, 0, false, false), (0, 2, true, false)]
    {
        let storage = LinkStorage::new();
        let image = library_image();
        let definition = object_image(false, false);
        let reference = object_image(true, weak_reference);
        let definition =
            bald_test_support_par::par(|par| parse_object(par, &storage, "definition.o", &definition)).unwrap();
        let reference =
            bald_test_support_par::par(|par| parse_object(par, &storage, "reference.o", &reference)).unwrap();
        let dso = parse_library(&storage, "data.so", &image, true);
        let mut inputs = retained_inputs(
            [RawInput::Dso(Box::new(dso)), RawInput::Object(definition), RawInput::Object(reference)],
            [1, definition_at, 3],
        );
        let mut native = NativeSymbols::default();
        native.record(LazySym::StrongDef(b"target"), "definition.o", Place::at(definition_at), true);
        native.record(
            if weak_reference { LazySym::WeakUndef(b"target") } else { LazySym::StrongUndef(b"target") },
            "reference.o",
            Place::at(3),
            true,
        );
        bald_test_support_par::par(|par| {
            preserve(par, &mut inputs, &[claimed(LDPK_DEF, first_ir)], &[], &mut native, &mut None)
        });
        let RawInput::Dso(dso) = &inputs.units()[0] else { unreachable!() };
        assert_eq!(!dso.as_needed, expected);
        assert!(native.defines(b"target", false), "regular binding is unchanged");
    }
}

#[test]
fn only_libraries_after_the_first_claim_reload_over_native_common() {
    for before in [false, true] {
        for as_needed in [false, true] {
            for strong in [false, true] {
                let storage = LinkStorage::new();
                let image = library_image();
                let dso = parse_library(&storage, "data.so", &image, as_needed);
                let mut inputs = retained_inputs([RawInput::Dso(Box::new(dso))], [if before { 0 } else { 2 }]);
                let mut native = NativeSymbols::default();
                let symbol = if strong { LazySym::StrongDef(b"target") } else { LazySym::Common(b"target") };
                native.record(symbol, "native.o", Place::at(4), true);
                let mut facts = None;
                bald_test_support_par::par(|par| {
                    preserve(par, &mut inputs, &[claimed(LDPK_DEF, 1)], &[], &mut native, &mut facts)
                });
                let reloads = !before && !strong;
                assert_eq!(native.common_bindings.len(), usize::from(reloads));
                if reloads {
                    assert!(
                        matches!(&native.common_bindings[0].provider, CommonProvider::Dynamic { library } if library == "data.so")
                    );
                }
                let RawInput::Dso(dso) = &inputs.units()[0] else { unreachable!() };
                assert_eq!(dso.as_needed, as_needed && !reloads);
            }
        }
    }
}

#[test]
fn weak_ir_definition_remains_settled_without_a_shared_library() {
    let mut native = NativeSymbols::default();
    let mut facts = None;
    bald_test_support_par::par(|par| {
        preserve(par, &mut Retained::with_capacity(0), &[claimed(LDPK_WEAKDEF, 1)], &[], &mut native, &mut facts)
    });
    assert_eq!(facts.unwrap().definitions, [(b"ir_hook".to_vec(), 0)]);
}

#[test]
fn needed_duplicate_is_skipped_only_when_it_is_the_original_ir_provider() {
    for reverse in [false, true] {
        for dependency in [false, true] {
            let storage = LinkStorage::new();
            let image = library_image();
            let mut parent = parse_library(&storage, "parent.so", &image, false);
            parent.defs.map_mut().clear();
            // retain_shared kept this originally as-needed library for IR demand.
            parent.common_checked = true;
            if dependency {
                parent.needed.push(b"child.so");
            }
            let child = parse_library(&storage, "child.so", &image, false);
            let mut inputs = retained_inputs(
                if reverse {
                    [RawInput::Dso(Box::new(child)), RawInput::Dso(Box::new(parent))]
                } else {
                    [RawInput::Dso(Box::new(parent)), RawInput::Dso(Box::new(child))]
                },
                [2, 3],
            );
            let mut native = NativeSymbols::default();
            let mut facts = None;
            bald_test_support_par::par(|par| {
                preserve(par, &mut inputs, &[claimed(LDPK_DEF, 1)], &[b"target"], &mut native, &mut facts)
            });
            let reopened = facts.as_ref().map_or(&[][..], |facts| facts.reload_undefined.as_slice());
            assert_eq!(reopened.len(), usize::from(dependency && !reverse));
            if !reopened.is_empty() {
                assert_eq!(reopened, &[(b"target".to_vec(), "child.so".to_string())]);
            }
            assert!(
                inputs
                    .units()
                    .iter()
                    .any(|input| matches!(input, RawInput::Dso(dso) if dso.defs.contains_key(b"target".as_slice())))
            );
        }
    }
}

#[test]
fn only_retained_conditional_libraries_acquired_a_dependency_before_reload() {
    for (label, common_checked, as_needed, ir_demand, expected) in [
        ("retained before codegen", true, false, false, 1),
        ("retained for IR demand", true, true, true, 1),
        ("discarded as-needed", true, true, false, 0),
        ("unconditional", false, false, true, 0),
    ] {
        let storage = LinkStorage::new();
        let image = library_image();
        let mut parent = parse_library(&storage, "parent.so", &image, as_needed);
        let definition = parent.defs.map_mut().remove(b"target".as_slice()).unwrap();
        parent.defs.map_mut().insert(b"parent_hook", definition);
        parent.common_checked = common_checked;
        parent.needed.push(b"child.so");
        let child = parse_library(&storage, "child.so", &image, false);
        let mut inputs = retained_inputs([RawInput::Dso(Box::new(parent)), RawInput::Dso(Box::new(child))], [2, 3]);
        let mut native = NativeSymbols::default();
        let mut facts = Some(Box::new(IrFacts {
            shared_definitions: vec![b"target".to_vec(), b"unrelated".to_vec()],
            ..Default::default()
        }));
        let references: &[&[u8]] = if ir_demand { &[b"target", b"parent_hook"] } else { &[b"target"] };
        bald_test_support_par::par(|par| {
            preserve(par, &mut inputs, &[claimed(LDPK_DEF, 1)], references, &mut native, &mut facts)
        });
        assert_eq!(facts.as_ref().map_or(0, |facts| facts.reload_undefined.len()), expected, "{label}");
        let shared = &facts.as_ref().unwrap().shared_definitions;
        assert_eq!(shared.iter().any(|name| name == b"target"), expected == 0, "{label}");
        assert!(shared.iter().any(|name| name == b"unrelated"), "{label}");
    }
}

#[test]
fn common_reopens_an_earlier_library_only_after_an_ordinary_ir_weak_definition() {
    for (weak_kind, probed, weak_at, common_at, expected) in [
        (LDPK_WEAKDEF, false, 2, 3, true),
        (LDPK_WEAKDEF, false, 3, 2, false),
        (LDPK_WEAKDEF, true, 2, 3, false),
        (LDPK_DEF, false, 2, 3, false),
    ] {
        let storage = LinkStorage::new();
        let image = library_image();
        let dso = parse_library(&storage, "data.so", &image, true);
        let mut inputs = retained_inputs([RawInput::Dso(Box::new(dso))], [1]);
        let mut weak = claimed(weak_kind, weak_at);
        weak.mode =
            if probed { bald_lto_resolution::ClaimMode::GccProbe } else { bald_lto_resolution::ClaimMode::Loaded };
        weak.symbols[0].name = b"target".to_vec();
        let mut common = claimed(LDPK_COMMON, common_at);
        common.symbols[0].name = b"target".to_vec();
        let mut native = NativeSymbols::default();
        bald_test_support_par::par(|par| reopen_commons(par, &mut inputs, &[weak, common], &mut native));
        let RawInput::Dso(dso) = &inputs.units()[0] else { unreachable!() };
        assert_eq!(!dso.as_needed, expected);
        assert_eq!(native.dynamic_commons.contains(b"target".as_slice()), expected);
        assert_eq!(native.common_bindings.len(), usize::from(expected));
    }
}

#[test]
fn reopened_commons_replace_the_bindings_of_their_names_only() {
    let storage = LinkStorage::new();
    let image = library_image();
    let names: [&[u8]; 5] = [b"a", b"b", b"c", b"d", b"kept"];
    // `b` is in both libraries, and the first of them has it.
    let libraries = [("one.so", &[b"b" as &[u8], b"d"][..]), ("two.so", &[b"a", b"b", b"c"])].map(|(name, defined)| {
        let mut dso = parse_library(&storage, name, &image, true);
        let symbol = dso.defs.map_mut().remove(b"target".as_slice()).unwrap();
        for &name in defined {
            dso.defs.map_mut().insert(name, symbol);
        }
        RawInput::Dso(Box::new(dso))
    });
    let mut inputs = retained_inputs(libraries, [0, 1]);
    let of = |kind: u8, position: usize| {
        let mut file = claimed(kind, position);
        let symbol = |name: &&[u8]| PluginSym { name: name.to_vec(), kind, visibility: 0, size: 0, has_comdat: false };
        file.symbols = names.iter().map(symbol).collect();
        file
    };
    let mut native = NativeSymbols::default();
    for name in [&b"kept"[..], b"c", b"b", b"unrelated", b"c"] {
        let provider = CommonProvider::Common;
        native.common_bindings.push(bald_lto_abi::CommonBinding { name: name.to_vec(), provider });
    }
    bald_test_support_par::par(|par| {
        reopen_commons(par, &mut inputs, &[of(LDPK_WEAKDEF, 2), of(LDPK_COMMON, 3)], &mut native)
    });
    let bindings = native.common_bindings.iter().map(|binding| {
        let library = match &binding.provider {
            CommonProvider::Dynamic { library } => library.as_str(),
            CommonProvider::Common | CommonProvider::IrWeak | CommonProvider::NativeWeak { .. } => "",
        };
        (binding.name.as_slice(), library.to_owned())
    });
    let mut bindings: Vec<_> = bindings.collect();
    assert_eq!(bindings[..2], [(&b"kept"[..], String::new()), (b"unrelated", String::new())]);
    // The names of one library come in no order.
    bindings[2..4].sort();
    bindings[4..].sort();
    let expected = [("b", "one.so"), ("d", "one.so"), ("a", "two.so"), ("c", "two.so")];
    assert_eq!(bindings[2..], expected.map(|(name, library)| (name.as_bytes(), library.to_owned())));
}

#[test]
fn needed_dependency_releases_provisional_ir_retention() {
    let storage = LinkStorage::new();
    let image = library_image();
    let mut parent = parse_library(&storage, "parent.so", &image, false);
    parent.defs.map_mut().clear();
    parent.common_checked = true;
    parent.needed.push(b"child.so");
    let mut child = parse_library(&storage, "child.so", &image, false);
    child.common_checked = true;
    let mut inputs = retained_inputs([RawInput::Dso(Box::new(parent)), RawInput::Dso(Box::new(child))], [2, 3]);
    let mut native = NativeSymbols::default();
    let mut facts = None;
    bald_test_support_par::par(|par| {
        preserve(par, &mut inputs, &[claimed(LDPK_DEF, 1)], &[b"target"], &mut native, &mut facts)
    });
    let RawInput::Dso(child) = &inputs.units()[1] else { unreachable!() };
    assert!(child.as_needed, "surviving generated or native references decide retention again");
    assert!(child.defs.contains_key(b"target".as_slice()), "runtime definitions remain available");
    assert_eq!(facts.unwrap().reload_undefined, [(b"target".to_vec(), "child.so".into())]);
}

#[test]
fn an_already_needed_library_reloads_over_common_after_an_ir_weak_definition() {
    for (weak_first, library_at, reloaded) in [(false, 1, false), (true, 1, true), (true, 3, false)] {
        let storage = LinkStorage::new();
        let image = library_image();
        let dso = parse_library(&storage, "data.so", &image, false);
        let mut native = NativeSymbols::default();
        bald_test_support_par::par(|par| record_shared(par, &mut native, &dso));
        native.common_history.entry(b"target").or_default();
        native
            .common_bindings
            .push(bald_lto_abi::CommonBinding { name: b"target".to_vec(), provider: CommonProvider::Common });
        let mut inputs = retained_inputs([RawInput::Dso(Box::new(dso))], [library_at]);
        let mut first = claimed(if weak_first { LDPK_WEAKDEF } else { LDPK_DEF }, 2);
        if weak_first {
            first.symbols[0].name = b"target".to_vec();
        }
        let mut common = claimed(LDPK_COMMON, 4);
        common.symbols[0].name = b"target".to_vec();
        bald_test_support_par::par(|par| reopen_commons(par, &mut inputs, &[first, common], &mut native));
        assert_eq!(native.common_winners.get(b"target".as_slice()), reloaded.then_some(&Winner::Dynamic));
        let [binding] = native.common_bindings.as_slice() else { panic!("one authoritative binding") };
        assert_eq!(matches!(binding.provider, CommonProvider::Dynamic { .. }), reloaded);
    }
}

#[test]
fn an_explicit_root_preserves_the_shared_provider_after_its_ir_common_disappears() {
    for forced in [false, true] {
        for weak in [false, true] {
            let storage = LinkStorage::new();
            let mut image = library_image();
            if weak {
                image[364] = 0x21;
            }
            let dso = parse_library(&storage, "data.so", &image, true);
            let mut inputs = retained_inputs([RawInput::Dso(Box::new(dso))], [2]);
            let mut common = claimed(LDPK_COMMON, 3);
            common.symbols[0].name = b"target".to_vec();
            let claims = [claimed(LDPK_DEF, 0), common];
            let roots: &[&[u8]] = if forced { &[b"target"] } else { &[] };
            let mut native = NativeSymbols::default();
            bald_test_support_par::par(|par| {
                preserve_with_roots(par, &mut inputs, &claims, &[], roots.iter().copied(), &mut native, &mut None)
            });
            let RawInput::Dso(dso) = &inputs.units()[0] else { unreachable!() };
            let retained = forced && !weak;
            assert_eq!(!dso.as_needed, retained);
            assert_eq!(native.common_bindings.len(), usize::from(retained));
            assert_eq!(native.common_winners.get(b"target".as_slice()), retained.then_some(&Winner::Dynamic));
            if retained {
                assert!(matches!(
                    &native.common_bindings[0].provider,
                    CommonProvider::Dynamic { library } if library == "data.so"
                ));
            }
        }
    }
}

#[test]
fn only_an_original_weak_ir_reference_before_the_library_reopens_a_later_common() {
    for (reference_at, library_at, common_at, visibility, probed, retained) in [
        (0, 1, 2, 0, false, true),
        (2, 1, 3, 0, false, false),
        (0, 3, 2, 0, false, false),
        (0, 1, 2, 2, false, false),
        (0, 1, 2, 0, true, false),
    ] {
        let storage = LinkStorage::new();
        let image = library_image();
        let dso = parse_library(&storage, "data.so", &image, true);
        let mut inputs = retained_inputs([RawInput::Dso(Box::new(dso))], [library_at]);
        let mut reference = claimed(LDPK_WEAKUNDEF, reference_at);
        reference.symbols[0].name = b"target".to_vec();
        reference.symbols[0].visibility = visibility;
        reference.mode =
            if probed { bald_lto_resolution::ClaimMode::GccProbe } else { bald_lto_resolution::ClaimMode::Loaded };
        let mut common = claimed(LDPK_COMMON, common_at);
        common.symbols[0].name = b"target".to_vec();
        let mut native = NativeSymbols::default();
        bald_test_support_par::par(|par| preserve(par, &mut inputs, &[reference, common], &[], &mut native, &mut None));
        let RawInput::Dso(dso) = &inputs.units()[0] else { unreachable!() };
        assert_eq!(
            !dso.as_needed, retained,
            "reference={reference_at} library={library_at} common={common_at} visibility={visibility} probed={probed}"
        );
        assert_eq!(native.common_winners.get(b"target".as_slice()), retained.then_some(&Winner::Dynamic));
        assert_eq!(native.common_bindings.len(), usize::from(retained));
        if retained {
            assert!(
                matches!(&native.common_bindings[0].provider, CommonProvider::Dynamic { library } if library == "data.so")
            );
        }
    }
}

#[test]
fn relocated_strong_ir_demand_reopens_only_its_later_retained_shared_binding() {
    for first in [0, 2] {
        for provider in [1, 3] {
            for conditional in [false, true] {
                for weak in [false, true] {
                    for visibility in [0, 2] {
                        let storage = LinkStorage::new();
                        let image = library_image();
                        let dso = parse_library(&storage, "data.so", &image, conditional);
                        let mut inputs = retained_inputs([RawInput::Dso(Box::new(dso))], [provider]);
                        let mut reference = claimed(if weak { LDPK_WEAKUNDEF } else { bald_lto_abi::LDPK_UNDEF }, 2);
                        reference.symbols[0].name = b"target".to_vec();
                        reference.symbols[0].visibility = visibility;
                        let claims = [claimed(LDPK_DEF, first), reference];
                        let mut native = NativeSymbols::default();
                        native.dynamic.insert(b"target");
                        let mut facts = Some(Box::new(IrFacts {
                            shared_definitions: vec![b"target".to_vec()],
                            ..Default::default()
                        }));
                        bald_test_support_par::par(|par| {
                            preserve(par, &mut inputs, &claims, &[b"target"], &mut native, &mut facts)
                        });
                        let reopened = first == 0 && provider == 3 && !conditional && !weak && visibility == 0;
                        assert_eq!(
                            !facts.as_ref().unwrap().replayed_shared.is_empty(),
                            reopened,
                            "first={first} provider={provider} conditional={conditional} weak={weak} visibility={visibility}"
                        );
                        assert_eq!(facts.as_ref().unwrap().shared_definitions, [b"target".to_vec()]);
                        if reopened {
                            assert_eq!(
                                facts.as_ref().unwrap().replayed_shared,
                                [(b"target".to_vec(), "data.so".into())]
                            );
                        }
                        assert!(native.dynamic.contains(b"target".as_slice()));
                    }
                }
            }
        }
    }
}

fn retained_inputs<T, const N: usize>(units: [T; N], positions: [usize; N]) -> Retained<T> {
    let mut result = Retained::with_capacity(N);
    for (unit, position) in units.into_iter().zip(positions) {
        result.push(position, unit);
    }
    result
}
