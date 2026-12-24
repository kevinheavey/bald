//! Thread-local and ordinary data declarations of one symbol must agree,
//! whether resolved by a definition, a shared library or left undefined.

use bald_test_support_wasm_objects::{
    I32_RESULT, LINKERS, Linker, Object, PAD, Scratch, cat, name, relocate, symbols, u,
};

const SHARED_MEMORY: [&str; 4] =
    ["--shared", "--shared-memory", "--allow-undefined", "--extra-features=atomics,bulk-memory"];

#[test]
fn tls_import_requires_a_tls_shared_library_definition() {
    let Some(t) = Scratch::new(&[], false) else { return };
    let provider =
        t.object("provider", &Object { data: &[(Some("value"), ".data", 0, b"X", false)], ..Object::default() });
    let library = t.link(&[provider], &["--shared", "--export=value"], "provider.so");
    let consumer = t.object("consumer", &Object::default());
    symbols(&consumer, &[cat(&[b"\x01", &u(0x190), &name("value")])]);
    let error = t.link_error(&[consumer.clone(), library.clone()], &SHARED_MEMORY);
    assert!(error.contains("TLS"), "{error}");
    // Matching ordinary data remains accepted.
    symbols(&consumer, &[cat(&[b"\x01", &u(0x90), &name("value")])]);
    t.link(&[consumer, library], &["--shared", "--allow-undefined"], "out.wasm");
}

#[test]
fn unresolved_tls_and_ordinary_data_cannot_share_a_symbol() {
    let Some(t) = Scratch::new(&[], false) else { return };
    let plain = t.object("ordinary-declaration", &Object::default());
    let tls = t.object("tls-declaration", &Object::default());
    symbols(&plain, &[cat(&[b"\x01", &u(0x90), &name("value")])]);
    symbols(&tls, &[cat(&[b"\x01", &u(0x190), &name("value")])]);
    for objects in [[plain.clone(), tls.clone()], [tls.clone(), plain.clone()]] {
        for flags in [&["-r"][..], &SHARED_MEMORY] {
            let error = t.link_error(&objects, flags);
            assert!(error.contains("TLS"), "first {:?} {flags:?}: {error}", objects[0]);
        }
    }
}

#[test]
fn native_tls_declarations_must_match_their_definitions() {
    let Some(t) = Scratch::new(&[], false) else { return };
    let provider =
        t.object("native", &Object { data: &[(Some("value"), ".data", 0, b"X", false)], ..Object::default() });
    let body = cat(&[b"\0\x23", PAD, b"\x0b"]);
    let consumer = t.object(
        "native-tls",
        &Object {
            types: &[I32_RESULT],
            imports: &[("got", 2, "GOT.mem", "value", b"\x7f\x01")],
            functions: &[("address", 0, &body)],
            features: &["bulk-memory", "atomics"],
            ..Object::default()
        },
    );
    symbols(&consumer, &[cat(&[b"\x01", &u(0x110), &name("value")]), cat(&[b"\0\0\0", &name("address")])]);
    relocate(&consumer, 10, &[b"\x07\x04\0"]);
    let shared = ["--shared", "--shared-memory", "--export=address", "--allow-undefined"];
    for objects in [[provider.clone(), consumer.clone()], [consumer.clone(), provider.clone()]] {
        for flags in [&shared[..], &["-r"]] {
            let error = t.link_error(&objects, flags);
            assert!(error.contains("TLS"), "first {:?} {flags:?}: {error}", objects[0]);
        }
    }
}

/// wasm-ld's `-r` drops the thread-local flag of an undefined symbol that
/// bitcode refers to, while the code still reads the address from the GOT.
/// Such a declaration agrees with a thread-local one.
#[test]
fn got_only_declarations_agree_with_thread_local_ones() {
    let Some(t) = Scratch::new(&[], false) else { return };
    let body = cat(&[b"\0\x23", PAD, b"\x0b"]);
    let reader = |file: &str, function: &str, flags: u32| {
        let object = t.object(
            file,
            &Object {
                types: &[I32_RESULT],
                imports: &[("got", 2, "GOT.mem", "value", b"\x7f\x01")],
                functions: &[(function, 0, &body)],
                features: &["bulk-memory", "atomics"],
                ..Object::default()
            },
        );
        symbols(&object, &[cat(&[b"\x01", &u(flags), &name("value")]), cat(&[b"\0\0\0", &name(function)])]);
        relocate(&object, 10, &[b"\x07\x04\0"]);
        object
    };
    let unflagged = reader("unflagged", "first", 0x10);
    let flagged = reader("flagged", "second", 0x110);
    let provider = t.object(
        "provider",
        &Object {
            data: &[(Some("value"), ".tdata", 0, b"X", true)],
            features: &["bulk-memory", "atomics"],
            ..Object::default()
        },
    );
    let shared = ["--shared", "--shared-memory", "--unresolved-symbols=import-dynamic"];
    let library = t.link(&[provider], &[&shared[..], &["--export=value"]].concat(), "provider.so");
    let exports = [&shared[..], &["--export=first", "--export=second"]].concat();
    for objects in [[unflagged.clone(), flagged.clone()], [flagged, unflagged.clone()]] {
        for linker in LINKERS {
            t.link_with(linker, &objects, &exports, "undefined.wasm");
            t.link_with(linker, &[&objects[..], std::slice::from_ref(&library)].concat(), &exports, "library.wasm");
            let partial = t.link_with(linker, &objects, &["-r"], "partial.o");
            if linker == Linker::Bald {
                // One undefined thread-local data symbol stands for both.
                let symbol = cat(&[b"\x01", &u(0x110), &name("value")]);
                assert!(std::fs::read(&partial).unwrap().windows(symbol.len()).any(|window| window == symbol));
            }
            t.link_with(linker, &[partial, library.clone()], &exports, "chain.wasm");
        }
    }
    for linker in LINKERS {
        let flags = [&shared[..], &["--export=first"]].concat();
        t.link_with(linker, &[unflagged.clone(), library.clone()], &flags, "one.wasm");
    }
}
