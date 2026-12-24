//! Where an `--incremental` module keeps room for edits, how much, and that
//! it holds no function that nothing uses. The room does nothing, so checkers
//! of a module's meaning allow any amount.

use crate::wasm_relinked::Relinked;
use bald_test_support_wasm_objects::{NO_REPLACE, Scratch, execute, is_custom, parts, read_u};
use serde_json::json;
use std::path::Path;

const APP: &str = "int left(int), right(int);
    int entry(void) { return left(4) + right(7); }
    int unused(void) { return right(3); }";
const LIB: &str = "int left(int x) { return x + 3; }
    int right(int x) { return x * 2; }
    int spare(int x) { return x - 1; }";

fn bodies(path: &Path) -> Vec<Vec<u8>> {
    let code = parts(path).into_iter().find(|(id, _)| *id == 10).unwrap().1;
    let (count, mut at) = read_u(&code, 0);
    let bodies = (0..count).map(|_| {
        let (size, start) = read_u(&code, at);
        at = start + size as usize;
        code[start..at].to_vec()
    });
    bodies.collect()
}

#[test]
fn only_used_functions_are_kept_and_each_has_room() {
    let Some(t) = Scratch::new(&["clang"], false) else { return };
    let mut objects = [t.compile("app", APP, &["-O2"]), t.compile("lib", LIB, &["-O2"])];
    // Without collection there is also an empty `__wasm_call_ctors`, which gets no room.
    for (gc, app, expected, functions) in [
        ("--gc-sections", APP.to_owned(), 21, 3),
        ("--no-gc-sections", APP.to_owned(), 21, 6),
        ("--gc-sections", APP.replace("left(4)", "right(4)"), 22, 2),
        ("--no-gc-sections", APP.replace("left(4)", "right(4)"), 22, 6),
    ] {
        objects[0] = t.compile("app", &app, &["-O2"]);
        let flags = [gc, "--export=entry"];
        let plain = t.link(&objects, &[&flags[..], &["--no-incremental"]].concat(), "plain.wasm");
        let (padded, _) = t.warm(&objects, &[&flags[..], &["--incremental", NO_REPLACE]].concat(), gc);
        assert_eq!(execute(&plain, "e.entry()", "{}"), json!(expected));
        assert_eq!(execute(&padded, "e.entry()", "{}"), json!(expected));
        let (plain, padded) = (bodies(&plain), bodies(&padded));
        assert_eq!((plain.len(), padded.len()), (functions, functions), "{gc} {app}");
        for (plain, padded) in plain.iter().zip(&padded) {
            let (end, code) = plain.split_last().unwrap();
            let size = match plain.len() {
                2 => 2,
                3..6 => 32,
                6..17 => 48,
                17..28 => 64,
                long => panic!("a body of {long} bytes"),
            };
            let mut room = vec![1; size - plain.len()];
            // The function's end in its debug information is inside this
            // `i32.const 0`: `wasm-bindgen --keep-debug` fails on a `nop` there.
            if let Some(first) = room.first_chunk_mut() {
                *first = [0x41, 0x80, 0x00, 0x1a];
            }
            assert_eq!(*padded, [code, &room, &[*end]].concat(), "{gc} {app}");
        }
    }
}

/// The same edit re-placed: a call that comes to need a function the image
/// dropped, and one that stops needing it.
#[test]
fn re_places_bring_in_functions_the_image_left_out() {
    let Some(t) = Scratch::new(&["clang"], true) else { return };
    let mut relinked = Relinked::default();
    let lib = t.compile("lib", LIB, &["-O2"]);
    let edits = ["left(4)", "right(4)", "spare(4)", "left(4) * spare(9)", "left(4)"];
    for calls in edits {
        let app = APP.replace("right(int);", "right(int), spare(int);").replacen("left(4)", calls, 1);
        let objects = [t.compile("app", &app, &["-O2"]), lib.clone()];
        let (out, fresh, log) = t.warm_and_fresh(&objects, &["--export=entry", "--incremental"], "calls");
        relinked.check(&out, &fresh, &log, "e.entry()");
    }
    assert_eq!(relinked.replaced, edits.len() - 1);
}

#[test]
fn room_has_the_expected_size_with_and_without_data() {
    let Some(t) = Scratch::new(&["clang"], false) else { return };
    let app = t.compile("app", APP, &["-O2"]);
    let lib = t.compile("lib", LIB, &["-O2"]);
    let reader = t.compile("reader", "extern const char table[]; int entry(int i) { return table[i]; }", &["-O2"]);
    let table = t.compile("table", "const char table[] = \"AbCdEfGh\";", &["-O2"]);
    for (label, objects, data) in [("empty", [app, lib], 5), ("array", [reader, table], 21)] {
        let (out, _) = t.warm(&objects, &["--export=entry", "--incremental"], label);
        let sections = parts(&out);
        let ids: Vec<u8> = sections.iter().map(|(id, _)| *id).collect();
        assert_eq!(ids[..10], [1, 3, 5, 7, 0, 10, 0, 11, 0, 0], "{label}");
        let room = |i: usize| {
            let (id, payload): &(u8, Vec<u8>) = &sections[i];
            assert!(is_custom(*id, payload, "bald.room"), "{label} {i}");
            let zeros = &payload["bald.room".len() + 1..];
            assert!(zeros.iter().all(|&byte| byte == 0), "{label} {i}");
            zeros.len()
        };
        assert_eq!(room(4), 4096, "{label}");
        // The code and the room after it, with an id and a size of five bytes each.
        assert_eq!(6 + sections[5].1.len() + 6 + 10 + room(6), 81920, "{label}");
        assert_eq!(sections[7].1.len(), data, "{label}");
        // The padded count of segments.
        assert_eq!(sections[7].1[..5], [0x80 | u8::from(data > 5), 0x80, 0x80, 0x80, 0], "{label}");
        assert_eq!(room(8), 65536 + if data > 5 { (data - 4) / 4 } else { 1 }, "{label}");
    }
}
