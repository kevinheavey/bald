#![cfg(unix)]
use bald_test_support_macho::image::{section, symbol_table};
use bald_test_support_macho::macho::{Md, assert_success, have_tools, objdump};
use std::path::Path;

/// Each function's nonzero compact-unwind encoding, by name, as a reader
/// that stops at the advertised section size finds them, and that size.
fn unwind(image: &Path) -> (Vec<(String, u32)>, u64) {
    let bytes = std::fs::read(image).unwrap();
    let size = section(&bytes, "__unwind_info").map_or(0, |s| s.size);
    let names: Vec<_> =
        symbol_table(&bytes).into_iter().filter(|s| s.n_type & 0x0e == 0x0e && s.name.starts_with('_')).collect();
    let listing = objdump(&["--macho", "--unwind-info"], image);
    let mut entries: Vec<(String, u32)> = listing
        .lines()
        .filter(|line| line.contains("encoding"))
        .filter_map(|line| {
            let rest = line.split("function offset=").nth(1)?;
            let offset = u64::from_str_radix(rest.get(2..10)?, 16).ok()?;
            let encoding = u32::from_str_radix(rest.split("=0x").nth(1)?.get(..8)?, 16).ok()?;
            let name = names.iter().find(|s| s.n_value == offset).map_or("?", |s| s.name.as_str());
            (encoding != 0).then(|| (name.to_owned(), encoding))
        })
        .collect();
    entries.sort();
    (entries, size)
}

/// A patch rewrites `__unwind_info` for the functions it moves. The section
/// header must advertise the new table: a patch that grew an exact custom
/// section set it to 0 (the placer took the table for an array of atoms it
/// had placed none of), and a table that outgrew the old size kept the old
/// one, hiding the last entries from every reader.
#[test]
fn patched_unwind_tables_advertise_their_size() {
    if !have_tools() {
        return;
    }
    let shrink = [
        ("a.c", "int a1(int x){ return x + 1; }\n"),
        ("b.c", "volatile int s; int b1(int x){ for (int i = 0; i < x; i++) s += i * x; return s; }\n"),
    ];
    let add = [("a.c", "int a1(int x){ return x + 1; }\nint a2(int x){ return x + 2; }\n")];
    let shrunk = [("b.c", "volatile int s; int b1(int x){ return x; }\n")];
    let table = "__attribute__((used, section(\"__DATA,__mytab\"))) int tab[";
    let grow = [
        ("a.c", format!("{table}2] = {{1, 2}}; int fa(int x){{ return x + tab[1]; }}\n")),
        ("b.c", "int fb(int x){ return x * 2; }\n".to_owned()),
    ];
    let grown = [("a.c", format!("{table}4] = {{1, 2, 3, 4}}; int fa(int x){{ return x + tab[1]; }}\n"))];
    fn owned<'a>(stage: &[(&'a str, &str)]) -> Vec<(&'a str, String)> {
        stage.iter().map(|&(n, s)| (n, s.to_owned())).collect()
    }
    let scenarios: [Vec<Vec<(&str, String)>>; 2] =
        [vec![owned(&shrink), owned(&add), owned(&shrunk)], vec![grow.to_vec(), grown.to_vec()]];
    for stages in scenarios {
        let t = Md::new();
        std::fs::create_dir(t.path("fresh")).unwrap();
        let mut objects = std::collections::BTreeMap::new();
        for (step, stage) in stages.iter().enumerate() {
            for (name, source) in stage {
                let object = t.compile(&["clang", "-target", "arm64-apple-macos11"], name, source, &["-O1"]);
                objects.insert(*name, object);
            }
            let link = |cold: bool| {
                let result = bald_test_support_macho::macho::link_command()
                    .args(["--no-fork", "--threads=1", "--stats", "--incremental", "-dylib", "-arch", "arm64"])
                    .args(["-platform_version", "macos", "11", "11", "-install_name", "/unwind"])
                    .args(objects.values())
                    .arg("-o")
                    .arg(t.path(if cold { "fresh/out" } else { "out" }))
                    .env("BALD_CACHE", if cold { "0".into() } else { t.path("cache").into_os_string() })
                    .output()
                    .unwrap();
                assert_success(&result, "unwind patch link");
                String::from_utf8_lossy(&result.stderr).into_owned()
            };
            let log = link(false);
            if step > 0 {
                assert!(log.contains("patch-link:"), "step {step}: {log}");
            }
            link(true);
            let (patched, fresh) = (unwind(&t.path("out")), unwind(&t.path("fresh/out")));
            assert!(fresh.1 > 0 && !fresh.0.is_empty(), "step {step}: {fresh:?}");
            // The layouts differ (a patch leaves gaps), so the tables may
            // differ in gap entries and size; every function must still be
            // found within the size the header advertises.
            assert!(patched.1 > 0, "step {step}: patched table size 0");
            assert_eq!(patched.0, fresh.0, "step {step}: patched vs fresh entries");
        }
    }
}
