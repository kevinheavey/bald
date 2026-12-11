use std::fs;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_lld::{Flavor, reference_lld};
use serde_json::json;

use super::super::successful;
use super::{check, clean, compile, rules};

const VERIFIER: &str = "macho_verify";
const LIB: &str = r#"
int lib_value = 7;
int lib_func(int x) { return x + lib_value; }
"#;
const MAIN: &str = r#"
int printf(const char *, ...);
extern int lib_func(int);
static int table_target(int x) { return x * 2; }
int (*table[])(int) = { table_target, lib_func };
const char *names[] = { "a", "b" };
int main(int argc, char **argv) {
    printf("%s %d\n", names[argc & 1], table[argc & 1](argc));
    return 0;
}
"#;
const LIBSYSTEM: &str = r#"--- !tapi-tbd
tbd-version: 4
targets: [ arm64-macos, x86_64-macos ]
install-name: '/usr/lib/libSystem.B.dylib'
current-version: 1319
exports:
  - targets: [ arm64-macos, x86_64-macos ]
    symbols: [ _printf, dyld_stub_binder ]
...
"#;

const LC_SEGMENT_64: u32 = 0x19;
const LC_SYMTAB: u32 = 0x2;
const LC_DYSYMTAB: u32 = 0xb;
const LC_DYLD_INFO_ONLY: u32 = 0x8000_0022;
const LC_DYLD_EXPORTS_TRIE: u32 = 0x8000_0033;

fn commands(data: &[u8]) -> impl Iterator<Item = (u32, usize)> + '_ {
    assert_eq!(Le::get32(data), 0xfeed_facf);
    let mut at = 32;
    (0..Le::get_at::<u32>(data, 16)).map(move |_| {
        let current = at;
        at += Le::get_at::<u32>(data, current + 4) as usize;
        (Le::get_at(data, current), current)
    })
}

fn command(data: &[u8], kind: u32) -> usize {
    commands(data).find(|(command, _)| *command == kind).expect("fixture load command").1
}

fn segments(data: &[u8]) -> impl Iterator<Item = usize> + '_ {
    commands(data).filter(|(kind, _)| *kind == LC_SEGMENT_64).map(|(_, at)| at)
}

fn section(data: &[u8], name: &[u8]) -> usize {
    segments(data)
        .flat_map(|segment| {
            (0..Le::get_at::<u32>(data, segment + 64) as usize).map(move |index| segment + 72 + index * 80)
        })
        .find(|at| data[*at..].starts_with(name))
        .expect("fixture section")
}

fn table_offset(data: &[u8]) -> usize {
    let table = command(data, LC_SYMTAB) + 8;
    let symbols_at = Le::get_at::<u32>(data, table) as usize;
    let count = Le::get_at::<u32>(data, table + 4) as usize;
    let strings = Le::get_at::<u32>(data, table + 8) as usize;
    let symbol = (0..count)
        .map(|index| symbols_at + index * 16)
        .find(|symbol| {
            let name = strings + Le::get_at::<u32>(data, *symbol) as usize;
            data[name..].starts_with(b"_table\0")
        })
        .expect("_table in the reference link");
    let address = Le::get_at::<u64>(data, symbol + 8);
    let segment = segments(data)
        .find(|at| {
            let base = Le::get_at::<u64>(data, *at + 24);
            let size = Le::get_at::<u64>(data, *at + 32);
            (base..base + size).contains(&address)
        })
        .expect("_table is file-backed");
    (Le::get_at::<u64>(data, segment + 40) + address - Le::get_at::<u64>(data, segment + 24)) as usize
}

#[test]
#[ignore = "requires Clang, reference LLD, and managed Python"]
fn macho_verifier_checks_thin_arm64_and_x86_64_outputs() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let sdk = root.join("sdk/usr/lib");
    fs::create_dir_all(&sdk).unwrap();
    fs::write(sdk.join("libSystem.tbd"), LIBSYSTEM).unwrap();

    for arch in ["arm64", "x86_64"] {
        let target = format!("{arch}-apple-macos11");
        compile(root, &target, "lib.c", "lib.o", LIB, true);
        compile(root, &target, "main.c", "main.o", MAIN, true);
        for (label, fixups) in [("chained", "-fixup_chains"), ("classic", "-no_fixup_chains")] {
            let link = || {
                let mut lld = reference_lld(Flavor::Ld64Lld);
                lld.current_dir(root).args([
                    "-arch",
                    arch,
                    "-platform_version",
                    "macos",
                    "13.0",
                    "13.0",
                    "-syslibroot",
                    "sdk",
                    "-lSystem",
                    fixups,
                ]);
                lld
            };
            let library = format!("lib-{arch}-{label}.dylib");
            let exe = format!("main-{arch}-{label}");
            successful(link().args(["-dylib", "-install_name", "@rpath/lib.dylib", "lib.o", "-o", &library]));
            successful(link().args(["main.o", &library, "-o", &exe]));
            clean(VERIFIER, &[&root.join(library), &root.join(exe)]);
        }
    }

    let arm = fs::read(root.join("main-arm64-chained")).unwrap();
    let classic = fs::read(root.join("main-x86_64-classic")).unwrap();
    let chained = fs::read(root.join("main-x86_64-chained")).unwrap();
    let mut code = arm;
    let text = section(&code, b"__text\0");
    let offset = Le::get_at::<u32>(&code, text + 48) as usize;
    code[offset] ^= 1;
    let got = rules(VERIFIER, root, &code);
    assert_eq!(got.into_iter().collect::<Vec<_>>(), ["code-signature-hash"]);

    // Tagged RTTI names and addends can make a rebased pointer exceed the image.
    for original in [&classic, &chained] {
        let mut external = original.clone();
        let at = table_offset(&external);
        external[at + 4] |= 0x0f;
        assert!(rules(VERIFIER, root, &external).is_empty());
    }

    let mut checks = Vec::new();
    let mut missing_dylib = classic.clone();
    let dyld = command(&missing_dylib, LC_DYLD_INFO_ONLY);
    let bind = Le::get_at::<u32>(&missing_dylib, dyld + 16) as usize;
    let size = Le::get_at::<u32>(&missing_dylib, dyld + 20) as usize;
    let at = (bind..bind + size).find(|at| missing_dylib[*at] & 0xf0 == 0x10).unwrap();
    missing_dylib[at] = 0x1f;
    checks.push(("bind-ordinal", missing_dylib));

    let mut missing_import = chained;
    let at = table_offset(&missing_import);
    missing_import[at + 8 + 2] = 0x7f;
    checks.push(("chained-bind", missing_import));

    let mut symbol_outside = classic.clone();
    let table = command(&symbol_outside, LC_SYMTAB);
    let at = Le::get_at::<u32>(&symbol_outside, table + 8) as usize;
    Le::put_at(&mut symbol_outside, at + 8, 0x7777777u64);
    checks.push(("symbol-in-section", symbol_outside));

    let mut long_segment = classic.clone();
    let linkedit = segments(&long_segment).find(|at| long_segment[*at + 8..].starts_with(b"__LINKEDIT\0")).unwrap();
    Le::put_at(&mut long_segment, linkedit + 48, 0x10000000u64);
    checks.push(("segment-in-file", long_segment));

    let mut misaligned = classic.clone();
    let at = section(&misaligned, b"__text\0");
    Le::put_at(&mut misaligned, at + 52, 12u32);
    checks.push(("section-addr-align", misaligned));

    let mut export_outside = fs::read(root.join("lib-x86_64-chained.dylib")).unwrap();
    let trie = command(&export_outside, LC_DYLD_EXPORTS_TRIE);
    let at = Le::get_at::<u32>(&export_outside, trie + 8) as usize;
    let size = Le::get_at::<u32>(&export_outside, trie + 12) as usize;
    let bytes = &export_outside[at..at + size];
    // Keep the first terminal's encoded size and replace its address ULEB.
    let terminal = (1..bytes.len() - 1).find(|i| matches!(bytes[*i], 2..=4) && bytes[*i + 1] == 0).unwrap();
    let start = at + terminal + 2;
    let end = at + terminal + 1 + bytes[terminal] as usize;
    export_outside[start..end - 1].fill(0xff);
    export_outside[end - 1] = 0x7f;
    checks.push(("export-address", export_outside));

    let mut bad_groups = classic;
    let at = command(&bad_groups, LC_DYSYMTAB);
    let nlocal = Le::get_at::<u32>(&bad_groups, at + 12);
    Le::put_at(&mut bad_groups, at + 12, nlocal + 1);
    checks.push(("dysymtab-groups", bad_groups));

    for (expected, bytes) in checks {
        let got = rules(VERIFIER, root, &bytes);
        assert!(got.contains(expected), "expected {expected}, got {got:?}");
    }
    assert_eq!(check(VERIFIER, &[&root.join("main.c")]), json!([null]));
}
