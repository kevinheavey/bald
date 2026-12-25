#![cfg(any(target_os = "linux", target_os = "macos", windows))]
use crate::support::{link, target};
use bald_test_support_macho::image::symbol_table;
use bald_test_support_macho::macho::Md;
use std::collections::BTreeSet;

/// Apple's ld strips a link that bitcode takes part in without `-dead_strip`,
/// native code included, and does so before LTO too: `unused` is not compiled
/// for the dead `native_dead` alone. `generated` is called only by code
/// generation, which turns the loop into `bzero`, so what it reaches in
/// bitcode is found only after the first round.
#[test]
fn an_lto_link_drops_dead_native_code_and_the_bitcode_only_it_calls() {
    let Some(t) = Md::with_tools() else { return };
    let bitcode = "int native_live(int);\n\
        int used(int x) { return x * 3; }\n\
        int unused(int x) { return x * 5; }\n\
        int zeroed(int x) { return x * 7; }\n\
        void clear(char *at, unsigned long n) { for (unsigned long i = 0; i < n; i++) at[i] = 0; }\n\
        int entry(char *at, int x) { clear(at, x); return native_live(x); }\n";
    let native = "int used(int), unused(int), zeroed(int);\n\
        int native_dead(int x) { return unused(x); }\n\
        static __attribute__((noinline)) int helper(int x) { return used(x) + 1; }\n\
        int native_live(int x) { return helper(x); }\n\
        void __bzero(void *at, unsigned long n) { zeroed(n); }\n\
        void bzero(void *at, unsigned long n) { zeroed(n); }\n\
        void *memset(void *at, int c, unsigned long n) { zeroed(n); return at; }\n";
    for arch in ["arm64", "x86_64"] {
        let compiler = target(arch);
        let compiler = ["clang", "-target", &compiler];
        let object = t.compile(&compiler, &format!("native_{arch}.c"), native, &["-O1", "-fno-builtin"]);
        for lto in ["full", "thin"] {
            let tag = format!("{arch}_{lto}");
            let ir = t.compile(&compiler, &format!("ir_{tag}.c"), bitcode, &["-O2", &format!("-flto={lto}")]);
            let names = |name: &str, flags: &[&str]| {
                let flags = [&["-dylib", "-undefined", "dynamic_lookup"], flags].concat();
                let (path, out) = link(&t, &format!("{name}_{tag}.dylib"), arch, &[&ir, &object], &flags);
                assert!(out.status.success(), "{tag}: {}", String::from_utf8_lossy(&out.stderr));
                symbol_table(&std::fs::read(path).unwrap())
                    .into_iter()
                    .map(|symbol| symbol.name)
                    .collect::<BTreeSet<_>>()
            };
            let stripped = names("listed", &["-exported_symbol", "_entry"]);
            for (name, kept) in [
                ("_entry", true),
                ("_native_live", true),
                ("_used", true),
                ("_zeroed", true),
                ("_native_dead", false),
                ("_unused", false),
            ] {
                assert_eq!(stripped.contains(name), kept, "{tag}: {name} in {stripped:?}");
            }
            assert_eq!(stripped, names("asked", &["-exported_symbol", "_entry", "-dead_strip"]), "{tag}");
            // Everything a dylib exports is live, so nothing global goes.
            let whole = names("whole", &[]);
            assert!(["_native_dead", "_unused"].iter().all(|name| whole.contains(*name)), "{tag}: {whole:?}");
        }
    }
}
