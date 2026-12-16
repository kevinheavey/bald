//! LLD files every anonymous version-script global under VER_NDX_GLOBAL and
//! every anonymous local under VER_NDX_LOCAL, below it, so among anonymous
//! wildcards a global one beats a local one whichever file came first.
//! Exported definitions a library binds to stay exported.

use bald_test_support_host_tools::asm_links::AsmLinks;

#[test]
fn lld_anonymous_global_wildcards_beat_local_ones_from_later_scripts() {
    let t = AsmLinks::new();
    let object = t.obj("s", ".text\n.globl foo, fao, bar\nfoo: ret\nfao: ret\nbar: ret\n");
    for (first, second, exported) in [
        ("{ global: *; };", "{ local: *; };", &["foo", "fao", "bar"][..]),
        ("{ global: f?o; };", "{ local: foo*; };", &["foo", "fao", "bar"]),
        ("{ local: foo*; };", "{ global: f?o; };", &["foo", "fao", "bar"]),
    ] {
        t.write("first.map", first);
        t.write("second.map", second);
        let (first_path, second_path) = (t.path("first.map"), t.path("second.map"));
        let args = [
            "-shared",
            "--version-script",
            first_path.to_str().unwrap(),
            "--version-script",
            second_path.to_str().unwrap(),
            &object,
        ];
        t.link_ok(&t.bald("ld.lld"), &args);
        let symbols = t.readelf("--dyn-syms");
        for name in ["foo", "fao", "bar"] {
            let present = symbols.lines().any(|line| line.split_whitespace().nth(7) == Some(name));
            assert_eq!(present, exported.contains(&name), "{first} then {second}: {name}\n{symbols}");
        }
    }
}
