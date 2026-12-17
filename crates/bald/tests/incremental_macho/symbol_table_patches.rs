#![cfg(unix)]
use bald_test_support_macho::image::{Symbol, symbol_table};
use bald_test_support_macho::macho::{Md, have_tools};

const N_GSYM: u8 = 0x20;

/// Links `inputs` into a dylib, patching (`cold` false) or fresh.
fn link(t: &Md, inputs: &[&std::path::Path], cold: bool) -> String {
    let mut command = bald_test_support_macho::macho::link_command();
    command
        .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
        .args(bald_test_support_incremental::dylib_args("arm64", "11", "/symtab"))
        .args(inputs);
    crate::link_edit(t, &mut command, cold)
}

fn refs(paths: &[std::path::PathBuf]) -> Vec<&std::path::Path> {
    paths.iter().map(std::path::PathBuf::as_path).collect()
}

fn symbols(t: &Md, path: &str) -> Vec<Symbol> {
    symbol_table(&bald_test_support_incremental::read_output(t.path(path)).unwrap())
}

/// A patch rebuilds a changed object's debug-map group, and with it the
/// `N_GSYM` of each tentative definition the object owns: none was written,
/// so dsymutil could not place the variable's debug information.
#[test]
fn patched_debug_maps_keep_owned_commons() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    let t = Md::new();
    std::fs::create_dir(t.path("fresh")).unwrap();
    let compile = |source: &str| {
        t.compile(&["clang", "-target", "arm64-apple-macos11"], "a.c", source, &["-g", "-O1", "-fcommon"])
    };
    let object = compile("int gc;\nint fa(int x) { return x + gc; }\n");
    link(&t, &[&object], false);
    let object = compile("int gc;\nint fb(void) { return 2; }\nint fa(int x) { return x + gc + 1; }\n");
    let log = link(&t, &[&object], false);
    // A new symbol: the patch rebuilds the symbol table.
    assert!(log.contains("patch-link:") && !log.contains("patch-plain:"), "{log}");
    link(&t, &[&object], true);
    let commons = |path| -> Vec<(u8, u64)> {
        (symbols(&t, path).into_iter())
            .filter(|symbol| symbol.n_type == N_GSYM && symbol.name == "_gc")
            .map(|symbol| (symbol.n_sect, symbol.n_value))
            .collect()
    };
    let fresh = commons("fresh/out");
    assert!(matches!(fresh[..], [(section, _)] if section != 0), "{fresh:?}");
    assert_eq!(commons("out"), fresh);
}

/// A label just past a changed atom's last byte (`_end:`) went with the
/// atom only when inside it: a patch kept the old entry beside the new one,
/// a second definition of a global. A global there names its own object,
/// and an unchanged neighbour starting at that address keeps its labels.
#[test]
fn patches_replace_labels_at_the_end_of_changed_atoms() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    for changed_last in [false, true] {
        let t = Md::new();
        std::fs::create_dir(t.path("fresh")).unwrap();
        let changed = |words: &str| {
            t.cc_for(
                "arm64-apple-macos11",
                "a.s",
                &format!(
                    ".text\n.globl _fa\n.p2align 2\n_fa: ret\n.data\n.p2align 3\n_dstart: .quad {words}\n\
                     .globl _gend\n_gend:\n_lend:\n"
                ),
            )
        };
        let neighbour = t.cc_for(
            "arm64-apple-macos11",
            "b.s",
            ".text\n.globl _fb\n.p2align 2\n_fb: ret\n.data\n.p2align 3\n.globl _bstart\n_bstart:\n_bl: .quad 7\n",
        );
        let a = changed("1");
        let inputs = |a: &'_ std::path::Path| -> Vec<std::path::PathBuf> {
            if changed_last { vec![neighbour.clone(), a.to_owned()] } else { vec![a.to_owned(), neighbour.clone()] }
        };
        link(&t, &refs(&inputs(&a)), false);
        let a = changed("2, 3");
        let log = link(&t, &refs(&inputs(&a)), false);
        assert!(log.contains("patch-link:"), "{log}");
        link(&t, &refs(&inputs(&a)), true);
        let (patched, fresh) = (symbols(&t, "out"), symbols(&t, "fresh/out"));
        let values = |symbols: &[Symbol], name: &str| -> Vec<u64> {
            (symbols.iter())
                .filter(|symbol| symbol.name == name && symbol.n_type & 0xe0 == 0)
                .map(|s| s.n_value)
                .collect()
        };
        // A local where an unchanged atom starts is taken as the neighbour's
        // label, so `_lend` is checked only where nothing follows it.
        let names: &[&str] = if changed_last {
            &["_gend", "_lend", "_dstart", "_bstart", "_bl"]
        } else {
            &["_gend", "_dstart", "_bstart", "_bl"]
        };
        for name in names {
            let (patched, fresh) = (values(&patched, name), values(&fresh, name));
            assert_eq!((patched.len(), fresh.len()), (1, 1), "{changed_last} {name}: {patched:x?} {fresh:x?}");
        }
        let gend = values(&patched, "_gend")[0];
        let dstart = values(&patched, "_dstart")[0];
        assert_eq!(gend, dstart + 16, "{changed_last}");
    }
}
