use bald_test_support_macho::macho::objdump;

const MH_TWOLEVEL: u32 = 0x80;

#[test]
fn flat_namespace_still_rejects_undefined_symbols() {
    let Some(t) = crate::support::macos11_fixture() else { return };
    for (arch, call) in [("arm64", "bl"), ("x86_64", "callq")] {
        let obj = t.asm(arch, &format!(".text\n.globl _main\n_main:{call} _missing\nret\n"));
        for reference in [false, true] {
            let (_, log) = t.link(arch, reference, &[&obj], &["-dylib", "-flat_namespace"], false);
            assert!(log.contains("_missing"), "{arch} reference={reference}: {log}");
            t.link_ok(arch, reference, &[&obj], &["-dylib", "-flat_namespace", "-undefined", "dynamic_lookup"]);
        }
    }
}

#[test]
fn the_last_namespace_option_wins() {
    let Some(t) = crate::support::macos11_fixture() else { return };
    for arch in ["arm64", "x86_64"] {
        let obj = t.asm(arch, ".text\n.globl _main\n_main:ret\n");
        for reference in [false, true] {
            for (first, last, twolevel) in [("flat", "twolevel", true), ("twolevel", "flat", false)] {
                let flags = ["-dylib", &format!("-{first}_namespace"), &format!("-{last}_namespace")];
                let (image, _) = t.link_ok(arch, reference, &[&obj], &flags);
                assert_eq!(image.header_flags() & MH_TWOLEVEL != 0, twolevel, "{arch} {flags:?} reference={reference}");
            }
        }
    }
}

#[test]
fn suppress_and_warning_require_a_flat_namespace() {
    let Some(t) = crate::support::macos11_fixture() else { return };
    for arch in ["arm64", "x86_64"] {
        let obj = t.asm(arch, ".text\n.globl _main\n_main:ret\n");
        for reference in [false, true] {
            for policy in ["suppress", "warning"] {
                let (_, log) = t.link(arch, reference, &[&obj], &["-dylib", "-undefined", policy], false);
                assert!(log.contains("only valid"), "{arch} {policy} reference={reference}: {log}");
                let later_twolevel = ["-dylib", "-undefined", policy, "-flat_namespace", "-twolevel_namespace"];
                t.link(arch, reference, &[&obj], &later_twolevel, false);
                for valid in [
                    &["-undefined", policy, "-flat_namespace"][..],
                    &["-flat_namespace", "-undefined", policy],
                    &["-undefined", policy, "-undefined", "error"],
                ] {
                    t.link_ok(arch, reference, &[&obj], &[&["-dylib"], valid].concat());
                }
            }
        }
    }
}

#[test]
fn flat_namespace_aliases_are_bound_by_alias_name() {
    let Some(t) = crate::support::macos11_fixture() else { return };
    for (arch, call) in [("arm64", "bl"), ("x86_64", "callq")] {
        let source = format!(".text\n.globl _real,_main\n_real:ret\n_main:{call} _alias\nret\n.data\n.quad _alias\n");
        let obj = t.asm(arch, &source);
        for reference in [false, true] {
            for filtering in [&[][..], &["-exported_symbol", "_alias"]] {
                let aliases = ["-alias", "_middle", "_alias", "-alias", "_real", "_middle"];
                let flags = [&["-dylib", "-flat_namespace", "-undefined", "dynamic_lookup"][..], &aliases, filtering];
                let (out, _) = t.link(arch, reference, &[&obj], &flags.concat(), true);
                let binds = objdump(&["--macho", "--bind", "--lazy-bind"], &out.unwrap());
                assert!(
                    binds.lines().any(|l| l
                        .split_whitespace()
                        .collect::<Vec<_>>()
                        .windows(2)
                        .any(|w| w == ["flat-namespace", "_alias"])),
                    "{arch} {filtering:?} reference={reference}:\n{binds}"
                );
            }
        }
    }
}

/// ld64 binds a flat-namespace dylib's references to its own exported
/// commons by flat lookup, as it does a strong definition's, so every image
/// shares one copy. bald resolved them to the dylib's private copy. A common
/// that a hidden definition or hidden copy makes local stays unbound.
#[test]
fn flat_namespace_commons_are_bound_by_flat_lookup() {
    let Some(t) = crate::support::macos11_fixture() else { return };
    let source = ".text\n.globl _g\n_g:\nadrp x8, _cm@GOTPAGE\nldr x8, [x8, _cm@GOTPAGEOFF]\nret\n\
                  .data\n.globl _v\n_v: .quad _cm\n.comm _cm, 8, 3\n";
    let obj = t.asm("arm64", source);
    let (out, _) = t.link("arm64", false, &[&obj], &["-dylib", "-flat_namespace", "-no_fixup_chains"], true);
    let binds = objdump(&["--macho", "--bind"], &out.unwrap());
    let sections: Vec<_> = binds
        .lines()
        .filter(|line| line.split_whitespace().collect::<Vec<_>>().ends_with(&["flat-namespace", "_cm"]))
        .filter_map(|line| line.split_whitespace().nth(1))
        .collect();
    assert!(sections.contains(&"__got") && sections.contains(&"__data"), "{binds}");
    // A hidden definition, or a larger hidden common, leaves `_cm` local to
    // the dylib: nothing may look it up by name.
    for hidden in [".data\n.globl _cm\n.private_extern _cm\n_cm: .quad 5\n", ".private_extern _cm\n.comm _cm, 16, 3\n"]
    {
        let other = t.asm("arm64", hidden);
        let (out, _) =
            t.link("arm64", false, &[&obj, &other], &["-dylib", "-flat_namespace", "-no_fixup_chains"], true);
        let binds = objdump(&["--macho", "--bind"], &out.unwrap());
        assert!(!binds.contains("_cm"), "{hidden}: {binds}");
    }
}
