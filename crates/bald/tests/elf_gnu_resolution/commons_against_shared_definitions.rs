//! Common symbols against shared and duplicate definitions, compared with
//! GNU ld 2.44 and LLD 23.

use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::gnu_ld;
use bald_test_support_lld::{Flavor, reference_lld_path};
use std::path::PathBuf;

const SHARED_VALUE: &str = ".bss\n.globl value\n.type value,@object\n.size value,64\nvalue: .zero 64\n";

fn pairs(t: &AsmLinks) -> [[PathBuf; 2]; 2] {
    [[gnu_ld(), t.bald("ld.bfd")], [reference_lld_path(Flavor::LdLld), t.bald("ld.lld")]]
}

#[test]
fn shared_definitions_size_a_common_as_the_references_do() {
    let Some(t) = AsmLinks::ready(&[], true) else { return };
    let common = t.obj("common", ".data\n.quad value\n.comm value,4,4\n.comm neighbour,4,4\n");
    for section in [".bss", ".data"] {
        for weak in [false, true] {
            let weak = if weak { ".weak value\n" } else { "" };
            let source =
                format!("{section}\n.globl value\n{weak}.type value,@object\n.size value,64\nvalue: .zero 64\n");
            let library = t.dso(&gnu_ld(), "provider", &source);
            let initialized = section == ".data" && weak.is_empty();
            for pair in pairs(&t) {
                if initialized && pair[0] == reference_lld_path(Flavor::LdLld) {
                    // LLD allocates a 64-byte COMMON, losing the library's
                    // initial value; bald's ld.lld binds `value` to the
                    // library's definition, as GNU ld does (LLD #73693).
                    t.link_ok(&pair[1], &["entry.o", &common, &library]);
                    assert_eq!(t.symbol("value")[6], "UND", "{}", t.readelf("-sW"));
                    continue;
                }
                t.agree(&pair, &["entry.o", &common, &library], |t| t.symbol_size("value"));
            }
        }
    }
}

/// The objects use all of a COMMON, so ld.lld mode must not bind it to a
/// library's smaller initialized definition: the program's copy of that would
/// be overrun. GNU ld does bind it, and warns.
#[test]
fn a_smaller_shared_definition_keeps_the_storage_a_common_asks_for() {
    let Some(t) = AsmLinks::ready(&[], true) else { return };
    let common = t.obj("common", ".data\n.quad value\n.comm value,64,8\n");
    for size in ["", ".size value,8\n"] {
        let source = format!(".data\n.globl value\n.type value,@object\n{size}value: .quad 1\n");
        let library = t.dso(&gnu_ld(), "provider", &source);
        for as_needed in ["--no-as-needed", "--as-needed"] {
            for mode in ["-no-pie", "-pie", "-shared"] {
                for pair in pairs(&t) {
                    let observe = |t: &AsmLinks| (t.symbol_size("value"), t.symbol("value")[6] == "UND");
                    t.agree(&pair, &["entry.o", &common, mode, as_needed, &library], observe);
                    if pair[0] == reference_lld_path(Flavor::LdLld) {
                        assert_eq!(observe(&t), (64, false), "{size:?} {mode}");
                    }
                }
            }
        }
    }
}

#[test]
fn an_as_needed_shared_definition_sizes_a_common_as_the_references_do() {
    let Some(t) = AsmLinks::ready(&[], true) else { return };
    let common = t.obj("common", ".data\n.quad value\n.comm value,4,4\n");
    let library = t.dso(&gnu_ld(), "provider", SHARED_VALUE);
    for pair in pairs(&t) {
        t.agree(&pair, &["entry.o", &common, "--as-needed", &library], |t| {
            (t.symbol_size("value"), t.needs("provider.so"))
        });
    }
}

/// Only a library's data that is in force replaces a COMMON: of the kept
/// libraries with the name the first counts, and none once an object defines it.
#[test]
fn a_common_is_replaced_only_by_the_library_data_in_force() {
    let Some(t) = AsmLinks::ready(&[], true) else { return };
    let ld = gnu_ld();
    let data = ".data\n.globl value\n.type value,@object\n.size value,4\nvalue: .long 7\n";
    let function = ".text\n.globl value\n.type value,@function\n.size value,1\nvalue: ret\n";
    let function = t.dso(&ld, "function", function);
    let weak_data = t.dso(&ld, "weakdata", &data.replace(".globl", ".weak"));
    let first = t.dso(&ld, "first", data);
    let last = t.dso(&ld, "last", data);
    let common = t.obj("common", ".comm value,4,4\n");
    let weak = t.obj("weak", ".data\n.weak value\nvalue: .long 9\n");
    let check = |inputs: &[&str], last_needed: bool| {
        for linker in [ld.clone(), t.bald("ld.bfd")] {
            let mut args = vec!["entry.o"];
            args.extend(inputs);
            args.extend(["--as-needed", &last]);
            t.link_ok(&linker, &args);
            assert_eq!(t.needs("last.so"), last_needed, "{} {inputs:?}", linker.display());
        }
    };
    check(&[&first, &common], false);
    check(&[&common, &first, &common], false);
    check(&[&function, &common, &first, &common], false);
    check(&[&function, &first, &common], true);
    check(&[&weak_data, &first, &common], true);
    check(&[&first, &weak, &common], true);
    check(&[&weak, &first, &common], true);
}

/// Once a library's data has replaced a COMMON, nothing in the output defines
/// the name for an object that wants it hidden.
#[test]
fn a_hidden_reference_after_the_library_misses_the_replaced_common() {
    let Some(t) = AsmLinks::ready(&[], true) else { return };
    let library =
        t.dso(&gnu_ld(), "provider", ".data\n.globl value\n.type value,@object\n.size value,4\nvalue: .long 7\n");
    let common = t.obj("common", ".comm value,4,4\n");
    for visibility in ["hidden", "protected"] {
        let user = t.obj("user", &format!(".{visibility} value\n.data\n.quad value\n"));
        let wants = format!("{visibility} symbol `value' isn't defined");
        for linker in [gnu_ld(), t.bald("ld.bfd")] {
            for mode in ["-no-pie", "-shared"] {
                t.link_fails(&linker, &[mode, "entry.o", &library, &common, &user], &wants);
                t.link_fails(&linker, &[mode, "entry.o", &common, &library, &user], &wants);
                t.link_ok(&linker, &[mode, "entry.o", &user, &library, &common]);
                t.link_ok(&linker, &[mode, "entry.o", &library, &common, &user, &common]);
                // Such a reference before the library keeps it out.
                t.link_ok(&linker, &[mode, "entry.o", &common, &user, "--as-needed", &library]);
                assert!(!t.needs("provider.so"), "{} {mode} {visibility}", linker.display());
            }
        }
    }
}

#[test]
fn a_non_default_visibility_common_is_sized_as_the_references_do() {
    let Some(t) = AsmLinks::ready(&[], true) else { return };
    let library = t.dso(&gnu_ld(), "provider", SHARED_VALUE);
    for visibility in ["hidden", "protected", "internal"] {
        let common = t.obj("common", &format!(".comm value,4,4\n.{visibility} value\n"));
        for pair in pairs(&t) {
            t.agree(&pair, &["entry.o", &common, &library], |t| t.symbol_size("value"));
        }
    }
}

#[test]
fn a_hidden_common_referenced_by_a_dso_is_an_error() {
    let Some(t) = AsmLinks::ready(&[], true) else { return };
    let common = t.obj("common", ".comm value,4,4\n.hidden value\n");
    let library = t.dso(&gnu_ld(), "user", ".data\n.quad value\n");
    for linker in pairs(&t).iter().flatten() {
        t.link_fails(linker, &["entry.o", &common, &library], "value");
    }
}

#[test]
fn an_ignored_muldefs_duplicate_does_not_lend_its_visibility() {
    let Some(t) = AsmLinks::ready(&[], true) else { return };
    let public = t.obj("public", ".data\n.globl value\nvalue: .quad 42\n");
    let hidden = t.obj("hidden", ".data\n.globl value\n.hidden value\nvalue: .quad 99\n");
    let library = t.dso(&gnu_ld(), "user", ".data\n.quad value\n");
    for linker in [gnu_ld(), t.bald("ld.bfd")] {
        t.link_ok(&linker, &["-z", "muldefs", "-E", "entry.o", &public, &hidden, &library]);
        assert_eq!(t.symbol("value")[4..6], ["GLOBAL", "DEFAULT"], "{}", linker.display());
    }
}

/// Mold #827: an `--as-needed` library that ends up unneeded (only a weak
/// undefined reference and some COMMONs name its symbols) must stay
/// unneeded; Mold loaded it. Under GNU ld's rules it also must not size or
/// align those COMMONs, nor export them. (LLD sizes and exports them from
/// the unneeded library, which is harmless, so the LLD personality is only
/// held to leaving the library out.)
#[test]
fn mold_827_an_unneeded_as_needed_library_leaves_commons_alone() {
    let Some(t) = AsmLinks::ready(&[], true) else { return };
    let common = t.obj(
        "common",
        ".text\n.weak foo\n.globl use_commons\nuse_commons: lea x(%rip),%rax\nlea y(%rip),%rax\nlea z(%rip),%rax\ncall foo@PLT\nret\n\
         .comm x,1,1\n.comm y,1,1\n.comm z,1,1\n",
    );
    let library = t.dso(
        &gnu_ld(),
        "provider",
        ".text\n.globl foo\n.type foo,@function\nfoo: ret\n.bss\n.p2align 3\n\
         .globl x\n.type x,@object\n.size x,8\nx: .zero 8\n\
         .globl y\n.type y,@object\n.size y,8\ny: .zero 8\n\
         .globl z\n.type z,@object\n.size z,8\nz: .zero 8\n",
    );
    let args = ["entry.o", &common, "--as-needed", &library];
    t.agree(&[gnu_ld(), t.bald("ld.bfd")], &args, |t| {
        let dynsyms = t.readelf("--dyn-syms");
        let exported = ["x", "y", "z"].map(|name| dynsyms.lines().any(|line| line.ends_with(&format!(" {name}"))));
        (["x", "y", "z"].map(|name| t.symbol_size(name)), exported, t.needs("provider.so"))
    });
    t.link_ok(&t.bald("ld.lld"), &args);
    assert!(!t.needs("provider.so"));
}

/// Binutils PR 13250: GNU ld reads the libraries it loads for DT_NEEDED
/// entries after the line, reloading an --as-needed one it dropped there,
/// and their bss data still enlarges a regular COMMON. Without that the
/// library writes past the program's 4-byte copy. Initialized data there
/// would displace the COMMON, which a library missing from the line cannot.
#[test]
fn a_dt_needed_dependency_sizes_a_common_as_gnu_ld_does() {
    let Some(t) = AsmLinks::ready(&[], true) else { return };
    // The program needs `user.so` for `user`, and only `user.so` needs
    // `provider.so`.
    let common = t.obj("common", ".data\n.quad user\n.comm value,4,4\n");
    let provider = t.dso(&gnu_ld(), "provider", SHARED_VALUE);
    let user_object = t.obj("user", ".data\n.globl user\n.type user,@object\n.size user,8\nuser: .quad value\n");
    t.tool(gnu_ld(), &["-shared", "-o", "user.so", "-soname", "user.so", &user_object, &provider]);
    let pair = [gnu_ld(), t.bald("ld.bfd")];
    for line in [
        &["--as-needed", &provider, "user.so"][..],
        &["--as-needed", "user.so", &provider],
        &["user.so", "-rpath-link", "."],
    ] {
        let args = [&["entry.o", &common], line].concat();
        t.agree(&pair, &args, |t| (t.symbol_size("value"), t.needs("provider.so")));
        assert_eq!(t.symbol_size("value"), 64, "{line:?}");
    }
    t.dso(&gnu_ld(), "provider", &SHARED_VALUE.replace(".bss", ".data"));
    for linker in pair {
        t.link_fails(&linker, &["entry.o", &common, "user.so", "-rpath-link", "."], "value");
    }
}

/// Binutils PR 18720: an executable's hidden versioned definition
/// (`.symver foo,foo@FOO`) stays local when a library only defines `foo`,
/// so the library's own calls keep its `foo`; `-E` exports it. (A
/// library's reference to `foo` is an error to GNU ld, which bald exports.)
#[test]
fn a_hidden_version_is_exported_only_when_referenced() {
    let Some(t) = AsmLinks::ready(&[], true) else { return };
    let program = t.obj(
        "program",
        ".text\n.globl foo\n.type foo,@function\nfoo: ret\n.symver foo,foo@FOO\n\
         .data\n.quad bar\n",
    );
    let definer =
        t.dso(&gnu_ld(), "definer", ".text\n.globl foo,bar\n.type foo,@function\nfoo: ret\nbar: jmp foo@PLT\n");
    let exported = |t: &AsmLinks| {
        t.readelf("--dyn-syms")
            .lines()
            .filter_map(|line| line.split_whitespace().nth(7))
            .filter(|name| name.split('@').next() == Some("foo"))
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    let pair = [gnu_ld(), t.bald("ld.bfd")];
    for (args, expected) in [
        (vec!["entry.o", &program, &definer], false),
        (vec!["entry.o", &definer, &program], false),
        (vec!["-E", "entry.o", &program, &definer], true),
    ] {
        t.agree(&pair, &args, exported);
        assert_eq!(!exported(&t).is_empty(), expected, "{args:?}: {}", t.readelf("--dyn-syms"));
    }
}

/// A large batch of misses still has to find a single hidden definition
/// or a TLS mismatch. Weak references alone require neither diagnostic.
#[test]
fn library_reference_batches_keep_visibility_and_tls_checks() {
    use std::fmt::Write as _;
    let Some(t) = AsmLinks::ready(&[], true) else { return };
    let mut source = String::from(".data\n");
    for i in 0..1024 {
        writeln!(source, ".weak unused{i}\n.quad unused{i}").unwrap();
    }
    let weak = t.dso(&gnu_ld(), "weak", &source);
    source.push_str(".quad value\n");
    let strong = t.dso(&gnu_ld(), "strong", &source);
    let common = t.obj("common", ".comm value,4,4\n.hidden value\n");
    let hidden = t.obj("hidden", ".data\n.globl value\n.hidden value\nvalue: .quad 1\n");
    let tls =
        t.obj("tls", ".section .tdata,\"awT\",@progbits\n.globl value\n.type value,@tls_object\nvalue: .quad 1\n");
    for linker in [gnu_ld(), t.bald("ld.bfd")] {
        t.link_ok(&linker, &["entry.o", &common, &weak]);
        for definition in [&common, &hidden, &tls] {
            t.link_fails(&linker, &["entry.o", definition, &strong], "value");
        }
    }
}

/// A weak variable of an earlier library takes the place of a COMMON only for code that needs a copy of it. GNU ld
/// leaves a word or a distance in writable data to the loader, and keeps the COMMON for it.
#[test]
fn a_weak_library_variable_replaces_a_common_only_where_code_needs_a_copy() {
    let Some(t) = AsmLinks::ready(&[], true) else { return };
    let library =
        t.dso(&gnu_ld(), "provider", ".data\n.weak value\n.type value,@object\n.size value,4\nvalue: .long 5\n");
    for (used, copied) in [
        (".text\nmov value(%rip),%eax", true),
        (".section .rodata\n.long value-.", true),
        (".text\nmov value@GOTPCREL(%rip),%rax", false),
        (".data\n.quad value", false),
        (".data\n.long value-.", false),
        (".data\n.quad value-.", false),
    ] {
        let common = t.obj("common", &format!("{used}\n.comm value,16,16\n"));
        for mode in ["-no-pie", "-pie"] {
            let pair = [gnu_ld(), t.bald("ld.bfd")];
            let observe = |t: &AsmLinks| (t.readelf("-rW").contains("COPY"), t.symbol_size("value"));
            t.agree(&pair, &[mode, &library, "entry.o", &common], observe);
            assert_eq!(observe(&t), (copied, 16), "{used} {mode}");
        }
    }
}
