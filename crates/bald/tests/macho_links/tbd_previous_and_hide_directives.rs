//! `$ld$install_name$`, `$ld$previous$`, `$ld$hide$` and `$ld$add$` stub
//! symbols: which libraries load, which ordinals the bindings name and
//! which links succeed, across their version endpoints, as in ld64.lld.

use crate::dylib_link_fixture::{ARCHES, DylibLinks};
use bald_test_support_base::bald_executable;
use bald_test_support_macho::macho::{ld64, llvm_tool};
use std::ffi::OsStr;
use std::path::Path;

/// `llvm-objdump --macho option` of `path`, which must succeed.
fn objdump(option: &str, path: &Path) -> String {
    let output = llvm_tool("llvm-objdump").args(["--macho", option]).arg(path).output().unwrap();
    assert!(output.status.success(), "llvm-objdump {option}: {}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8_lossy(&output.stdout).into_owned()
}

/// The install names the image loads, without its own.
fn libraries(path: &Path) -> Vec<String> {
    objdump("--dylibs-used", path)
        .lines()
        .skip(1)
        .filter(|line| !line.contains("image-"))
        .map(|line| line.trim().split(" (compatibility").next().unwrap().to_owned())
        .collect()
}

/// The last two words (library and symbol) of each bind of a name in `names`.
fn binds(path: &Path, names: &[&str]) -> Vec<Vec<String>> {
    objdump("--bind", path)
        .lines()
        .filter(|line| names.iter().any(|name| line.trim_end().ends_with(name)))
        .map(|line| {
            let words: Vec<&str> = line.split_whitespace().collect();
            words[words.len().saturating_sub(2)..].iter().map(|word| (*word).to_owned()).collect()
        })
        .collect()
}

fn exports(arch: &str, symbols: &str) -> String {
    format!("exports:\n  - targets: [ {arch}-macos ]\n    symbols: [ {symbols} ]\n")
}

#[test]
fn directives_at_version_endpoints_keep_libraries_and_ordinals() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let caller = t.cc(arch, ".data\n.globl _pointer\n_pointer:.quad _value\n");
        for directive in [
            "$ld$install_name$os11.0$/renamed",
            "$ld$previous$/prior$2.0$1$11.0$12.0$_value$",
            "$ld$previous$/prior$2.0$1$11.0$12.0$$",
        ] {
            let stub = t.stub(arch, "directives", &exports(arch, &format!("_value, \"{directive}\"")));
            for version in ["10.15", "11.0", "11.1", "12.0"] {
                let flags = ["-no_fixup_chains", "-platform_version", "macos", version, version];
                let [reference, bald] = [true, false].map(|reference| {
                    let path = t.link(arch, &[&caller, &stub], &flags, reference, false);
                    (libraries(&path), binds(&path, &["_value"]))
                });
                assert_eq!(bald, reference, "{arch} {directive} {version}");
            }
        }
    }
}

#[test]
fn previous_provider_fulfils_only_referenced_explicit_linkage() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let stub =
            t.stub(arch, "original", &exports(arch, "_value, _other, \"$ld$previous$/prior$2.0$1$11.0$12.0$_value$\""));
        let stub_path = stub.to_str().unwrap();
        for redirected in [false, true] {
            for ordinary in [false, true] {
                let caller = t.cc(
                    arch,
                    &format!(
                        ".data\n.globl _pointer\n_pointer:.quad {}\n.quad {}\n",
                        if redirected { "_value" } else { "0" },
                        if ordinary { "_other" } else { "0" }
                    ),
                );
                for needed in [false, true] {
                    for dead_strip in [false, true] {
                        let mut flags = Vec::new();
                        if needed {
                            flags.extend(["-needed_library", stub_path]);
                        }
                        if dead_strip {
                            flags.push("-dead_strip");
                        }
                        let mut expected = Vec::new();
                        if !redirected || ordinary || needed {
                            expected.push("/original");
                        }
                        if redirected {
                            expected.push("/prior");
                        }
                        for reference in [true, false] {
                            let path = t.link(arch, &[&caller, &stub], &flags, reference, false);
                            assert_eq!(
                                libraries(&path),
                                expected,
                                "{arch} redirected={redirected} ordinary={ordinary} needed={needed} \
                                 dead_strip={dead_strip} reference={reference}"
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn previous_provider_identity_survives_shared_install_names() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let original =
            t.stub(arch, "original", &exports(arch, "_value, \"$ld$previous$/prior$2.0$1$11.0$12.0$_value$\""));
        let prior = t.stub(arch, "prior", &exports(arch, "_value, _other"));
        for symbol in ["_value", "_other"] {
            let caller = t.cc(arch, &format!(".data\n.globl _pointer\n_pointer:.quad {symbol}\n"));
            for earlier in [false, true] {
                let inputs = if earlier { [&original, &prior] } else { [&prior, &original] };
                let expected: &[&str] = match (earlier, symbol) {
                    (true, "_value") => &["/prior"],
                    (true, _) => &["/original", "/prior"],
                    (false, _) => &["/prior", "/original"],
                };
                for reference in [true, false] {
                    let path = t.link(arch, &[&caller, inputs[0], inputs[1]], &[], reference, false);
                    assert_eq!(libraries(&path), expected, "{arch} {symbol} earlier={earlier} reference={reference}");
                }
            }
        }
    }
}

#[test]
fn hide_add_weak_and_malformed_directives_match_reference() {
    let Some(t) = DylibLinks::with_tools() else { return };
    let out = t.path("forms.dylib");
    for arch in ARCHES {
        let caller = t.cc(arch, ".data\n.globl _pointer\n_pointer:.quad _value\n");
        for (directive, ordinary) in [
            ("$ld$hide$os11.0$_value", true),
            ("$ld$add$os11.0$_value", false),
            ("$ld$hide$osnotaversion$_value", true),
            ("$ld$previous$/old$x$1$11$12$_value$", true),
        ] {
            let names = format!("{}\"{directive}\"", if ordinary { "_value, " } else { "" });
            let stub = t.stub(arch, "forms", &exports(arch, &names));
            for version in ["10.15", "11.0", "12.0"] {
                let args: Vec<&OsStr> = ["-arch", arch, "-dylib", "-platform_version", "macos", version, version]
                    .map(OsStr::new)
                    .into_iter()
                    .chain([caller.as_os_str(), stub.as_os_str(), OsStr::new("-o"), out.as_os_str()])
                    .collect();
                let statuses = [ld64(), bald_executable()].map(|linker| t.run(&linker, &args, false).status.success());
                if directive.starts_with("$ld$add$") && version == "11.0" {
                    // Pinned LLD ignores add; Bald implements the ld64 directive.
                    assert_eq!(statuses, [false, true], "{arch} {directive} {version}");
                } else {
                    assert_eq!(statuses[0], statuses[1], "{arch} {directive} {version}");
                }
            }
        }
        for weak in [false, true] {
            let directive = "\"$ld$previous$/prior$2$1$11$12$_value$\"";
            let body = if weak {
                format!(
                    "exports:\n  - targets: [ {arch}-macos ]\n    symbols: [ {directive} ]\n    weak-symbols: [ _value ]\n"
                )
            } else {
                exports(arch, &format!("{directive}, _value"))
            };
            let stub = t.stub(arch, "weak-previous", &body);
            let [reference, bald] = [true, false].map(|reference| {
                let path = t.link(arch, &[&caller, &stub], &["-no_fixup_chains"], reference, false);
                objdump("--bind", &path)
                    .lines()
                    .filter(|line| line.contains("_value"))
                    .map(|line| line.split_whitespace().skip(3).collect::<Vec<_>>().join(" "))
                    .collect::<Vec<_>>()
            });
            assert_eq!(bald, reference, "{arch} weak={weak}");
        }
    }
}

#[test]
fn inlined_directives_preserve_umbrella_ownership() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let caller = t.cc(arch, ".data\n.globl _pointer\n_pointer:.quad _value,_own\n");
        for directive in ["$ld$install_name$os11$/changed-sub", "$ld$previous$/prior$2$1$11$12$_value$"] {
            let parent = t.stub(
                arch,
                "umbrella",
                &format!(
                    "reexported-libraries:\n  - targets: [ {arch}-macos ]\n    libraries: [ /private/sub ]\n{}",
                    exports(arch, "_own")
                ),
            );
            let text = std::fs::read_to_string(&parent).unwrap();
            let sub = format!(
                "--- !tapi-tbd\ntbd-version: 4\ntargets: [ {arch}-macos ]\ninstall-name: /private/sub\n{}    \
                 weak-symbols: [ _value ]\n...\n",
                exports(arch, &format!("\"{directive}\""))
            );
            std::fs::write(&parent, text.strip_suffix("...\n").unwrap().to_owned() + &sub).unwrap();
            for version in ["10.15", "11.0", "12.0"] {
                let flags = ["-no_fixup_chains", "-platform_version", "macos", version, version];
                let [reference, bald] = [true, false].map(|reference| {
                    let mut rows =
                        binds(&t.link(arch, &[&caller, &parent], &flags, reference, false), &["_value", "_own"]);
                    rows.sort();
                    rows
                });
                assert_eq!(bald, reference, "{arch} {directive} {version}");
            }
        }
    }
}

/// A second stub document installed as `/<name>`, listing `contents`.
fn document(arch: &str, name: &str, contents: &str) -> String {
    format!("--- !tapi-tbd\ntbd-version: 4\ntargets: [ {arch}-macos ]\ninstall-name: /{name}\n{contents}")
}

#[test]
fn directives_of_an_inlined_document_act_on_its_exports_only() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let caller = t.cc(arch, ".data\n.globl _pointer\n_pointer:.quad _foo\n");
        for directive in ["$ld$hide$os11.0$_foo", "$ld$previous$/prior$2.0$1$10.0$12.0$_foo$"] {
            let sibling = document(arch, "unrelated", &exports(arch, &format!("_zz, \"{directive}\"")));
            let stub = t.stub(arch, "scoped", &format!("{}{sibling}", exports(arch, "_foo, _bar")));
            let [reference, bald] = [true, false].map(|reference| {
                let path = t.link(arch, &[&caller, &stub], &["-no_fixup_chains"], reference, false);
                (libraries(&path), binds(&path, &["_foo"]))
            });
            assert_eq!(bald.1, [["/scoped", "_foo"]], "{arch} {directive}");
            assert_eq!(bald, reference, "{arch} {directive}");
        }
    }
}

/// A public library inlined in an umbrella's stub is linked by its own name,
/// so a name the umbrella hides or moved still binds to it.
#[test]
fn an_umbrella_does_not_hide_names_of_its_public_libraries() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let caller = t.cc(arch, ".data\n.globl _pointer\n_pointer:.quad _foo\n");
        for directive in ["$ld$hide$os11.0$_foo", "$ld$previous$/prior$2.0$1$10.0$10.5$_foo$"] {
            let reexports = format!(
                "reexported-libraries:\n  - targets: [ {arch}-macos ]\n    libraries: [ /usr/lib/libsub.dylib ]\n"
            );
            let umbrella = exports(arch, &format!("_bar, \"{directive}\""));
            let sub = document(arch, "usr/lib/libsub.dylib", &exports(arch, "_foo"));
            let stub = t.stub(arch, "umbrella", &format!("{reexports}{umbrella}{sub}"));
            let [reference, bald] = [true, false].map(|reference| {
                binds(&t.link(arch, &[&caller, &stub], &["-no_fixup_chains"], reference, false), &["_foo"])
            });
            assert_eq!(bald, [["libsub", "_foo"]], "{arch} {directive}");
            assert_eq!(bald, reference, "{arch} {directive}");
        }
    }
}

/// A name only an inlined library that nothing re-exports lists is not the
/// stub's to offer, under that library's previous name or any other.
#[test]
fn directives_of_an_unreachable_document_add_no_library() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let caller = t.cc(arch, ".data\n.globl _pointer\n_pointer:.quad _foo,_bar\n");
        let previous = "_foo, \"$ld$previous$/prior$2.0$1$10.0$14.0$_foo$\"";
        let sibling = document(arch, "unrelated", &exports(arch, previous));
        let stub = t.stub(arch, "plain", &format!("{}{sibling}", exports(arch, "_bar")));
        let [reference, bald] = [true, false].map(|reference| {
            let flags = ["-no_fixup_chains", "-undefined", "dynamic_lookup"];
            libraries(&t.link(arch, &[&caller, &stub], &flags, reference, false))
        });
        assert_eq!(bald, reference, "{arch}");
    }
}

#[test]
fn thread_local_kinds_stay_with_the_document_listing_them() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let (got, tlv) = if arch == "arm64" {
            (
                "adrp x0, _val@GOTPAGE\nldr x0, [x0, _val@GOTPAGEOFF]",
                "adrp x0, _val@TLVPPAGE\nldr x0, [x0, _val@TLVPPAGEOFF]",
            )
        } else {
            ("movq _val@GOTPCREL(%rip), %rax", "movq _val@TLVP(%rip), %rdi")
        };
        let thread_local = format!("exports:\n  - targets: [ {arch}-macos ]\n    thread-local-symbols: [ _val ]\n");
        // An unrelated document's thread-local `_val` leaves the library's
        // own `_val` an ordinary symbol.
        let unrelated =
            t.stub(arch, "plain", &format!("{}{}", exports(arch, "_val"), document(arch, "other", &thread_local)));
        // The library's own `_val` outranks a re-exported thread-local one.
        let reexports = format!("reexported-libraries:\n  - targets: [ {arch}-macos ]\n    libraries: [ /sub ]\n");
        let merged = t.stub(
            arch,
            "merged",
            &format!("{reexports}{}{}", exports(arch, "_val"), document(arch, "sub", &thread_local)),
        );
        for (stub, code, success) in [(&unrelated, got, true), (&merged, tlv, false)] {
            let caller = t.cc(arch, &format!(".text\n.globl _f\n_f:\n{code}\nret\n"));
            for reference in [true, false] {
                t.link_expecting(arch, &[&caller, stub], &[], reference, false, success);
            }
        }
    }
}
