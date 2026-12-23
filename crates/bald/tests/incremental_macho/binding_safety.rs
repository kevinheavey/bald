#![cfg(unix)]
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_macho::image::read_at_vmaddr;
use bald_test_support_macho::macho::{Md, assert_success, have_tools, objdump, sym_addr};
use std::path::{Path, PathBuf};
use std::process::Command;

struct Project {
    t: Md,
    arch: &'static str,
    chained: bool,
}
impl Project {
    fn new(arch: &'static str, chained: bool) -> Self {
        Self { t: Md::new(), arch, chained }
    }
    fn with_entry(arch: &'static str, chained: bool, data: &str) -> Self {
        let p = Self::new(arch, chained);
        p.object("entry", &(p.function("entry", 0, false, false) + data));
        p
    }
    fn object(&self, name: &str, source: &str) {
        self.t.cc_for(
            &format!("{}-apple-macos14", self.arch),
            &format!("{name}.s"),
            &(source.to_owned() + "\n.subsections_via_symbols\n"),
        );
    }
    fn function(&self, name: &str, value: u32, weak: bool, hidden: bool) -> String {
        format!(
            ".text\n.globl _{name}\n{}{}_{name}: {}\n",
            if weak { format!(".weak_definition _{name}\n") } else { String::new() },
            if hidden { format!(".private_extern _{name}\n") } else { String::new() },
            if self.arch == "arm64" { format!("mov w0,#{value}\nret") } else { format!("mov ${value},%eax; retq") }
        )
    }
    fn link(&self, inputs: &[&str], fresh: bool) -> (PathBuf, String) {
        let (output, result) = self.try_link(inputs, fresh);
        assert_success(&result, "binding safety link");
        (output, String::from_utf8_lossy(&result.stderr).into_owned())
    }
    fn try_link(&self, inputs: &[&str], fresh: bool) -> (PathBuf, std::process::Output) {
        let directory = self.t.path(if fresh { "fresh" } else { "cached" });
        std::fs::create_dir_all(&directory).unwrap();
        let output = directory.join("app.dylib");
        let result = Command::new(bald_executable())
            .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
            .args(bald_test_support_incremental::dylib_args(self.arch, "14", "/bindings.dylib"))
            .arg(if self.chained { "-fixup_chains" } else { "-no_fixup_chains" })
            .args(inputs.iter().map(|name| self.t.path(name)))
            .arg("-o")
            .arg(&output)
            .env("BALD_CACHE", if fresh { PathBuf::from("0") } else { self.t.path("cache") })
            .output()
            .unwrap();
        (output, result)
    }
    fn function_value(&self, image: &Path, name: &str) -> u32 {
        let data = std::fs::read(image).unwrap();
        bald_test_support_incremental::constant_return_value(sym_addr(image, name), self.arch == "arm64", |address| {
            read_at_vmaddr(&data, address, 8).unwrap().to_vec()
        })
    }
}
fn pointer(image: &Path, name: &str) -> u64 {
    u64::from_le_bytes(
        read_at_vmaddr(&std::fs::read(image).unwrap(), sym_addr(image, name), 8).unwrap().try_into().unwrap(),
    )
}
fn rebased(image: &Path, name: &str) -> bool {
    let address = sym_addr(image, name);
    objdump(&["--macho", "--rebase"], image).lines().any(|line| {
        line.split_whitespace()
            .any(|word| word.strip_prefix("0x").and_then(|word| u64::from_str_radix(word, 16).ok()) == Some(address))
    })
}
fn patched(log: &str) {
    assert!(log.contains("patch-link:"), "{log}");
}

#[test]
fn new_weak_copies_obey_current_link_order() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        for chained in [false, true] {
            for hidden in [false, true] {
                for earlier in [false, true] {
                    let p = Project::with_entry(arch, chained, "");
                    p.object("a", &p.function("other", 0, false, false));
                    p.object("b", &p.function("foo", 41, true, hidden));
                    let inputs = if earlier { ["entry.o", "a.o", "b.o"] } else { ["entry.o", "b.o", "a.o"] };
                    p.link(&inputs, false);
                    for value in [42, 43] {
                        p.object(
                            "a",
                            &(p.function("other", value, false, false) + &p.function("foo", value, true, hidden)),
                        );
                        let (cached, log) = p.link(&inputs, false);
                        let (fresh, _) = p.link(&inputs, true);
                        let expected = if earlier { value } else { 41 };
                        assert_eq!(p.function_value(&fresh, "_foo"), expected);
                        assert_eq!(
                            p.function_value(&cached, "_foo"),
                            expected,
                            "{arch}, hidden={hidden}, earlier={earlier}: {log}"
                        );
                        // Later new losing copies and unchanged selection on
                        // subsequent body edits must retain the patch path.
                        if !earlier || value == 43 {
                            patched(&log);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn making_a_section_definition_absolute_updates_unchanged_consumers() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        for chained in [false, true] {
            let p = Project::with_entry(arch, chained, ".data\n.globl _ptr\n_ptr: .quad _foo\n");
            p.object("a", &(p.function("other", 0, false, false) + ".data\n.globl _foo\n_foo: .quad 7\n"));
            let inputs = ["entry.o", "a.o"];
            p.link(&inputs, false);
            p.object("a", &(p.function("other", 1, false, false) + ".globl _foo\n.set _foo,42\n"));
            let (cached, log) = p.link(&inputs, false);
            let (fresh, _) = p.link(&inputs, true);
            assert_eq!(pointer(&fresh, "_ptr"), 42);
            assert_eq!(pointer(&cached, "_ptr"), 42, "{log}");
            if !chained {
                assert!(!rebased(&cached, "_ptr"));
            }
        }
    }
}

#[test]
fn existing_losing_weak_copies_keep_archive_body_edits_patchable() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        for chained in [false, true] {
            let p = Project::with_entry(arch, chained, ".data\n.quad _keep\n");
            p.object("a", &(p.function("foo", 99, true, false) + &p.function("bar", 199, true, false)));
            p.object(
                "b",
                &(p.function("foo", 41, false, false)
                    + &p.function("bar", 42, false, false)
                    + &p.function("keep", 43, false, false)),
            );
            p.t.archive("libb.a", &[&p.t.path("b.o")]);
            let inputs = ["entry.o", "a.o", "libb.a"];
            p.link(&inputs, false);
            p.object("a", &(p.function("foo", 100, true, false) + &p.function("bar", 200, true, false)));
            let (cached, log) = p.link(&inputs, false);
            let (fresh, _) = p.link(&inputs, true);
            assert_eq!(p.function_value(&cached, "_foo"), 41, "{log}");
            assert_eq!(p.function_value(&fresh, "_foo"), 41);
            assert_eq!(p.function_value(&cached, "_bar"), 42, "{log}");
            assert_eq!(p.function_value(&fresh, "_bar"), 42);
            patched(&log);
        }
    }
}

#[test]
fn absolute_definitions_becoming_sections_record_future_rebases() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        let p = Project::with_entry(arch, false, ".data\n.space 64\n");
        p.object("a", &(p.function("other", 0, false, false) + ".globl _foo\n.set _foo,42\n"));
        p.object("b", ".data\n.globl _ptr\n_ptr: .quad 0\n");
        let inputs = ["entry.o", "a.o", "b.o"];
        p.link(&inputs, false);
        p.object("a", &(p.function("other", 1, false, false) + ".data\n.globl _foo\n_foo: .quad 42\n"));
        patched(&p.link(&inputs, false).1);
        p.object("b", ".data\n.globl _ptr\n_ptr: .quad _foo\n");
        let (cached, log) = p.link(&inputs, false);
        patched(&log);
        let (fresh, _) = p.link(&inputs, true);
        assert!(rebased(&fresh, "_ptr"));
        assert!(rebased(&cached, "_ptr"), "missing ASLR rebase: {log}");
        assert_eq!(pointer(&cached, "_ptr"), sym_addr(&cached, "_foo"));
    }
}

#[test]
fn a_promoted_strong_definition_keeps_winning_without_full_links() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        for chained in [false, true] {
            for hidden in [false, true] {
                let p = Project::with_entry(arch, chained, "");
                p.object("a", &p.function("other", 0, false, false));
                p.object("b", &p.function("foo", 41, true, hidden));
                let inputs = ["entry.o", "a.o", "b.o"];
                p.link(&inputs, false);
                p.object("b", &p.function("foo", 42, false, hidden));
                patched(&p.link(&inputs, false).1);
                p.object("a", &(p.function("other", 1, false, false) + &p.function("foo", 99, true, hidden)));
                let (cached, log) = p.link(&inputs, false);
                patched(&log);
                let (fresh, _) = p.link(&inputs, true);
                assert_eq!(p.function_value(&cached, "_foo"), 42);
                assert_eq!(p.function_value(&fresh, "_foo"), 42);
            }
        }
    }
}

#[test]
fn weak_copies_losing_to_absolute_definitions_keep_absolute_fixups() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        for value in [0, 42] {
            let p = Project::with_entry(arch, false, ".data\n.space 64\n");
            p.object("a", &p.function("other", 0, false, false));
            p.object("b", &format!(".globl _foo\n.set _foo,{value}\n"));
            let inputs = ["entry.o", "a.o", "b.o"];
            p.link(&inputs, false);
            p.object(
                "a",
                &(p.function("other", 1, false, false)
                    + &p.function("foo", 99, true, true)
                    + ".data\n.globl _ptr\n_ptr: .quad _foo\n"),
            );
            let (cached, log) = p.link(&inputs, false);
            let (fresh, _) = p.link(&inputs, true);
            assert_eq!(pointer(&fresh, "_ptr"), value);
            assert!(!rebased(&fresh, "_ptr"), "fresh absolute value must not slide");
            assert_eq!(pointer(&cached, "_ptr"), value, "{log}");
            assert!(!rebased(&cached, "_ptr"), "an absolute value must not slide: {log}");
            patched(&log);
        }
    }
}

#[test]
fn strong_names_sharing_weak_addresses_keep_their_own_strength() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        for chained in [false, true] {
            let p = Project::with_entry(arch, chained, ".data\n.space 64\n.globl _ptr\n_ptr: .quad _foo\n");
            p.object("a", ".data\n.globl _foo\n.private_extern _foo\n.weak_definition _foo\n_foo: .quad 41\n");
            let b = ".data\n.globl _foo,_alias\n.private_extern _foo,_alias\n.weak_definition _alias\n_foo:\n_alias: .quad ";
            p.object("b", &(b.to_owned() + "42\n"));
            let inputs = ["entry.o", "a.o", "b.o"];
            p.link(&inputs, false);
            p.object("b", &(b.to_owned() + "43\n.weak_definition _foo\n"));
            let (cached, log) = p.link(&inputs, false);
            let (fresh, _) = p.link(&inputs, true);
            // Both copies are hidden, so there are no dyld weak binds.
            let value = |image: &Path| {
                let target = pointer(image, "_ptr") & ((1 << 36) - 1);
                u64::from_le_bytes(
                    read_at_vmaddr(&std::fs::read(image).unwrap(), target, 8).unwrap().try_into().unwrap(),
                )
            };
            assert_eq!(value(&fresh), 41);
            assert_eq!(value(&cached), 41, "{arch}: {log}");
        }
    }
}

#[test]
fn a_changed_user_keeps_the_recorded_common_address() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        for redeclare in [false, true] {
            let common = ".comm _foo,8,3\n";
            let p = Project::with_entry(arch, false, common);
            let user = |addend| {
                let declaration = if redeclare { common } else { "" };
                p.object("a", &format!("{declaration}.data\n.globl _ptr\n_ptr: .quad _foo+{addend}\n"));
            };
            let inputs = ["entry.o", "a.o"];
            user(0);
            let (original, _) = p.link(&inputs, false);
            let address = sym_addr(&original, "_foo");
            assert_eq!(pointer(&original, "_ptr"), address);
            user(4);
            let (cached, log) = p.link(&inputs, false);
            patched(&log);
            assert_eq!(sym_addr(&cached, "_foo"), address);
            assert_eq!(pointer(&cached, "_ptr"), address + 4, "{arch} redeclare={redeclare}");
        }
    }
}

#[test]
fn removing_the_last_common_definition_diagnoses_unchanged_users() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        for chained in [false, true] {
            let p = Project::with_entry(arch, chained, ".data\n.space 64\n.globl _ptr\n_ptr: .quad _foo\n");
            p.object("a", &(p.function("other", 0, false, false) + ".comm _foo,8,3\n"));
            let inputs = ["entry.o", "a.o"];
            p.link(&inputs, false);
            p.object("a", &p.function("other", 1, false, false));
            let (_, cached) = p.try_link(&inputs, false);
            let (_, fresh) = p.try_link(&inputs, true);
            assert!(!fresh.status.success());
            assert!(
                !cached.status.success(),
                "missing undefined-symbol error: {}",
                String::from_utf8_lossy(&cached.stderr)
            );
            assert!(String::from_utf8_lossy(&cached.stderr).contains("undefined symbol"));
        }
    }
}

#[test]
fn absolute_definitions_ignore_section_only_weak_attributes() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        for chained in [false, true] {
            for order in [false, true] {
                let p = Project::with_entry(arch, chained, ".data\n.space 64\n.globl _ptr\n_ptr: .quad _foo\n");
                p.object("a", &p.function("other", 0, false, false));
                p.object("b", ".globl _foo\n.weak_definition _foo\n.set _foo,43\n");
                let inputs = if order { ["entry.o", "b.o", "a.o"] } else { ["entry.o", "a.o", "b.o"] };
                p.link(&inputs, false);
                p.object(
                    "a",
                    &(p.function("other", 1, false, false)
                        + ".data\n.globl _foo\n.weak_definition _foo\n.private_extern _foo\n_foo: .quad 44\n"),
                );
                let (cached, log) = p.link(&inputs, false);
                let (fresh, _) = p.link(&inputs, true);
                assert_eq!(pointer(&fresh, "_ptr"), 43, "absolute definition must win regardless of input order");
                assert_eq!(pointer(&cached, "_ptr"), 43, "{log}");
                if !chained {
                    assert!(!rebased(&cached, "_ptr"));
                }
                patched(&log);
                // Turning an absolute copy into another strong absolute
                // definition is a duplicate even with N_WEAK_DEF set before.
                p.object("a", ".globl _foo\n.set _foo,43\n");
                let (_, cached) = p.try_link(&inputs, false);
                let (_, fresh) = p.try_link(&inputs, true);
                assert!(!fresh.status.success());
                assert!(!cached.status.success());
            }
        }
    }
}

#[test]
fn common_proofs_follow_other_patches_and_archive_retirement() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        for chained in [false, true] {
            let p =
                Project::with_entry(arch, chained, ".data\n.space 64\n.globl _ptr\n_ptr: .quad _foo\n.quad _keeper\n");
            p.object("a", &p.function("other", 0, false, false));
            p.object("b", ".comm _foo,8,3\n");
            p.object("keep", &p.function("keeper", 0, false, false));
            let archive = || {
                let path = p.t.path("lib.a");
                let _ = std::fs::remove_file(&path);
                path
            };
            p.t.archive(archive().to_str().unwrap(), &[&p.t.path("b.o"), &p.t.path("keep.o")]);
            let inputs = ["entry.o", "a.o", "lib.a"];
            p.link(&inputs, false);
            p.object("a", &p.function("other", 1, false, false));
            patched(&p.link(&inputs, false).1);
            p.t.archive(archive().to_str().unwrap(), &[&p.t.path("keep.o")]);
            let (_, cached) = p.try_link(&inputs, false);
            let (_, fresh) = p.try_link(&inputs, true);
            assert!(!fresh.status.success());
            assert!(!cached.status.success(), "retired common provider: {}", String::from_utf8_lossy(&cached.stderr));
        }
    }
}

#[test]
fn removing_suppressed_common_declarations_keeps_patching() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        let p = Project::with_entry(arch, false, ".data\n.space 64\n.globl _ptr\n_ptr: .quad _foo\n");
        p.object("a", &(p.function("other", 0, false, false) + ".comm _foo,8,3\n"));
        p.object("b", ".data\n.globl _foo\n_foo: .quad 42\n");
        let inputs = ["entry.o", "a.o", "b.o"];
        p.link(&inputs, false);
        p.object("a", &p.function("other", 1, false, false));
        let (cached, log) = p.link(&inputs, false);
        patched(&log);
        let target = pointer(&cached, "_ptr");
        assert_eq!(read_at_vmaddr(&std::fs::read(cached).unwrap(), target, 8).unwrap(), 42u64.to_le_bytes());
    }
}

#[test]
fn absolute_weak_bits_do_not_export_private_definitions() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        for chained in [false, true] {
            let p = Project::with_entry(arch, chained, ".data\n.space 64\n.globl _ptr\n_ptr: .quad _foo\n");
            p.object("a", &p.function("other", 0, false, false));
            p.object("b", ".globl _foo\n.private_extern _foo\n.weak_definition _foo\n.set _foo,43\n");
            let inputs = ["entry.o", "a.o", "b.o"];
            let (initial, _) = p.link(&inputs, false);
            assert!(!objdump(&["--macho", "--exports-trie"], &initial).contains("_foo"));
            p.object("a", &p.function("other", 1, false, false));
            let (cached, log) = p.link(&inputs, false);
            patched(&log);
            let (fresh, _) = p.link(&inputs, true);
            for image in [cached, fresh] {
                assert_eq!(pointer(&image, "_ptr"), 43);
                assert!(!objdump(&["--macho", "--exports-trie"], &image).contains("_foo"));
            }
        }
    }
}

#[test]
fn new_common_definitions_replace_previous_imports() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        let p = Project::new(arch, false);
        p.object("provider", ".data\n.globl _foo\n_foo: .quad 41\n");
        Command::new(bald_executable())
            .args([
                "--no-fork",
                "-dylib",
                "-arch",
                arch,
                "-platform_version",
                "macos",
                "14",
                "14",
                "-no_fixup_chains",
                "-install_name",
                "/provider.dylib",
            ])
            .arg(p.t.path("provider.o"))
            .arg("-o")
            .arg(p.t.path("provider.dylib"))
            .env("BALD_CACHE", "0")
            .checked_output();
        p.object(
            "entry",
            &(p.function("entry", 0, false, false) + ".data\n.space 64\n.globl _ptr\n_ptr: .quad _foo\n"),
        );
        p.object("a", &p.function("other", 0, false, false));
        let inputs = ["entry.o", "a.o", "provider.dylib"];
        p.link(&inputs, false);
        p.object("a", &(p.function("other", 1, false, false) + ".comm _foo,8,3\n"));
        let (cached, log) = p.link(&inputs, false);
        let (fresh, _) = p.link(&inputs, true);
        assert!(rebased(&fresh, "_ptr"));
        assert!(rebased(&cached, "_ptr"), "new common still binds to a dylib: {log}");
        assert_ne!(pointer(&cached, "_ptr"), 0);
    }
}

fn dead_strip_archive_link(p: &Project, fresh: bool) -> (PathBuf, String) {
    let directory = p.t.path(if fresh { "fresh" } else { "cached" });
    std::fs::create_dir_all(&directory).unwrap();
    let output = directory.join("app.dylib");
    let result = Command::new(bald_executable())
        .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
        .arg("-dead_strip")
        .args(bald_test_support_incremental::dylib_args(p.arch, "14", "/bindings.dylib"))
        .arg(if p.chained { "-fixup_chains" } else { "-no_fixup_chains" })
        .args(["entry.o", "libb.a", "a.o"].map(|name| p.t.path(name)))
        .arg("-o")
        .arg(&output)
        .env("BALD_CACHE", if fresh { PathBuf::from("0") } else { p.t.path("cache") })
        .checked_output();
    (output, String::from_utf8_lossy(&result.stderr).into_owned())
}

#[test]
fn new_weak_copies_of_dead_archive_definitions_require_replanning() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        for chained in [false, true] {
            for (old_weak, old_existing_copy) in [(false, false), (false, true), (true, false)] {
                let p = Project::new(arch, chained);
                p.object("entry", ".data\n.globl _root\n_root: .quad _keep\n");
                p.object(
                    "a",
                    &(p.function("other", 0, false, false)
                        + &if old_existing_copy { p.function("foo", 98, true, true) } else { String::new() }
                        + ".data\n.globl _ptr\n_ptr: .quad 0\n"),
                );
                p.object("b", &(p.function("foo", 41, old_weak, true) + &p.function("keep", 43, false, false)));
                p.t.archive("libb.a", &[&p.t.path("b.o")]);
                let (initial, _) = dead_strip_archive_link(&p, false);
                // _keep extracts the archive member; its private, unreferenced
                // _foo atom has no placement or recorded runtime address.
                assert!(!objdump(&["--macho", "--syms"], &initial).contains("_foo"));
                p.object(
                    "a",
                    &(p.function("other", 1, false, false)
                        + &p.function("foo", 99, true, true)
                        + ".data\n.globl _ptr\n_ptr: .quad _foo\n"),
                );
                let (cached, log) = dead_strip_archive_link(&p, false);
                let (fresh, _) = dead_strip_archive_link(&p, true);
                assert!(log.contains("fast relink declined:"), "{log}");
                assert!(!log.contains("patch-link:"), "{log}");
                assert!(
                    log.contains("_foo may preempt an archive member")
                        || log.contains("weak _foo may change its archive selection"),
                    "{log}"
                );
                // LLD 23.1.1 keeps the earlier archive definition even when
                // both definitions are weak; dead stripping does not change order.
                let expected = 41;
                assert_eq!(p.function_value(&fresh, "_foo"), expected);
                assert_eq!(p.function_value(&cached, "_foo"), expected, "{log}");
                if !old_weak {
                    assert_eq!(pointer(&cached, "_ptr"), sym_addr(&cached, "_foo"), "{log}");
                }
            }
        }
    }
}

/// Weak names an image exports are coalesced at load time: every reference
/// to one goes through a slot dyld may point at another image's definition,
/// in a fresh link of an unchanged caller as of the edited object. An edit
/// that exports a weak definition it kept hidden routes the unchanged
/// caller's references the same way.
#[test]
fn a_weak_definition_an_edit_exports_is_bound_where_unchanged_objects_use_it() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        for chained in [false, true] {
            let p = Project::new(arch, chained);
            let entry = if arch == "arm64" {
                ".text\n.globl _entry\n_entry: bl _f\nadrp x8, _d@GOTPAGE\nldr x8, [x8, _d@GOTPAGEOFF]\nldr w0, [x8]\nret\n"
            } else {
                ".text\n.globl _entry\n_entry: callq _f\nmovq _d@GOTPCREL(%rip), %rax\nmovl (%rax), %eax\nretq\n"
            };
            p.object("entry", entry);
            // The image already exports a weak definition before the edit.
            p.object("w", &p.function("w", 2, true, false));
            let definitions = |hidden: bool| {
                p.function("f", 1, true, hidden)
                    + &format!(
                        ".data\n.globl _d\n.weak_definition _d\n{}.p2align 2\n_d: .long 4\n",
                        if hidden { ".private_extern _d\n" } else { "" }
                    )
            };
            p.object("f", &definitions(true));
            let inputs = ["entry.o", "w.o", "f.o"];
            p.link(&inputs, false);
            p.object("f", &definitions(false));
            let (cached, log) = p.link(&inputs, false);
            let (fresh, _) = p.link(&inputs, true);
            let bound = |image: &Path| {
                let mut names: Vec<String> =
                    [&["--macho", "--weak-bind"][..], &["--macho", "--bind"], &["--macho", "--dyld-info"]]
                        .iter()
                        .flat_map(|flags| objdump(flags, image).lines().map(str::to_owned).collect::<Vec<_>>())
                        .filter_map(|line| {
                            line.split_whitespace().find(|word| *word == "_f" || *word == "_d").map(str::to_owned)
                        })
                        .collect();
                names.sort();
                names.dedup();
                names
            };
            assert!(!bound(&fresh).is_empty(), "{arch}, chained={chained}: a fresh link binds _f and _d");
            assert_eq!(bound(&cached), bound(&fresh), "{arch}, chained={chained}: {log}");
        }
    }
}

/// A definition that is weak no longer is not coalesced: what refers to it
/// from unchanged objects, or through a slot an earlier link made, goes to
/// it and not through dyld's weak lookup, which passes over an image whose
/// flags name no weak definitions.
#[test]
fn a_definition_weak_no_longer_leaves_no_weak_lookups() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        for chained in [false, true] {
            let data = |weak: &str| format!(".data\n.globl _v\n{weak}.p2align 3\n_v: .quad 7\n");
            let thread_local = |weak: &str| {
                format!(
                    ".section __DATA,__thread_data,thread_local_regular\n_v$tlv$init: .quad 7\n\
                     .section __DATA,__thread_vars,thread_local_variables\n.globl _v\n{weak}_v: \
                     .quad __tlv_bootstrap\n.quad 0\n.quad _v$tlv$init\n"
                )
            };
            let load = if arch == "arm64" {
                "adrp x0,_v@TLVPPAGE\nldr x0,[x0,_v@TLVPPAGEOFF]\nret"
            } else {
                "movq _v@TLVP(%rip),%rdi\nretq"
            };
            let user = format!(".text\n.globl _user\n_user: {load}\n");
            let pointer = ".data\n.globl _user\n.p2align 3\n_user: .quad _v\n".to_owned();
            let weak = ".weak_definition _v\n";
            // It loses to the other copy, but its object's pointer is bound.
            let losing = format!("{pointer}{}", data(weak));
            for (kind, user, [before, after]) in [
                ("a thread-local", user, [weak, ""].map(thread_local)),
                ("a pointer", pointer, [weak, ""].map(data)),
                ("a pointer beside a losing copy", losing, [weak, ""].map(data)),
            ] {
                let p = Project::with_entry(arch, chained, "");
                std::fs::write(
                    p.t.path("libSystem.tbd"),
                    format!(
                        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ {arch}-macos ]\n\
                         install-name: '/usr/lib/libSystem.B.dylib'\nexports:\n  - targets: [ {arch}-macos ]\n    \
                         symbols: [ __tlv_bootstrap ]\n...\n"
                    ),
                )
                .unwrap();
                p.object("user", &user);
                p.object("v", &before);
                let inputs = ["entry.o", "v.o", "user.o", "libSystem.tbd"];
                let weak_lookups = |image: &Path| {
                    let binds =
                        objdump(&["--macho", "--weak-bind"], image) + &objdump(&["--macho", "--dyld-info"], image);
                    let names = |line: &&str| line.split_whitespace().any(|word| word == "_v");
                    binds.lines().filter(names).count()
                };
                let (cached, _) = p.link(&inputs, false);
                assert_ne!(weak_lookups(&cached), 0, "{arch}, chained={chained}: {kind}");
                p.object("v", &after);
                let (cached, log) = p.link(&inputs, false);
                let (fresh, _) = p.link(&inputs, true);
                assert_eq!(weak_lookups(&fresh), 0, "{arch}, chained={chained}: {kind}");
                assert_eq!(weak_lookups(&cached), 0, "{arch}, chained={chained}: {kind}: {log}");
            }
        }
    }
}

/// An edit that treats a thread-local of an unchanged object as an ordinary
/// variable would read its descriptor: a patch refuses it as a full link does.
#[test]
fn patched_code_cannot_use_a_thread_local_as_an_ordinary_variable() {
    skip_unless!(have_tools());
    for arch in ["arm64", "x86_64"] {
        for chained in [false, true] {
            let p = Project::with_entry(arch, chained, "");
            p.object(
                "v",
                ".section __DATA,__thread_data,thread_local_regular\n_v$tlv$init: .quad 7\n\
                 .section __DATA,__thread_vars,thread_local_variables\n.globl _v\n_v: \
                 .quad __tlv_bootstrap\n.quad 0\n.quad _v$tlv$init\n",
            );
            let system = format!(
                "--- !tapi-tbd\ntbd-version: 4\ntargets: [ {arch}-macos ]\n\
                 install-name: '/usr/lib/libSystem.B.dylib'\nexports:\n  - targets: [ {arch}-macos ]\n    \
                 symbols: [ __tlv_bootstrap ]\n...\n"
            );
            std::fs::write(p.t.path("libSystem.tbd"), system).unwrap();
            let code = |arm: &str, x86: &str| {
                format!(".text\n.globl _user\n.p2align 2\n_user: {}\n", if arch == "arm64" { arm } else { x86 })
            };
            let thread_local =
                code("adrp x0,_v@TLVPPAGE\nldr x0,[x0,_v@TLVPPAGEOFF]\nret", "movq _v@TLVP(%rip),%rdi\nretq");
            let inputs = ["entry.o", "v.o", "user.o", "libSystem.tbd"];
            for ordinary in [
                code("adrp x0,_v@GOTPAGE\nldr x0,[x0,_v@GOTPAGEOFF]\nret", "movq _v@GOTPCREL(%rip),%rdi\nretq"),
                code("adrp x0,_v@PAGE\nadd x0,x0,_v@PAGEOFF\nret", "leaq _v(%rip),%rdi\nretq"),
                format!("{thread_local}.data\n.p2align 3\n.quad _v\n"),
            ] {
                p.object("user", &thread_local);
                p.link(&inputs, false);
                p.object("user", &ordinary);
                for fresh in [true, false] {
                    let (_, result) = p.try_link(&inputs, fresh);
                    let stderr = String::from_utf8_lossy(&result.stderr);
                    assert!(
                        !result.status.success() && stderr.contains("requires that symbol _v not be thread-local"),
                        "{arch}, chained={chained}, fresh={fresh}: {ordinary}{stderr}"
                    );
                }
            }
        }
    }
}
