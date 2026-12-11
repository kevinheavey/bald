use bald_test_support_base::bald_executable;
use bald_test_support_pe::pe::export_rva as export;
use bald_test_support_pe::pe::{P, assert_ok, read_at_rva, readobj, stderr, tools};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

struct Target(&'static str);
impl Target {
    fn arm(&self) -> bool {
        self.0.starts_with("aarch64")
    }
    fn narrow(&self) -> bool {
        self.0.starts_with("i686")
    }
    fn name(&self, name: &str) -> String {
        format!("{}{name}", if self.narrow() { "_" } else { "" })
    }
    fn function(&self, name: &str, value: u32, selection: Option<&str>) -> String {
        let symbol = self.name(name);
        let section =
            selection.map_or_else(|| ".text\n".into(), |s| format!(".section .text${name},\"xr\",{s},{symbol}\n"));
        let body = if self.arm() { format!("mov w0,#{value}; ret") } else { format!("mov ${value},%eax; ret") };
        format!("{section}.globl {symbol}\n{symbol}: {body}\n")
    }
    fn object(&self, t: &P, name: &str, source: &str) -> PathBuf {
        t.cc_flags(self.0, name, source, &[])
    }
    fn word(&self) -> &'static str {
        if self.narrow() { ".long" } else { ".quad" }
    }
    fn base(&self) -> u64 {
        if self.narrow() { 0x400000 } else { 0x140000000 }
    }
}
const TARGETS: &[&str] = &["x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc", "i686-pc-windows-msvc"];

fn link(t: &P, inputs: &[&Path], fresh: bool, exported: &str) -> Output {
    link_options(t, inputs, fresh, exported, &[])
}
fn link_options(t: &P, inputs: &[&Path], fresh: bool, exported: &str, options: &[&str]) -> Output {
    let directory = t.path(if fresh { "fresh" } else { "live" });
    std::fs::create_dir_all(&directory).unwrap();
    Command::new(bald_executable())
        .args([
            "--no-fork",
            "--stats",
            "/incremental",
            "/nodefaultlib",
            "/safeseh:no",
            "/entry:entry",
            "/subsystem:console",
        ])
        .arg(format!("/export:{exported}"))
        .arg(format!("/out:{}", directory.join("app.exe").display()))
        .args(inputs)
        .args(options)
        .env_remove("BALD_INTERNAL_TEST_PE_REPLACE")
        .env("BALD_CACHE", if fresh { "0".into() } else { t.path("cache").into_os_string() })
        .output()
        .unwrap()
}
fn image(t: &P, fresh: bool) -> PathBuf {
    t.path(if fresh { "fresh/app.exe" } else { "live/app.exe" })
}

fn function_value(target: &Target, image: &Path, name: &str) -> u32 {
    bald_test_support_incremental::constant_return_value(export(image, name), target.arm(), |at| {
        read_at_rva(image, at, 8)
    })
}

fn pointer_value(target: &Target, image: &Path) -> u32 {
    let bytes = read_at_rva(image, export(image, "pointer"), if target.narrow() { 4 } else { 8 });
    let address = if target.narrow() {
        u64::from(u32::from_le_bytes(bytes.try_into().unwrap()))
    } else {
        u64::from_le_bytes(bytes.try_into().unwrap())
    };
    u32::from_le_bytes(read_at_rva(image, address - target.base(), 4).try_into().unwrap())
}

#[test]
fn a_new_comdat_definition_reconsiders_the_previous_provider() {
    if !tools() {
        return;
    }
    for &triple in TARGETS {
        let target = Target(triple);
        for archive in [false, true] {
            let t = P::new();
            let entry = target.object(
                &t,
                "entry.s",
                &(target.function("entry", 0, None)
                    + &target.function("shared", 0, Some("discard"))
                    + ".section .rdata,\"dr\"\n.space 4096\n"),
            );
            let original = target.function("other", 0, None) + &target.function("shared", 0, Some("discard"));
            let edited = target.object(&t, "edited.s", &original);
            let provider =
                target.object(&t, "provider.s", &target.function("foo", 41, (!archive).then_some("discard")));
            let provider = if archive { t.llvm_ar("provider.lib", &[&provider]) } else { provider };
            let inputs = [&entry as &Path, &edited, &provider];
            assert_ok(&link(&t, &inputs, false, "foo"));
            assert_eq!(function_value(&target, &image(&t, false), "foo"), 41);
            target.object(&t, "edited.s", &(original.clone() + &target.function("foo", 42, Some("discard"))));
            assert_ok(&link(&t, &inputs, false, "foo"));
            assert_ok(&link(&t, &inputs, true, "foo"));
            assert_eq!(function_value(&target, &image(&t, true), "foo"), 42);
            assert_eq!(function_value(&target, &image(&t, false), "foo"), 42);
            // A new independent COMDAT must still patch, even when this object
            // edits the body of a losing copy of `shared`.
            target.object(
                &t,
                "edited.s",
                &(target.function("other", 0, None)
                    + &target.function("shared", 99, Some("discard"))
                    + &target.function("foo", 43, Some("discard"))
                    + &target.function("independent", 1, Some("discard"))),
            );
            let output = link(&t, &inputs, false, "foo");
            assert_ok(&output);
            assert!(stderr(&output).contains("pe-replace:"), "{}", stderr(&output));
            assert_eq!(function_value(&target, &image(&t, false), "foo"), 43);
        }
    }
}

#[test]
fn retained_comdat_pointers_cannot_keep_rewritten_private_data() {
    if !tools() {
        return;
    }
    for &triple in TARGETS {
        let target = Target(triple);
        for grow in [false, true] {
            let t = P::new();
            let entry = target.object(
                &t,
                "entry.s",
                &(target.function("entry", 0, None) + ".section .rdata,\"dr\"\n.space 4096\n"),
            );
            let pointer = format!(
                ".section .rdata$pointer,\"dr\",discard,{}\n.globl {}\n{}: {} local\n",
                target.name("pointer"),
                target.name("pointer"),
                target.name("pointer"),
                target.word()
            );
            let source = |value, padding, include| {
                format!(
                    "{}.data\nlocal: .long {value}\n.space {padding}\n{}",
                    target.function("other", 0, None),
                    if include { pointer.as_str() } else { "" }
                )
            };
            let edited = target.object(&t, "edited.s", &source(42, 0, true));
            let alternate = target.object(&t, "alternate.s", &(".data\nlocal: .long 42\n".to_owned() + &pointer));
            let inputs = [&entry as &Path, &edited, &alternate];
            assert_ok(&link(&t, &inputs, false, "pointer,DATA"));
            if grow {
                target.object(&t, "edited.s", &source(42, 4096, true));
                let output = link(&t, &inputs, false, "pointer,DATA");
                assert_ok(&output);
                assert!(stderr(&output).contains("pe-replace:"), "{}", stderr(&output));
                assert_eq!(pointer_value(&target, &image(&t, false)), 42);
            }
            target.object(&t, "edited.s", &source(7, if grow { 4096 } else { 0 }, false));
            assert_ok(&link(&t, &inputs, false, "pointer,DATA"));
            assert_ok(&link(&t, &inputs, true, "pointer,DATA"));
            assert_eq!(pointer_value(&target, &image(&t, true)), 42);
            assert_eq!(pointer_value(&target, &image(&t, false)), 42);
        }
    }
}

#[test]
fn duplicate_comdat_edits_keep_the_fresh_link_diagnostic() {
    if !tools() {
        return;
    }
    for &triple in TARGETS {
        let target = Target(triple);
        for (change_selection, moved) in [(false, false), (true, false), (true, true)] {
            let t = P::new();
            let entry = target.object(
                &t,
                "entry.s",
                &(target.function("entry", 0, None) + ".section .rdata,\"dr\"\n.space 4096\n"),
            );
            let original = target.function("other", 0, None)
                + &if change_selection { target.function("foo", 41, Some("discard")) } else { String::new() };
            let edited = target.object(&t, "edited.s", &original);
            let provider = target.object(
                &t,
                "provider.s",
                &target.function("foo", 41, Some(if change_selection { "discard" } else { "one_only" })),
            );
            let inputs = [&entry as &Path, &edited, &provider];
            assert_ok(&link(&t, &inputs, false, "foo"));
            if moved {
                target.object(&t, "edited.s", &(original + ".space 4096\n"));
                let output = link(&t, &inputs, false, "foo");
                assert_ok(&output);
                assert!(stderr(&output).contains("pe-replace:"), "{}", stderr(&output));
                assert_eq!(function_value(&target, &image(&t, false), "foo"), 41);
            }
            target.object(
                &t,
                "edited.s",
                &(target.function("other", 0, None) + &target.function("foo", 42, Some("one_only"))),
            );
            let fresh = link(&t, &inputs, true, "foo");
            assert!(!fresh.status.success(), "{}", stderr(&fresh));
            let cached = link(&t, &inputs, false, "foo");
            assert!(!cached.status.success(), "cached link hid a COMDAT error: {}", stderr(&cached));
            assert!(
                stderr(&cached).contains(if change_selection { "conflicting COMDAT" } else { "duplicate COMDAT" }),
                "{}",
                stderr(&cached)
            );
        }
    }
}

#[test]
fn collected_shared_sections_do_not_block_independent_body_patches() {
    if !tools() {
        return;
    }
    for &triple in TARGETS {
        let target = Target(triple);
        let t = P::new();
        let dead = target.function("dead", 0, Some("discard"));
        let entry = target.object(
            &t,
            "entry.s",
            &(target.function("entry", 0, None) + &dead + ".section .rdata,\"dr\"\n.space 4096\n"),
        );
        let edited = target.object(&t, "edited.s", &(target.function("foo", 41, None) + &dead));
        let inputs = [&entry as &Path, &edited];
        // Native incremental GC also needs GNU's explicit decorated entry.
        let entry_name = target.name("entry");
        let options = ["/opt:ref,noicf", "--incremental", "-e", &entry_name];
        assert_ok(&link_options(&t, &inputs, false, "foo", &options));
        target.object(&t, "edited.s", &(target.function("foo", 42, None) + &dead));
        let output = link_options(&t, &inputs, false, "foo", &options);
        assert_ok(&output);
        assert!(stderr(&output).contains("pe-replace:"), "{}", stderr(&output));
        assert_ok(&link_options(&t, &inputs, true, "foo", &options));
        assert_eq!(function_value(&target, &image(&t, false), "foo"), 42);
        assert_eq!(function_value(&target, &image(&t, true), "foo"), 42);
    }
}

#[test]
fn private_data_proofs_clear_when_the_shared_section_stops_using_them() {
    if !tools() {
        return;
    }
    for &triple in TARGETS {
        let target = Target(triple);
        let t = P::new();
        let stable = target.name("stable");
        let entry = target.object(
            &t,
            "entry.s",
            &(target.function("entry", 0, None)
                + &format!(".section .rdata,\"dr\"\n.globl {stable}\n{stable}: .long 42\n.space 4096\n")),
        );
        let pointer = |to: &str| {
            format!(
                ".section .rdata$pointer,\"dr\",discard,{}\n.globl {}\n{}: {} {to}\n",
                target.name("pointer"),
                target.name("pointer"),
                target.name("pointer"),
                target.word()
            )
        };
        let source = |value, to: Option<&str>| {
            target.function("other", 0, None)
                + &format!(".data\nlocal: .long {value}\n")
                + &to.map_or_else(String::new, pointer)
        };
        let edited = target.object(&t, "edited.s", &source(42, Some("local")));
        let alternate = target.object(&t, "alternate.s", &(".data\nlocal: .long 42\n".to_owned() + &pointer("local")));
        let inputs = [&entry as &Path, &edited, &alternate];
        assert_ok(&link(&t, &inputs, false, "pointer,DATA"));
        for to in [Some(stable.as_str()), None] {
            target.object(&t, "edited.s", &source(7, to));
            let output = link(&t, &inputs, false, "pointer,DATA");
            assert_ok(&output);
            // Given up, the pointer is alternate's, which names alternate's
            // own `local`, not `stable` as the image's copy does: a full link.
            assert_eq!(stderr(&output).contains("pe-replace:"), to.is_some(), "{}", stderr(&output));
            assert_eq!(pointer_value(&target, &image(&t, false)), 42);
        }
        assert_ok(&link(&t, &inputs, true, "pointer,DATA"));
        assert_eq!(pointer_value(&target, &image(&t, true)), 42);
    }
}

#[test]
fn native_archive_additions_refresh_future_import_choices() {
    if !tools() {
        return;
    }
    for (&triple, native_first) in TARGETS.iter().flat_map(|t| [(t, true), (t, false)]) {
        let target = Target(triple);
        let t = P::new();
        let provider = target.object(&t, "provider.s", &target.function("foo", 99, None));
        let import = t.path("provider.lib");
        assert_ok(
            &Command::new(bald_executable())
                .args(["--no-fork", "/dll", "/noentry", "/nodefaultlib", "/safeseh:no", "/export:foo"])
                .arg(format!("/out:{}", t.path("provider.dll").display()))
                .arg(format!("/implib:{}", import.display()))
                .arg(provider)
                .env("BALD_CACHE", "0")
                .output()
                .unwrap(),
        );
        let entry_source = target.function("entry", 0, None) + ".section .rdata,\"dr\"\n.space 32768\n";
        let entry = target.object(&t, "entry.s", &entry_source);
        let keeper = target.object(&t, "keeper.s", &target.function("keeper", 42, None));
        let unused = target.object(&t, "unused.s", &target.function("unused", 0, None));
        let archive = t.llvm_ar("native.lib", &[&keeper, &unused]);
        let inputs =
            if native_first { [&entry as &Path, &archive, &import] } else { [&entry as &Path, &import, &archive] };
        assert_ok(&link(&t, &inputs, false, "keeper"));
        target.object(&t, "unused.s", &(target.function("unused", 0, None) + &target.function("foo", 42, None)));
        t.llvm_ar("native.lib", &[&keeper, &unused]);
        let edited = link(&t, &inputs, false, "keeper");
        assert_ok(&edited);
        if !native_first {
            assert!(stderr(&edited).contains("patch-link:"), "{}", stderr(&edited));
        }
        let call = if target.arm() {
            "bl foo"
        } else if target.narrow() {
            "call _foo"
        } else {
            "call foo"
        };
        target.object(&t, "entry.s", &(entry_source + ".text\n" + call + "\n"));
        let output = link(&t, &inputs, false, "keeper");
        assert_ok(&output);
        assert_ok(&link(&t, &inputs, true, "keeper"));
        for fresh in [true, false] {
            let imports = readobj(&["--coff-imports"], &image(&t, fresh));
            assert!(
                imports.contains("Symbol: foo") != native_first,
                "{triple} fresh={fresh} native_first={native_first} chose the wrong provider: {}",
                stderr(&output)
            );
        }
    }
}

/// Objects that each hold a copy of one ANY COMDAT rename it together, as
/// every object including a revision header renames its string on each
/// commit: the patch keeps the first copy in input order, as a full link
/// does, while the old name's discarded copies go.
#[test]
fn renaming_a_shared_comdat_together_keeps_the_first_copy() {
    if !tools() {
        return;
    }
    for &triple in TARGETS {
        let target = Target(triple);
        let t = P::new();
        let entry = target.object(
            &t,
            "entry.s",
            &(target.function("entry", 0, None) + ".section .rdata,\"dr\"\n.space 4096\n"),
        );
        // The first object also exports the copy's address, as data.
        let copy = |object: &str, name: &str, value| {
            let pointer = if object == "first" {
                format!(
                    ".data
.globl {}
{}: {} {}
",
                    target.name("pointer"),
                    target.name("pointer"),
                    target.word(),
                    target.name(name)
                )
            } else {
                String::new()
            };
            target.object(
                &t,
                &format!("{object}.s"),
                &(target.function(&format!("{object}_body"), value, None)
                    + &target.function(name, value, Some("discard"))
                    + &pointer),
            )
        };
        let first = copy("first", "one", 1);
        let second = copy("second", "one", 2);
        let inputs = [&entry as &Path, &first, &second];
        assert_ok(&link(&t, &inputs, false, "pointer,DATA"));
        copy("first", "two", 1);
        copy("second", "two", 2);
        let output = link(&t, &inputs, false, "pointer,DATA");
        assert_ok(&output);
        assert!(stderr(&output).contains("pe-replace:"), "{}", stderr(&output));
        assert_ok(&link(&t, &inputs, true, "pointer,DATA"));
        assert_eq!(pointer_value(&target, &image(&t, false)), pointer_value(&target, &image(&t, true)));
        copy("first", "three", 1);
        copy("second", "three", 2);
        let output = link(&t, &inputs, false, "pointer,DATA");
        assert_ok(&output);
        assert!(stderr(&output).contains("pe-replace:"), "{}", stderr(&output));
        assert_ok(&link(&t, &inputs, true, "pointer,DATA"));
        assert_eq!(pointer_value(&target, &image(&t, false)), pointer_value(&target, &image(&t, true)));
    }
}

/// A new ANY copy of a COMDAT another object selects as LARGEST merges
/// into that selection in a full link, so the bigger copy wins.
#[test]
fn a_new_any_copy_of_a_largest_comdat_selects_as_a_full_link_does() {
    if !tools() {
        return;
    }
    for &triple in TARGETS {
        let target = Target(triple);
        let t = P::new();
        let entry = target.object(
            &t,
            "entry.s",
            &(target.function("entry", 0, None) + ".section .rdata,\"dr\"\n.space 4096\n"),
        );
        let provider = target.object(&t, "provider.s", &target.function("foo", 41, Some("largest")));
        let edited = |extra: &str| target.object(&t, "edited.s", &(target.function("other", 0, None) + extra));
        // A copy padded past the provider's, which wins by size.
        let bigger = target.function("foo", 42, Some("discard")) + ".space 64\n";
        let edited_path = edited("");
        let inputs = [&entry as &Path, &provider, &edited_path];
        assert_ok(&link(&t, &inputs, false, "foo"));
        edited(&bigger);
        assert_ok(&link(&t, &inputs, false, "foo"));
        assert_ok(&link(&t, &inputs, true, "foo"));
        assert_eq!(function_value(&target, &image(&t, false), "foo"), function_value(&target, &image(&t, true), "foo"));
    }
}

/// An earlier object newly holding a copy of a COMDAT a later one provides
/// takes it over in a full link. When the copies are alike, code and the
/// places they refer to, an AMD64 patch keeps the later one in place.
#[test]
fn an_earlier_identical_copy_patches_on_amd64() {
    if !tools() {
        return;
    }
    let target = Target("x86_64-pc-windows-msvc");
    let t = P::new();
    let entry =
        target.object(&t, "entry.s", &(target.function("entry", 0, None) + ".section .rdata,\"dr\"\n.space 4096\n"));
    // `foo` calls `bar`: its copies carry a relocation to it.
    let foo = ".section .text$foo,\"xr\",discard,foo\n.globl foo\nfoo: call bar\nmov $41,%eax\nret\n";
    let edited = |with_copy: bool| {
        target.object(&t, "edited.s", &(target.function("other", 0, None) + if with_copy { foo } else { "" }))
    };
    let provider = target.object(&t, "provider.s", &(target.function("bar", 7, None) + foo));
    let edited_path = edited(false);
    let inputs = [&entry as &Path, &edited_path, &provider];
    assert_ok(&link(&t, &inputs, false, "foo"));
    edited(true);
    let output = link(&t, &inputs, false, "foo");
    assert_ok(&output);
    assert!(stderr(&output).contains("pe-replace:"), "{}", stderr(&output));
    assert_ok(&link(&t, &inputs, true, "foo"));
    let code = |fresh: bool| {
        let image = image(&t, fresh);
        read_at_rva(&image, export(&image, "foo"), 10)
    };
    // Each image's `foo` calls its own `bar` and returns 41.
    assert_eq!(code(false)[5..], code(true)[5..]);
}

/// The same when the copies call a function the earlier object defines
/// itself: the image's copy calls it where the image has it.
#[test]
fn an_earlier_identical_copy_calling_its_own_object_patches() {
    if !tools() {
        return;
    }
    let target = Target("x86_64-pc-windows-msvc");
    let t = P::new();
    let entry =
        target.object(&t, "entry.s", &(target.function("entry", 0, None) + ".section .rdata,\"dr\"\n.space 4096\n"));
    let foo = ".section .text$foo,\"xr\",discard,foo\n.globl foo\nfoo: call helper\nmov $41,%eax\nret\n";
    let edited = |with_copy: bool| {
        target.object(&t, "edited.s", &(target.function("helper", 3, None) + if with_copy { foo } else { "" }))
    };
    let provider = target.object(&t, "provider.s", foo);
    let edited_path = edited(false);
    let inputs = [&entry as &Path, &edited_path, &provider];
    assert_ok(&link(&t, &inputs, false, "foo"));
    edited(true);
    let output = link(&t, &inputs, false, "foo");
    assert_ok(&output);
    assert!(stderr(&output).contains("pe-replace:"), "{}", stderr(&output));
    assert_ok(&link(&t, &inputs, true, "foo"));
    let code = |fresh: bool| {
        let image = image(&t, fresh);
        read_at_rva(&image, export(&image, "foo"), 10)
    };
    assert_eq!(code(false)[5..], code(true)[5..]);
}

/// A COMDAT one patch added stays known as ANY: a later patch giving
/// another object a copy of it, as a version bump's string and then an
/// edit that prints it do, discards that copy for the first.
#[test]
fn a_copy_of_a_comdat_an_earlier_patch_added_patches() {
    if !tools() {
        return;
    }
    for &triple in TARGETS {
        let target = Target(triple);
        let t = P::new();
        let entry = target.object(
            &t,
            "entry.s",
            &(target.function("entry", 0, None) + ".section .rdata,\"dr\"\n.space 4096\n"),
        );
        let literal = |object: &str| {
            format!(
                ".section .rdata$v,\"dr\",discard,{v}\n.globl {v}\n{v}: .long 7\n.data\n.globl {p}\n{p}: {w} {v}\n",
                v = target.name("version"),
                p = target.name(&format!("{object}_pointer")),
                w = target.word()
            )
        };
        let object = |name: &str, with: bool| {
            target.object(
                &t,
                &format!("{name}.s"),
                &(target.function(&format!("{name}_body"), 1, None)
                    + &if with { literal(name) } else { String::new() }),
            )
        };
        let first = object("first", false);
        let second = object("second", false);
        let inputs = [&entry as &Path, &first, &second];
        assert_ok(&link(&t, &inputs, false, "first_body"));
        object("first", true);
        let output = link(&t, &inputs, false, "first_body");
        assert_ok(&output);
        assert!(stderr(&output).contains("pe-replace:"), "{}", stderr(&output));
        object("second", true);
        let output = link(&t, &inputs, false, "first_body");
        assert_ok(&output);
        assert!(stderr(&output).contains("pe-replace:"), "{}", stderr(&output));
    }
}
