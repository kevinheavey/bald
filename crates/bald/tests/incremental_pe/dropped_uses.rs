//! Edits that stop using an import or a name.
use crate::support::{assemble, link_incremental};
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_pe::pe::{P, run};
use std::process::Command;

/// The image's imports, as llvm-readobj lists them.
fn imports(t: &P) -> String {
    let output = Command::new("llvm-readobj").arg("--coff-imports").arg(t.path("app.exe")).output().unwrap();
    String::from_utf8(output.stdout).unwrap()
}

/// A patch drops unused imports. Removing the last import from a DLL
/// still requires a full link.
#[test]
fn only_removing_the_last_import_from_a_dll_requires_a_full_link() {
    let Some(t) = P::with_extra_tools(&["llvm-dlltool", "llvm-readobj"]) else { return };
    for (dll, exports) in [("provider", "one\ntwo\n"), ("other", "three\n")] {
        std::fs::write(t.path(&format!("{dll}.def")), format!("LIBRARY {dll}.dll\nEXPORTS\n{exports}")).unwrap();
        run(Command::new("llvm-dlltool")
            .args(["-m", "i386:x86-64", "-d"])
            .arg(t.path(&format!("{dll}.def")))
            .arg("-l")
            .arg(t.path(&format!("{dll}.lib"))));
    }
    let entry = |calls: &[&str]| {
        let calls: String = calls.iter().map(|name| format!("call *__imp_{name}(%rip)\n")).collect();
        assemble(&t, "entry", &format!(".text\n.globl entry\nentry: {calls}ret\n"));
    };
    let inputs = ["entry.obj", "provider.lib", "other.lib"];
    entry(&["one", "two", "three"]);
    link_incremental(&t, &inputs);
    entry(&["one", "three"]);
    let log = link_incremental(&t, &inputs);
    assert!(log.contains("patch-link"), "{log}");
    let listed = imports(&t);
    assert!(!listed.contains("Symbol: two"), "{listed}");
    // Restore the binding, then drop it a second time.
    entry(&["one", "two", "three"]);
    link_incremental(&t, &inputs);
    assert!(imports(&t).contains("Symbol: two"));
    entry(&["one", "three"]);
    link_incremental(&t, &inputs);
    assert!(!imports(&t).contains("Symbol: two"));
    entry(&["one"]);
    let log = link_incremental(&t, &inputs);
    assert!(log.contains("the last import from a DLL would no longer be referenced"), "{log}");
    let listed = imports(&t);
    assert!(!listed.contains("other.dll"), "{listed}");
}

/// The DLLs and function names an image imports, in import-table order.
fn imported_names(image: &std::path::Path) -> Vec<String> {
    let output = Command::new("llvm-readobj").arg("--coff-imports").arg(image).checked_output();
    let report = String::from_utf8(output.stdout).unwrap();
    report
        .lines()
        .map(str::trim)
        .filter(|line| line.starts_with("Name: ") || line.starts_with("Symbol: "))
        .map(str::to_owned)
        .collect()
}

/// An image imports exactly the functions its code uses: an edit that
/// removes the last call to an import drops it from the import table even
/// while other imports from the same DLL stay in use, as in a fresh link.
/// The loader resolves every listed import, so one the DLL does not export
/// would stop the image from loading.
#[test]
fn an_import_whose_last_use_goes_leaves_the_import_table() {
    let Some(t) = P::with_extra_tools(&["llvm-dlltool", "llvm-readobj"]) else { return };
    std::fs::write(t.path("provider.def"), "LIBRARY provider.dll\nEXPORTS\none\ntwo\nthree\n").unwrap();
    run(Command::new("llvm-dlltool")
        .args(["-m", "i386:x86-64", "-d"])
        .arg(t.path("provider.def"))
        .arg("-l")
        .arg(t.path("provider.lib")));
    let entry = |calls: &[&str]| {
        let calls: String = calls.iter().map(|name| format!("call *__imp_{name}(%rip)\n")).collect();
        assemble(&t, "entry", &format!(".text\n.globl entry\nentry: {calls}ret\n"));
    };
    let inputs = ["entry.obj", "provider.lib"];
    entry(&["one", "two", "three"]);
    link_incremental(&t, &inputs);
    entry(&["one", "three"]);
    let log = link_incremental(&t, &inputs);
    assert!(log.contains("patch-link"), "{log}");
    Command::new(bald_executable())
        .args(["--no-fork", "/incremental", "/nodefaultlib", "/entry:entry", "/subsystem:console"])
        .args(["/opt:noref", "/safeseh:no", "/machine:x64"])
        .arg(format!("/out:{}", t.path("fresh.exe").display()))
        .args(inputs.iter().map(|input| t.path(input)))
        .env("BALD_CACHE", "0")
        .checked_output();
    let fresh = imported_names(&t.path("fresh.exe"));
    assert!(!fresh.iter().any(|line| line.starts_with("Symbol: two ")), "{fresh:?}");
    assert_eq!(imported_names(&t.path("app.exe")), fresh, "{log}");
    // Nor does the image still hold its name, as a fresh link's does not.
    let image = std::fs::read(t.path("app.exe")).unwrap();
    for (name, present) in [("one", true), ("two", false), ("three", true)] {
        let bytes = format!("\0{name}\0").into_bytes();
        assert_eq!(image.windows(bytes.len()).any(|window| window == bytes), present, "{name}");
    }
}

/// An archive member that stops using a name only it used, as an edit that
/// deletes a string literal does, is still needed: its own use of the name
/// never pulled it in.
#[test]
fn a_member_dropping_its_own_name_still_patches() {
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
    assemble(&t, "entry", ".text\n.globl entry\nentry: call work\nret\n");
    // As a compiler's /DEFAULTLIB does, a directive gives the member an
    // effect a full link without it would lack.
    let member = |body: &str| {
        let directive = ".section .drectve,\"yn\"\n.ascii \" /DEFAULTLIB:runtime\"\n";
        let table = ".section .rdata,\"dr\"\n.globl table\ntable: .long 5\n";
        assemble(&t, "work", &format!("{directive}{table}.text\n.globl work\nwork: {body}\nret\n"));
        let _ = std::fs::remove_file(t.path("members.lib"));
        run(Command::new("llvm-ar").current_dir(t.path("")).args(["crsD", "members.lib", "work.obj"]));
    };
    let literal = ".section .rdata$literal,\"dr\",discard,literal\n.globl literal\nliteral: .byte 1\n.text\n";
    member(&format!("lea literal(%rip), %rax\n{literal}"));
    let inputs = ["entry.obj", "members.lib"];
    link_incremental(&t, &inputs);
    // A first patch records the member's layout in detail.
    member(&format!("nop\nlea literal(%rip), %rax\n{literal}"));
    let log = link_incremental(&t, &inputs);
    assert!(log.contains("patch-link"), "{log}");
    member("nop");
    let log = link_incremental(&t, &inputs);
    assert!(log.contains("patch-link"), "{log}");
}

/// A rebuilt member that a changed object stops using is still needed
/// while an unchanged object calls one of its functions.
#[test]
fn a_rebuilt_member_still_called_elsewhere_patches() {
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
    assemble(&t, "entry", ".text\n.globl entry\nentry: call work\ncall user\nret\n");
    let user = |body: &str| assemble(&t, "user", &format!(".text\n.globl user\nuser: {body}\nret\n"));
    let member = |body: &str| {
        let directive = ".section .drectve,\"yn\"\n.ascii \" /DEFAULTLIB:runtime\"\n";
        let data = ".section .rdata,\"dr\"\n.globl data\ndata: .long 5\n";
        assemble(&t, "work", &format!("{directive}{data}.text\n.globl work\nwork: {body}\nret\n"));
        let _ = std::fs::remove_file(t.path("members.lib"));
        run(Command::new("llvm-ar").current_dir(t.path("")).args(["crsD", "members.lib", "work.obj"]));
    };
    let inputs = ["entry.obj", "user.obj", "members.lib"];
    user("lea data(%rip), %rax");
    member("nop");
    link_incremental(&t, &inputs);
    user("nop");
    member("nop\nnop");
    let log = link_incremental(&t, &inputs);
    assert!(log.contains("patch-link"), "{log}");
}

/// Rebuilt members that each define one string literal, as every object
/// including a revision header does, rename it together on every commit:
/// the copy kept is a member's, and its other users defined their own copy,
/// so none of them pulled that member in. The member is still needed for
/// the function an unchanged object calls, so the patch goes ahead.
#[test]
fn members_renaming_a_shared_literal_still_patch() {
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
    assemble(&t, "entry", ".text\n.globl entry\nentry: call work\nret\n");
    let literal =
        |name: &str| format!(".section .rdata${name},\"dr\",discard,{name}\n.globl {name}\n{name}: .byte 1\n");
    let members = |revision: &str| {
        // As a compiler's /DEFAULTLIB does, a directive gives the members
        // an effect a full link without them would lack.
        let directive = ".section .drectve,\"yn\"\n.ascii \" /DEFAULTLIB:runtime\"\n";
        let work = format!(".text\n.globl work\nwork: lea {revision}(%rip), %rax\ncall helper\nret\n");
        let helper = format!(".text\n.globl helper\nhelper: lea {revision}(%rip), %rax\nret\n");
        assemble(&t, "work", &format!("{directive}{work}{}", literal(revision)));
        assemble(&t, "helper", &format!("{directive}{helper}{}", literal(revision)));
        let _ = std::fs::remove_file(t.path("members.lib"));
        run(Command::new("llvm-ar").current_dir(t.path("")).args(["crsD", "members.lib", "work.obj", "helper.obj"]));
    };
    let inputs = ["entry.obj", "members.lib"];
    members("revision_one");
    link_incremental(&t, &inputs);
    members("revision_two");
    let log = link_incremental(&t, &inputs);
    assert!(log.contains("patch-link"), "{log}");
    members("revision_three");
    let log = link_incremental(&t, &inputs);
    assert!(log.contains("patch-link"), "{log}");
}

/// The archive `members.lib` of `members`: each (object, assembly).
fn archive(t: &P, members: &[(&str, &str)]) {
    for (name, source) in members {
        assemble(t, name, source);
    }
    let _ = std::fs::remove_file(t.path("members.lib"));
    let objects: Vec<String> = members.iter().map(|(name, _)| format!("{name}.obj")).collect();
    run(Command::new("llvm-ar").current_dir(t.path("")).args(["crsD", "members.lib"]).args(&objects));
}

/// As a compiler's /DEFAULTLIB does, a directive gives a member an effect a
/// full link without it would lack.
const DIRECTIVE: &str = ".section .drectve,\"yn\"\n.ascii \" /DEFAULTLIB:runtime\"\n";

/// A rebuilt member, `top`, stops calling `w2`, as a Rust codegen unit an
/// edit changes may: the member `work` that defines it may no longer be
/// needed (it is, for `w1`, which `anchor` calls, but the patch knows only
/// that `top` was the only user of `w2`). `work`'s `w2` calls `helper`, a
/// member with a directive when `directive`; otherwise `anchor`, a member
/// that stays either way, has it.
fn top_stops_calling_w2(directive: bool) -> String {
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return "patch-link".into() };
    let (helper, anchor) = if directive { (DIRECTIVE, "") } else { ("", DIRECTIVE) };
    let members = |top: &str| {
        archive(
            &t,
            &[
                ("helper", &format!("{helper}.text\n.globl helper\nhelper: ret\n")),
                ("work", ".text\n.globl w1\nw1: ret\n.globl w2\nw2: call helper\nret\n"),
                ("top", &format!(".text\n.globl top\ntop: {top}ret\n")),
                ("anchor", &format!("{anchor}.text\n.globl anchor\nanchor: call w1\nret\n")),
            ],
        )
    };
    assemble(&t, "entry", ".text\n.globl entry\nentry: call anchor\ncall top\nret\n");
    let inputs = ["entry.obj", "members.lib"];
    members("call w2\n");
    link_incremental(&t, &inputs);
    // A first patch records the members' layout in detail.
    members("nop\ncall w2\n");
    let log = link_incremental(&t, &inputs);
    assert!(log.contains("patch-link"), "{log}");
    members("nop\n");
    link_incremental(&t, &inputs)
}

/// What `work` alone pulled in has no effect beyond its code, though
/// another member has a directive (as every Rust link has: std's TLS
/// callback): the patch keeps `work`.
#[test]
fn a_member_no_longer_needed_patches_beside_an_unrelated_directive() {
    let log = top_stops_calling_w2(false);
    assert!(log.contains("patch-link"), "{log}");
}

/// `work` may have been alone in pulling in `helper`, whose directive a
/// full link would then lack.
#[test]
fn a_member_that_alone_pulled_in_one_with_a_directive_links_in_full() {
    let log = top_stops_calling_w2(true);
    assert!(log.contains("directives, initializers or TLS callbacks would go with it"), "{log}");
}

/// The IAT directory covers the link's own address tables: one a patch
/// added in writable storage stays outside it when a later patch retires
/// another import, so the directory still lies within one section.
#[test]
fn retiring_an_import_keeps_the_iat_directory_off_added_tables() {
    let Some(t) = P::with_extra_tools(&["llvm-dlltool", "llvm-readobj"]) else { return };
    std::fs::write(t.path("provider.def"), "LIBRARY provider.dll\nEXPORTS\none\ntwo\nvalue DATA\n").unwrap();
    run(Command::new("llvm-dlltool")
        .args(["-m", "i386:x86-64", "-d"])
        .arg(t.path("provider.def"))
        .arg("-l")
        .arg(t.path("provider.lib")));
    let entry = |calls: &[&str], data: bool| {
        let calls: String = calls.iter().map(|name| format!("call *__imp_{name}(%rip)\n")).collect();
        let data = if data { "movq __imp_value(%rip), %rax\n" } else { "" };
        assemble(&t, "entry", &format!(".text\n.globl entry\nentry: {calls}{data}ret\n"));
    };
    let inputs = ["entry.obj", "provider.lib"];
    entry(&["one", "two"], false);
    link_incremental(&t, &inputs);
    for (calls, step) in [(&["one", "two"][..], "a data import added"), (&["one"][..], "an import retired")] {
        entry(calls, true);
        let log = link_incremental(&t, &inputs);
        assert!(log.contains("patch-link"), "{step}: {log}");
    }
    let field = |text: &str, name: &str| {
        let line = text.lines().map(str::trim).find_map(|line| line.strip_prefix(name)).unwrap();
        u64::from_str_radix(line.trim().trim_start_matches("0x"), 16).unwrap()
    };
    let headers = run(Command::new("llvm-readobj").args(["--file-headers", "--sections"]).arg(t.path("app.exe")));
    let (start, size) = (field(&headers, "IATRVA:"), field(&headers, "IATSize:"));
    let sections: Vec<&str> = headers.split("Section {").skip(1).collect();
    let within = sections.iter().any(|section| {
        let (address, length) = (field(section, "VirtualAddress:"), field(section, "VirtualSize:"));
        address <= start && start + size <= address + length
    });
    assert!(size == 0 || within, "IAT directory {start:#x}+{size:#x} crosses sections:\n{headers}");
}

/// An object between `/start-lib` and `/end-lib` is loaded, as an archive
/// member is, for a name it defines. A patch kept one after an edit removed
/// the last call to it, and with it the image's export of a name, or an
/// initializer the program would still have run.
#[test]
fn a_lazy_object_nothing_asks_for_any_more_takes_its_effects_along() {
    let Some(t) = P::with_extra_tools(&["llvm-readobj"]) else { return };
    let link = |image: &str, cache: &std::ffi::OsStr| {
        let output = Command::new(bald_executable())
            .args(["--no-fork", "--stats"])
            .args(crate::support::RETAIN_INPUTS)
            .args(["/machine:x64".to_owned(), format!("/out:{}", t.path(image).display())])
            .arg(t.path("entry.obj"))
            .arg("/start-lib")
            .arg(t.path("work.obj"))
            .arg("/end-lib")
            .env("BALD_CACHE", cache)
            .checked_output();
        String::from_utf8(output.stderr).unwrap()
    };
    let listed = |image: &str| {
        let report = run(Command::new("llvm-readobj").args(["--coff-exports", "--sections"]).arg(t.path(image)));
        let names = report.lines().map(str::trim).filter(|line| line.starts_with("Name: "));
        names.map(str::to_owned).collect::<Vec<_>>()
    };
    let export = ".section .drectve,\"yn\"\n.ascii \" /export:work\"\n";
    let initializer = ".section .CRT$XCU,\"dr\"\n.quad work\n";
    for (kind, effect, patches) in [("export", export, false), ("initializer", initializer, false), ("none", "", true)]
    {
        let entry = |body: &str| assemble(&t, "entry", &format!(".text\n.globl entry\nentry: {body}\nret\n"));
        assemble(&t, "work", &format!(".text\n.globl work\nwork: ret\n{effect}"));
        let cache = t.path(&format!("{kind}.cache"));
        entry("call work");
        link("warm.exe", cache.as_os_str());
        entry("nop\ncall work");
        let log = link("warm.exe", cache.as_os_str());
        assert!(log.contains("patch-link"), "{kind}: {log}");
        entry("nop");
        let log = link("warm.exe", cache.as_os_str());
        assert_eq!(log.contains("patch-link"), patches, "{kind}: {log}");
        link("fresh.exe", "0".as_ref());
        assert_eq!(listed("warm.exe"), listed("fresh.exe"), "{kind}: {log}");
    }
}

/// `__imp_work` binds to the image's own `work` (LNK4217) while a call to
/// another name of its member loads that member, and is undefined without it.
#[test]
fn a_local_import_goes_with_the_last_call_that_loads_its_member() {
    for comdat in [false, true] {
        let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
        let function = |name: &str| {
            let section = if comdat { format!(".section .text,\"xr\",one_only,{name}\n") } else { ".text\n".into() };
            format!("{section}.globl {name}\n{name}: ret\n")
        };
        archive(&t, &[("member", &(function("work") + &function("other")))]);
        let inputs = [t.path("entry.obj"), t.path("members.lib")];
        let inputs = inputs.each_ref().map(|path| path.as_path());
        let link = |fresh: bool| {
            let output = crate::support::link_retained(&t, &inputs, fresh);
            (output.status.success(), String::from_utf8(output.stderr).unwrap())
        };
        for (body, links) in [("call other\n", true), ("nop\ncall other\n", true), ("nop\n", false)] {
            let code = format!(".text\n.globl entry\nentry: call *__imp_work(%rip)\n{body}ret\n");
            assemble(&t, "entry", &code);
            let (warm, fresh) = (link(false), link(true));
            assert_eq!(fresh.0, links, "{comdat} {body}: {}", fresh.1);
            assert_eq!(warm.0, links, "{comdat} {body}: {}", warm.1);
            assert_eq!(warm.1.contains("undefined symbol `__imp_work`"), !links, "{comdat} {body}: {}", warm.1);
            assert_eq!(warm.1.contains("patch-link"), body == "nop\ncall other\n", "{comdat} {body}: {}", warm.1);
        }
    }
}

/// An archive member's definition takes the place of a common that another
/// object has. Once nothing asks for the member, the common stands again.
#[test]
fn a_common_stands_again_when_nothing_loads_the_member_that_defined_it() {
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
    assemble(&t, "member", ".data\n.globl value\nvalue: .long 0x4d4d4d4d\n.globl other\nother: .long 1\n");
    run(Command::new("llvm-ar").arg("rcs").arg(t.path("member.lib")).arg(t.path("member.obj")));
    assemble(&t, "common", ".text\n.globl uses\nuses: movl value(%rip), %eax\nret\n.comm value,4\n");
    let inputs = ["entry.obj", "member.lib", "common.obj"];
    let entry = ".text\n.globl entry\nentry: call uses\nret\n";
    for name in ["value", "other"] {
        for (loads, edit) in
            [(true, format!("{entry}.data\n.quad {name}\n")), (false, format!("{entry}.data\n.quad 1\n"))]
        {
            assemble(&t, "entry", &edit);
            let log = link_incremental(&t, &inputs);
            let image = std::fs::read(t.path("app.exe")).unwrap();
            assert_eq!(image.windows(4).any(|word| word == [0x4d; 4]), loads, "{name}: {log}");
        }
    }
}

/// `f` moves from the member `old` to `new`, which a call to `g` loads as
/// well. Nothing loads `old` any more, so a full link leaves out what it runs
/// at startup. Without an initializer the member may stay, as unused code.
#[test]
fn a_member_whose_only_used_name_moved_takes_its_initializer_along() {
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
    let gnu = |name: &str, source: &str| t.cc_target("x86_64-w64-windows-gnu", name, source);
    let entry = ".text\n.globl entry\nentry: call f\ncall g\nret\n";
    let f = ".text\n.p2align 4\n.globl f\nf: ret\n";
    let g = ".text\n.p2align 4\n.globl g\ng: ret\n";
    let comdat = ".section .text$f,\"xr\",discard,f\n.p2align 4\n.globl f\nf: ret\n";
    let unused = ".text\n.p2align 4\n.globl unused\nunused: ret\n";
    let init = ".text\n.p2align 4\ninit: ret\n.section .CRT$XCU,\"dr\"\n.p2align 3\n.quad init\n";
    for flavor in ["ld.bfd", "ld.lld"] {
        for (case, (f, old, effect)) in
            [(f, "", init), (comdat, "", init), (f, unused, init), (f, "", "")].iter().enumerate()
        {
            let cache = t.path(&format!("cache-{flavor}-{case}"));
            let link = |[old, new]: [String; 2]| {
                gnu("entry.s", entry);
                gnu("old.s", &old);
                gnu("new.s", &new);
                let _ = std::fs::remove_file(t.path("members.lib"));
                run(Command::new("llvm-ar").current_dir(t.path("")).args([
                    "crsD",
                    "members.lib",
                    "old.obj",
                    "new.obj",
                ]));
                let output = Command::new(bald_executable())
                    .current_dir(t.path(""))
                    .args(["-flavor", flavor, "--no-fork", "--stats", "--incremental", "-m", "i386pep"])
                    .args(["--gc-sections", "-e", "entry", "-o", "app.exe", "entry.obj", "members.lib"])
                    .env("BALD_CACHE", &cache)
                    .checked_output();
                String::from_utf8(output.stderr).unwrap()
            };
            link([format!("{f}{old}{effect}"), g.into()]);
            let log = link([format!("{old}{effect}"), format!("{g}{f}")]);
            if effect.is_empty() {
                assert!(log.contains("patch-link"), "{flavor} {case}: {log}");
            } else {
                assert!(
                    log.contains("directives, initializers or TLS callbacks would go with it"),
                    "{flavor} {case}: {log}"
                );
            }
        }
    }
}

/// Code that nothing calls still loads the members it refers to, and those
/// load others, whose initializers run. Section GC keeps neither the code nor
/// what it refers to, so the image has no name for the references.
#[test]
fn a_member_that_only_collected_code_loaded_takes_its_initializers_along() {
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
    let gnu = |name: &str, source: &str| t.cc_target("x86_64-w64-windows-gnu", name, source);
    let entry = |used: &str| {
        format!(
            ".text\n.globl entry\nentry: ret\n.section .text$dead,\"xr\",one_only,dead\n.globl dead\ndead: {used}\nret\n"
        )
    };
    gnu("middle.s", ".data\n.globl d\nd: .quad f\n");
    for (case, effect) in [".section .CRT$XCU,\"dr\"\n.p2align 3\n.quad f\n", ""].into_iter().enumerate() {
        let last = |edit: &str| format!(".text\n.p2align 4\n.globl f\nf: {edit}\nret\n{effect}");
        for (step, (used, edit)) in [("lea d(%rip),%rax", ""), ("", "nop"), ("", "")].into_iter().enumerate() {
            gnu("entry.s", &entry(used));
            gnu("last.s", &last(edit));
            let _ = std::fs::remove_file(t.path("members.lib"));
            run(Command::new("llvm-ar").current_dir(t.path("")).args([
                "crsD",
                "members.lib",
                "middle.obj",
                "last.obj",
            ]));
            let output = Command::new(bald_executable())
                .current_dir(t.path(""))
                .args(["-flavor", "ld.bfd", "--no-fork", "--stats", "--incremental", "-m", "i386pep"])
                .args(["--gc-sections", "-e", "entry", "-o", "app.exe", "entry.obj", "members.lib"])
                .env("BALD_CACHE", t.path(&format!("cache-{case}")))
                .checked_output();
            let log = String::from_utf8(output.stderr).unwrap();
            if step == 1 {
                let expected = if effect.is_empty() { "patch-link" } else { "initializers or TLS callbacks would go" };
                assert!(log.contains(expected), "{case}: {log}");
            }
        }
    }
}

/// `middle` and `last` refer to each other, so the names of both still have a
/// user when `entry` stops calling `d`, but nothing loads either.
#[test]
fn members_that_only_refer_to_each_other_take_their_initializers_along() {
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
    let gnu = |name: &str, source: &str| t.cc_target("x86_64-w64-windows-gnu", name, source);
    let init = ".section .CRT$XCU,\"dr\"\n.p2align 3\n.quad f\n";
    let other = "call f\n";
    for (case, (kept, effect, edited)) in
        [("", init, false), ("", init, true), (other, init, false), ("", "", false)].into_iter().enumerate()
    {
        let mut log = String::new();
        for (used, edit) in [("call d", ""), ("nop", if edited { "nop\n" } else { "" })] {
            gnu("entry.s", &format!(".text\n.globl entry\nentry: {used}\n{kept}ret\n"));
            gnu("middle.s", &format!(".text\n.p2align 4\n.globl d\nd: {edit}lea f(%rip),%rax\nret\n"));
            gnu("last.s", &format!(".text\n.p2align 4\n.globl f\nf: {edit}lea d(%rip),%rax\nret\n{effect}"));
            let _ = std::fs::remove_file(t.path("members.lib"));
            run(Command::new("llvm-ar").current_dir(t.path("")).args([
                "crsD",
                "members.lib",
                "middle.obj",
                "last.obj",
            ]));
            let output = Command::new(bald_executable())
                .current_dir(t.path(""))
                .args(["-flavor", "ld.bfd", "--no-fork", "--stats", "--incremental", "-m", "i386pep"])
                .args(["--gc-sections", "-e", "entry", "-o", "app.exe", "entry.obj", "members.lib"])
                .env("BALD_CACHE", t.path(&format!("cache-{case}")))
                .checked_output();
            log = String::from_utf8(output.stderr).unwrap();
        }
        let full = kept.is_empty() && !effect.is_empty();
        let expected = if full { "initializers or TLS callbacks would go" } else { "patch-link" };
        assert!(log.contains(expected), "{case}: {log}");
    }
}

/// `--undefined-glob` keeps each definition it matches from section garbage
/// collection, one that an edit adds too.
#[test]
fn new_matches_of_an_undefined_glob_are_kept() {
    let Some(t) = P::with_extra_tools(&[]) else { return };
    let gnu = |name: &str, source: &str| t.cc_target("x86_64-w64-windows-gnu", name, source);
    gnu("entry.s", ".text\n.globl entry\nentry: call f\nret\n");
    let function = |name: &str, word: &str| {
        format!(".section .text${name},\"xr\",one_only,{name}\n.globl {name}\n{name}: mov ${word},%eax\nret\n")
    };
    let link = |out: &str, cache: &str| {
        let output = Command::new(bald_executable())
            .current_dir(t.path(""))
            .args(["-flavor", "ld.lld", "--no-fork", "--stats", "--incremental", "-m", "i386pep"])
            .args(["--gc-sections", "--undefined-glob=keep_*", "-e", "entry", "-o", out, "entry.obj", "edit.obj"])
            .env("BALD_CACHE", if cache == "0" { "0".into() } else { t.path(cache) })
            .checked_output();
        String::from_utf8(output.stderr).unwrap()
    };
    let first = function("f", "0x11111111") + &function("keep_a", "0x22222222");
    gnu("edit.s", &first);
    link("app.exe", "cache");
    gnu("edit.s", &(first + &function("keep_b", "0x33333333") + &function("drop", "0x44444444")));
    let log = link("app.exe", "cache");
    link("fresh.exe", "0");
    for out in ["app.exe", "fresh.exe"] {
        let image = std::fs::read(t.path(out)).unwrap();
        let has = |byte: u8| image.windows(4).any(|word| word == [byte; 4]);
        assert_eq!([0x22, 0x33, 0x44].map(has), [true, true, false], "{out}: {log}");
    }
}

/// The link warns of an `/aligncomm` name that no object has, and fails with
/// `/wx`: so does the link after the edit that removes it.
#[test]
fn a_removed_aligncomm_name_is_reported() {
    let Some(t) = P::with_extra_tools(&[]) else { return };
    let link = || {
        Command::new(bald_executable())
            .args(["-flavor", "lld-link", "--no-fork", "/incremental", "/nodefaultlib", "/entry:entry"])
            .args(["/subsystem:console", "/aligncomm:named,4", "/wx"])
            .arg(format!("/out:{}", t.path("app.exe").display()))
            .args([t.path("entry.obj"), t.path("edit.obj")])
            .output()
            .unwrap()
    };
    assemble(&t, "entry", ".text\n.globl entry\nentry: call used\nret\n");
    let edit = |more: &str| {
        assemble(
            &t,
            "edit",
            &format!(".text\n.globl used\nused: movl $1, %eax\nret\n.data\n.globl other\nother: .long 1\n{more}"),
        );
    };
    edit(".globl named\nnamed: .long 2\n");
    for _ in 0..2 {
        assert!(link().status.success());
    }
    edit("");
    let output = link();
    let log = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && log.contains("/aligncomm symbol named not found"), "{log}");
}

/// An object's directive that the link warns of is reported by the links
/// that reuse the image or patch another object, too.
#[test]
fn warnings_about_directives_are_repeated() {
    let Some(t) = P::with_extra_tools(&[]) else { return };
    let mingw: &[&str] = &["-flavor", "ld.bfd", "-m", "i386pep", "-e", "entry", "--incremental"];
    let msvc = &["-flavor", "lld-link", "/incremental", "/nodefaultlib", "/entry:entry", "/subsystem:console"];
    for (options, directive) in [(mingw, "-include:other"), (msvc, "/arm64xsameaddress:other")] {
        let link = || {
            let mut command = Command::new(bald_executable());
            command.args(options).args(["--no-fork", "--stats"]);
            command.args([t.path("entry.obj"), t.path("edit.obj")]);
            if options == mingw {
                command.arg("-o").arg(t.path("mingw.exe"));
            } else {
                command.arg(format!("/out:{}", t.path("msvc.exe").display()));
            }
            let output = command.output().unwrap();
            let log = String::from_utf8_lossy(&output.stderr).into_owned();
            assert!(output.status.success(), "{log}");
            log
        };
        let warned = |log: &str| log.lines().filter(|line| line.contains("warning: ")).count();
        let edit = |value: u32| {
            assemble(&t, "edit", &format!(".text\n.globl used\nused: movl ${value}, %eax\nret\n"));
        };
        let entry = |directive: &str| {
            assemble(
                &t,
                "entry",
                &format!(
                    ".section .drectve,\"yn\"\n.ascii \" {directive}\"\n\
                     .text\n.globl entry, other\nentry: call used\nother: ret\n"
                ),
            );
        };
        edit(1);
        entry(directive);
        assert_eq!(warned(&link()), 1);
        let log = link();
        assert!(log.contains("null-link"), "{log}");
        assert_eq!(warned(&log), 1, "{log}");
        edit(2);
        let log = link();
        assert!(log.contains("patch-link"), "{log}");
        assert_eq!(warned(&log), 1, "{log}");
        entry("");
        assert_eq!(warned(&link()), 0);
        assert_eq!(warned(&link()), 0);
    }
}

/// A warning about an archive member goes with the last use of the member.
#[test]
fn a_warning_about_a_member_goes_with_its_last_use() {
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
    let mingw: &[&str] = &["-flavor", "ld.bfd", "-m", "i386pep", "-e", "entry", "--incremental", "-o", "mingw.exe"];
    let msvc =
        &["-flavor", "lld-link", "/incremental", "/debug", "/nodefaultlib", "/entry:entry", "/subsystem:console"];
    let directive = ".section .drectve,\"yn\"\n.ascii \" -include:other\"\n";
    // Debug information that refers to a type server's PDB, which is missing.
    let types = ".section .debug$T,\"dr\"\n.long 4\n.short 34\n.short 0x1515\n.zero 16\n.long 1\n\
                 .asciz \"no.pdb\"\n.zero 5\n";
    for (options, section) in [(mingw, directive), (msvc, types)] {
        let link = || {
            let mut command = Command::new(bald_executable());
            command.current_dir(t.path("")).args(options).args(["--no-fork", "--stats", "entry.obj", "members.lib"]);
            let output = command.output().unwrap();
            let log = String::from_utf8_lossy(&output.stderr).into_owned();
            assert!(output.status.success(), "{log}");
            log
        };
        let entry = |body: &str| assemble(&t, "entry", &format!(".text\n.globl entry\nentry: {body}\nret\n"));
        assemble(&t, "work", &format!("{section}.text\n.globl work\nwork: ret\n"));
        let _ = std::fs::remove_file(t.path("members.lib"));
        run(Command::new("llvm-ar").current_dir(t.path("")).args(["crsD", "members.lib", "work.obj"]));
        entry("call work");
        assert!(link().contains("warning: "));
        // An edit that keeps the use keeps the warning.
        entry("nop\ncall work");
        let log = link();
        assert!(log.contains("patch-link") && log.contains("warning: "), "{log}");
        entry("nop");
        let log = link();
        assert!(!log.contains("warning: "), "{log}");
    }
}
