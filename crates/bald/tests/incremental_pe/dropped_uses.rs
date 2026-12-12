//! Edits that stop using an import or a name.
use crate::support::{assemble, link_incremental};
use bald_test_support_base::bald_executable;
use bald_test_support_pe::pe::{P, has, run, tools};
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
    if !tools() || !has("llvm-dlltool") || !has("llvm-readobj") {
        return;
    }
    let t = P::new();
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
    let output = Command::new("llvm-readobj").arg("--coff-imports").arg(image).output().unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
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
    if !tools() || !has("llvm-dlltool") || !has("llvm-readobj") {
        return;
    }
    let t = P::new();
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
    let output = Command::new(bald_executable())
        .args(["--no-fork", "/incremental", "/nodefaultlib", "/entry:entry", "/subsystem:console"])
        .args(["/opt:noref", "/safeseh:no", "/machine:x64"])
        .arg(format!("/out:{}", t.path("fresh.exe").display()))
        .args(inputs.iter().map(|input| t.path(input)))
        .env("BALD_CACHE", "0")
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let fresh = imported_names(&t.path("fresh.exe"));
    assert!(!fresh.iter().any(|line| line.starts_with("Symbol: two ")), "{fresh:?}");
    assert_eq!(imported_names(&t.path("app.exe")), fresh, "{log}");
}

/// An archive member that stops using a name only it used, as an edit that
/// deletes a string literal does, is still needed: its own use of the name
/// never pulled it in.
#[test]
fn a_member_dropping_its_own_name_still_patches() {
    if !tools() || !has("llvm-ar") {
        return;
    }
    let t = P::new();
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
    if !tools() || !has("llvm-ar") {
        return;
    }
    let t = P::new();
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
    if !tools() || !has("llvm-ar") {
        return;
    }
    let t = P::new();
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
