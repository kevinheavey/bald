//! lld-link's search for a library member's references follows link.exe
//! (LLD #193627): its own library first, then the libraries after it.
use crate::support::{assemble_for, link_incremental};
use bald_test_support_pe::pe::{P, has, run, tools};
use std::process::Command;

/// An archive member's new import of a name two import libraries export
/// binds to the library after the member's, as a full link binds it, not
/// to the first library a patch would take it from.
#[test]
fn a_member_s_new_import_binds_as_a_full_link_does() {
    if !tools() || !has("llvm-dlltool") || !has("llvm-lib") {
        return;
    }
    let t = P::new();
    for dll in ["fa", "fb"] {
        std::fs::write(t.path(&format!("{dll}.def")), format!("LIBRARY {dll}.dll\nEXPORTS\nprint\n")).unwrap();
        run(Command::new("llvm-dlltool")
            .args(["-m", "i386:x86-64", "-d"])
            .arg(t.path(&format!("{dll}.def")))
            .arg("-l")
            .arg(t.path(&format!("{dll}.lib"))));
    }
    let target = "x86_64-pc-windows-msvc";
    assemble_for(&t, target, "entry", ".text\n.globl entry\nentry:\n  call helper\n  ret\n");
    let helper = |body: &str| {
        assemble_for(&t, target, "helper", &format!(".text\n.globl helper\nhelper:\n{body}  ret\n"));
        let _ = std::fs::remove_file(t.path("h.lib"));
        run(Command::new("llvm-lib").arg(format!("/out:{}", t.path("h.lib").display())).arg(t.path("helper.obj")));
    };
    let inputs = ["entry.obj", "fa.lib", "h.lib", "fb.lib"];
    helper("  nop\n");
    link_incremental(&t, &inputs);
    helper("  call *__imp_print(%rip)\n");
    let log = link_incremental(&t, &inputs);
    assert!(log.contains("a library member needs a name that"), "{log}");
    let imports = Command::new("llvm-readobj").arg("--coff-imports").arg(t.path("app.exe")).output().unwrap();
    let imports = String::from_utf8_lossy(&imports.stdout);
    assert!(imports.contains("fb.dll") && !imports.contains("fa.dll"), "{imports}\n{log}");
}
