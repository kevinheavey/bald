//! A weak reference loads no archive member under lld-link, so what it
//! resolves to follows the strong references to the member's other names.

use bald_test_support_pe::pe::{P, bald_as_lld_link, pe_section_bytes, run, stderr};

/// The weak pointer in the patched image and in a fresh one, after `edits`
/// of the object holding the strong reference. The last link must be right
/// however it was made.
fn pointers(t: &P, (width, prefix): (usize, &str), triple: &str, weak: &str, edits: &[&str]) -> [bool; 2] {
    let word = if width == 4 { ".long" } else { ".quad" };
    let named = |text: &str| text.replace("WORD", word).replace('@', prefix);
    let user = t.assemble("weak.s", triple, &named(&format!(".data\n.weak @{weak}\n.p2align 3\nWORD @{weak}\n")));
    let entry = t.assemble(
        "entry.s",
        triple,
        &named(".text\n.globl @entry\n@entry: ret\n.section .rdata,\"dr\"\nWORD __imp_@other\n"),
    );
    let cache = t.path(&format!("cache-{prefix}{weak}-{}", edits.concat().replace('@', "-")));
    let mut out = [false; 2];
    for (step, edit) in edits.iter().enumerate() {
        let edited =
            t.assemble("edited.s", triple, &named(&format!(".section .rdata,\"dr\"\nWORD {edit}\n.long {step}\n")));
        for (at, name) in ["warm", "fresh"].into_iter().enumerate() {
            let image = t.path(&format!("{name}.exe"));
            let output = bald_as_lld_link(t.dir.path())
                .args(["/nodefaultlib", "/safeseh:no", "/entry:entry", "/subsystem:console", "/incremental"])
                .arg(format!("/out:{}", image.display()))
                .args([&t.path("member.lib"), &t.path("dll.lib"), &entry, &edited, &user])
                .env("BALD_CACHE", if at == 0 { cache.clone().into_os_string() } else { "0".into() })
                .output()
                .unwrap();
            assert!(output.status.success(), "{}", stderr(&output));
            out[at] = pe_section_bytes(&image, b".data")[..width].iter().any(|&byte| byte != 0);
        }
    }
    out
}

#[test]
fn a_weak_reference_follows_strong_references_to_the_members_other_names() {
    let Some(t) = P::with_extra_tools(&["llvm-dlltool", "llvm-ar"]) else { return };
    for (triple, machine, width, prefix) in
        [("x86_64-pc-windows-msvc", "i386:x86-64", 8, ""), ("i686-pc-windows-msvc", "i386", 4, "_")]
    {
        let at = (width, prefix);
        let member = t.assemble(
            "member.s",
            triple,
            &".text\n.globl @bound\n@bound: ret\n.globl @sibling\n@sibling: nop\nret\n".replace('@', prefix),
        );
        let _ = std::fs::remove_file(t.path("member.lib"));
        run(std::process::Command::new("llvm-ar").arg("rcs").arg(t.path("member.lib")).arg(member));
        std::fs::write(t.path("dll.def"), "LIBRARY dll.dll\nEXPORTS\nimported\nother\n").unwrap();
        run(bald_test_support_drivers::command_in("llvm-dlltool", t.path(""))
            .args(["-m", machine, "-d", "dll.def", "-l", "dll.lib"]));
        for (weak, strong) in
            [("bound", "@sibling"), ("bound", "@bound"), ("imported", "__imp_@imported"), ("imported", "@imported")]
        {
            assert_eq!(pointers(&t, at, triple, weak, &["7", strong]), [true; 2], "{triple} {weak} gained");
            assert_eq!(pointers(&t, at, triple, weak, &[strong, "7"]), [false; 2], "{triple} {weak} lost");
            assert_eq!(pointers(&t, at, triple, weak, &[strong, "7", "8"]), [false; 2], "{triple} {weak} lost");
        }
    }
}
