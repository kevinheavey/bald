use crate::{asm, asm_for, console, ready, stderr_of};
use bald_test_support_pe::pe::{bald_as_lld_link, header_field, readobj};

/// Output section names of `image`, in header order.
fn section_names(image: &std::path::Path) -> Vec<String> {
    readobj(&["--sections"], image)
        .lines()
        .filter_map(|line| line.trim().strip_prefix("Name: "))
        .map(|name| name.split(" (").next().unwrap().to_owned())
        .collect()
}

/// LLD #35562: `/merge:` chains must be followed to the final name:
/// `/merge:.CRT=.rdata /merge:.rdata=.other` puts `.CRT` in `.other`.
#[test]
fn lld_35562_merge_chains_resolve_transitively() {
    let Some(t) = ready() else { return };
    let object = asm(
        &t,
        "mg",
        ".text\n.globl mainCRTStartup\nmainCRTStartup: ret\n\
         .section .CRT$XCU,\"dr\"\n.quad 1\n.section .rdata,\"dr\"\n.quad 2\n",
    );
    let image = t.path("mg.exe");
    let output =
        console(&t, &image).args(["/merge:.CRT=.rdata", "/merge:.rdata=.other"]).arg(&object).output().unwrap();
    assert!(output.status.success(), "{}", stderr_of(&output));
    let names = section_names(&image);
    assert!(names.iter().any(|name| name == ".other"), "{names:?}");
    assert!(!names.iter().any(|name| name == ".CRT" || name == ".rdata"), "{names:?}");
}

/// LLD #39727: sections that end up empty and are dropped still had their
/// headers counted in SizeOfHeaders (0x400 instead of 0x200 for a
/// one-section image).
#[test]
#[ignore = "Bald shares LLD #39727: SizeOfHeaders still counts the headers of dropped empty sections"]
fn lld_39727_size_of_headers_ignores_dropped_empty_sections() {
    let Some(t) = ready() else { return };
    let object = asm(
        &t,
        "sh",
        ".text\n.globl mainCRTStartup\nmainCRTStartup: xorl %eax, %eax\n ret\n.data\n.bss\n.section .rdata,\"dr\"\n",
    );
    let image = t.path("sh.exe");
    let output = console(&t, &image).arg(&object).output().unwrap();
    assert!(output.status.success(), "{}", stderr_of(&output));
    assert_eq!(section_names(&image), [".text"]);
    assert_eq!(header_field(&image, "FileAlignment"), "512");
    assert_eq!(header_field(&image, "SizeOfHeaders"), "512");
}

/// LLD #44456: with `/merge:.rdata=.text`, LLD wrote `.00cfg` and `.voltbl`
/// sections that link.exe does not: link.exe merges `.00cfg` into `.rdata`
/// and consumes the `.voltbl` volatile metadata instead of emitting it.
#[test]
#[ignore = "Bald shares LLD #44456: the .voltbl volatile-metadata section is copied to the image"]
fn lld_44456_no_00cfg_or_voltbl_sections() {
    let Some(t) = ready() else { return };
    let object = asm_for(
        &t,
        "i686-windows-msvc",
        "cfg",
        ".text\n.globl _mainCRTStartup\n_mainCRTStartup: movl $42, %eax\n ret\n.long ___guard_x\n\
         .section .rdata,\"dr\"\n.long 7\n\
         .section .00cfg,\"dr\"\n.globl ___guard_x\n___guard_x: .long 0\n\
         .section .voltbl,\"dr\"\n.long 0x10\n",
    );
    let image = t.path("cfg.exe");
    let output = bald_as_lld_link(t.dir.path())
        .args(["/machine:x86", "/safeseh:no", "/entry:mainCRTStartup", "/subsystem:console", "/nodefaultlib"])
        .arg("/merge:.rdata=.text")
        .arg(format!("/out:{}", image.display()))
        .arg(&object)
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", stderr_of(&output));
    let names = section_names(&image);
    assert!(!names.iter().any(|name| name == ".00cfg" || name == ".voltbl"), "{names:?}");
}
