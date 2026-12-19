//! Inputs lld-link 23 links silently but Bald refuses, as MSVC link.exe
//! does: an image the loader would misread is worse than a failed link.
//! Their upstream ports stay ignored; these check the refusal.

use crate::run::{Case, cmd};

fn refused(test: &mut Case, args: &[&str], message: &str) {
    let mut command = vec!["lld-link"];
    command.extend(args);
    test.run(&[cmd(&command).fails().error("%t.err")]);
    let text = String::from_utf8_lossy(&test.read("%t.err")).into_owned();
    assert!(text.contains(message), "{text}");
}

/// A TLS directory longer than the initialized data that holds it would be
/// read past its section by the loader; lld-link writes it anyway.
#[test]
fn tls_directory_past_its_section_is_refused() {
    for (source, extra) in [("COFF/tls.test", None), ("COFF/tls32.test", Some("-safeseh:no"))] {
        let Some(mut test) = Case::start(source, &["x86"], &[]) else { return };
        test.exec(&["yaml2obj", "%s", "-o", "%t.obj"]);
        let mut args: Vec<&str> = extra.into_iter().collect();
        args.extend(["/out:%t.exe", "/entry:main", "%t.obj"]);
        refused(&mut test, &args, "TLS directory extends past its initialized output section");
    }
}

/// An x64 ADDR32 relocation to an address above 4 GiB: lld-link truncates
/// it, link.exe rejects it (LNK2017) unless /LARGEADDRESSAWARE:NO.
#[test]
fn overflowing_addr32_relocation_is_refused() {
    for (source, inputs) in [("COFF/reloc-x64.test", &["%t.obj"][..]), ("COFF/common.test", &["%t.obj", "%t.obj"])] {
        let Some(mut test) = Case::start(source, &["x86"], &[]) else { return };
        test.exec(&["yaml2obj", "%s", "-o", "%t.obj"]);
        let mut args = vec!["/out:%t.exe", "/entry:main"];
        args.extend(inputs);
        refused(&mut test, &args, "AMD64 ADDR32 relocation value");
    }
}
