//! A GOT load cannot address a thread-local variable's descriptor.
use bald_test_support_macho::macho::{Md, assert_success};

const TLV: &str = ".section __DATA,__thread_vars,thread_local_variables\n\
    .globl _tv\n_tv: .quad __tlv_bootstrap, 0, _tv$tlv$init\n\
    .section __DATA,__thread_data,thread_local_regular\n\
    _tv$tlv$init: .quad 1\n\
    .text\n.globl __tlv_bootstrap\n__tlv_bootstrap: ret\n";

/// lld: "GOT_LOAD relocation requires that symbol _tv not be thread-local".
/// A TLVP load of the same definition links.
#[test]
fn got_load_of_thread_local_definition_is_refused() {
    let Some(t) = Md::with_tools() else { return };
    let got = t.cc(
        "got.s",
        &format!(
            "{TLV}.globl _main\n.p2align 2\n_main: adrp x0, _tv@GOTPAGE\n\
             ldr x0, [x0, _tv@GOTPAGEOFF]\nret\n"
        ),
    );
    let (_, out) = t.link_to("got.out", &[&got], &["--no-fork", "-static", "-e", "_main"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "a GOT load of a TLV linked");
    assert!(stderr.contains("GOT relocation requires that symbol _tv not be thread-local"), "{stderr}");
    let tlvp = t.cc(
        "tlvp.s",
        &format!(
            "{TLV}.globl _main\n.p2align 2\n_main: adrp x0, _tv@TLVPPAGE\n\
             ldr x0, [x0, _tv@TLVPPAGEOFF]\nret\n"
        ),
    );
    let (_, out) = t.link_to("tlvp.out", &[&tlvp], &["--no-fork", "-static", "-e", "_main"]);
    assert_success(&out, "TLVP load of a TLV");
}

/// `section$end$` of the section before the descriptors has the address of the
/// first one, and `section$start$` of their own does too. Neither is a variable.
#[test]
fn section_bounds_beside_thread_local_descriptors_are_addresses() {
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc(
        "bounds.s",
        &format!(
            ".section __DATA,__before\n.p2align 3\n_before: .quad 1\n{TLV}.globl _main\n.p2align 2\n_main:\n\
             adrp x0, section$end$__DATA$__before@GOTPAGE\nldr x0, [x0, section$end$__DATA$__before@GOTPAGEOFF]\n\
             adrp x1, section$start$__DATA$__thread_vars@PAGE\n\
             add x1, x1, section$start$__DATA$__thread_vars@PAGEOFF\nret\n.no_dead_strip _before\n"
        ),
    );
    let (image, out) = t.link_to("bounds.out", &[&object], &["--no-fork", "-static", "-e", "_main"]);
    assert_success(&out, "bounds beside thread-local descriptors");
    let bytes = std::fs::read(&image).unwrap();
    let (_, sections) = bald_test_support_macho::image::macho_sections(&bytes);
    let section = |name: &str| sections.iter().find(|s| s.name == name).unwrap();
    let before = section("__before");
    assert_eq!(before.address + before.size, section("__thread_vars").address, "the sections must touch");
}

/// A bundle's references to its `-bundle_loader`'s exports are checked as
/// a dylib's are: a GOT load of the loader's thread-local variable, or a TLV
/// load of its function, is refused as ld64.lld refuses it. Unchecked, the
/// bundle read the descriptor as the variable, or called a function as a
/// descriptor's thunk.
#[test]
fn bundle_loader_exports_keep_their_thread_local_kind() {
    let Some(t) = Md::with_tools() else { return };
    let sdk = bald_test_support_macho::macho::Sdk::or_stand_in();
    let host =
        t.cc("host.c", "__thread int val = 1;\nint foo(void) { return val; }\nint main(void) { return foo(); }\n");
    let host = t.link_to_ok("host", &[&host], &sdk.with(&["-export_dynamic"]));
    let host = host.to_str().unwrap();
    let access = |name: &str, symbol: &str, page: &str| {
        let src = format!(
            ".globl _entry\n.p2align 2\n_entry: adrp x0, {symbol}@{page}PAGE\n\
             ldr x0, [x0, {symbol}@{page}PAGEOFF]\nret\n"
        );
        t.cc(name, &src)
    };
    for (input, refusal) in [
        (access("got.s", "_val", "GOT"), "symbol _val not be thread-local"),
        (access("tlvfoo.s", "_foo", "TLVP"), "symbol _foo be thread-local"),
    ] {
        let (_, out) = t.link_to("plugin.bundle", &[&input], &sdk.with(&["-bundle", "-bundle_loader", host]));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && stderr.contains(refusal), "{stderr}");
    }
    let tlv = access("tlv.s", "_val", "TLVP");
    let (_, out) = t.link_to("plugin.bundle", &[&tlv], &sdk.with(&["-bundle", "-bundle_loader", host]));
    assert_success(&out, "a TLV load of the loader's thread-local variable");
}

/// A GOT load must be a 64-bit `ldr`: a narrower load of a slot the image
/// defines cannot be relaxed to an `add`, and kept as a load it read the
/// definition's bytes, not its address. Refused like ld64.lld's
/// "invalid LDR" check.
#[test]
fn got_loads_narrower_than_a_pointer_are_refused() {
    let Some(t) = Md::with_tools() else { return };
    for (name, load) in [("w.s", "ldr w0"), ("sw.s", "ldrsw x0")] {
        let object = t.cc(
            name,
            &format!(
                ".globl _main\n.p2align 2\n_main: adrp x8, _gv@GOTPAGE\n\
                 {load}, [x8, _gv@GOTPAGEOFF]\nret\n.data\n.globl _gv\n.p2align 3\n_gv: .quad 1\n"
            ),
        );
        let (_, out) = t.link_to(&format!("{name}.out"), &[&object], &["--no-fork", "-static", "-e", "_main"]);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{load} GOT load linked");
        assert!(stderr.contains("is not a 64-bit LDR"), "{stderr}");
    }
}

/// Thread-local descriptors are rewritten to template offsets per input:
/// an input whose `__thread_vars` is 16-byte aligned is padded away from
/// the one before it, and walking the whole section in 24-byte steps left
/// later descriptors holding absolute addresses, or refused the section as
/// a partial descriptor.
#[test]
fn padded_thread_local_descriptors_all_hold_template_offsets() {
    let Some(t) = Md::with_tools() else { return };
    let first = t.cc(
        "first.s",
        &format!("{TLV}.globl _main\n.p2align 2\n_main: adrp x0, _tv@TLVPPAGE\nldr x0, [x0, _tv@TLVPPAGEOFF]\nret\n"),
    );
    let padded = |name: &str| {
        t.cc(
            &format!("{name}.s"),
            &format!(
                ".section __DATA,__thread_vars,thread_local_variables\n.p2align 4\n\
                 .globl _{name}\n_{name}: .quad __tlv_bootstrap, 0, _{name}$tlv$init\n\
                 .section __DATA,__thread_data,thread_local_regular\n.p2align 3\n_{name}$tlv$init: .quad 7\n"
            ),
        )
    };
    let (second, third) = (padded("second"), padded("third"));
    let (image, out) = t.link_to("padded.out", &[&first, &second, &third], &["--no-fork", "-static", "-e", "_main"]);
    assert_success(&out, "padded descriptors");
    let bytes = std::fs::read(&image).unwrap();
    let (_, sections) = bald_test_support_macho::image::macho_sections(&bytes);
    let vars = sections.iter().find(|s| s.name == "__thread_vars").unwrap();
    let template: u64 = (sections.iter()).filter(|s| matches!(s.flags & 0xff, 0x11 | 0x12)).map(|s| s.size).sum();
    for name in ["_tv", "_second", "_third"] {
        let at = bald_test_support_macho::macho::sym_addr(&image, name);
        let field = vars.file_offset as usize + (at - vars.address) as usize + 16;
        let offset = u64::from_le_bytes(bytes[field..field + 8].try_into().unwrap());
        assert!(offset < template, "{name}: descriptor holds {offset:#x}, template is {template:#x}");
    }
}
