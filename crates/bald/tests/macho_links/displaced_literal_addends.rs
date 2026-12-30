use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_macho::image::{read_at_vmaddr, section, segments};
use bald_test_support_macho::macho::{Md, sym_addr};
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(t: &Md, object: &Path, cache: bool) -> (PathBuf, String) {
    link_with(t, object, cache, &[])
}

fn link_with(t: &Md, object: &Path, cache: bool, extra: &[&str]) -> (PathBuf, String) {
    let dir = t.path(if cache { "cached" } else { "fresh" });
    std::fs::create_dir_all(&dir).unwrap();
    let image = dir.join("app");
    let out = Command::new(bald_executable())
        .args([
            "--no-fork",
            "--stats",
            "--incremental",
            "-arch",
            "arm64",
            "-static",
            "-platform_version",
            "macos",
            "11",
            "11",
            "-dead_strip",
            "-e",
            "_main",
            "-o",
        ])
        .arg(&image)
        .args(extra)
        .arg(object)
        .env("BALD_CACHE", if cache { t.path("cache") } else { "0".into() })
        .checked_output();
    (image, String::from_utf8_lossy(&out.stderr).into_owned())
}

fn pointer_target(image: &Path) -> Vec<u8> {
    let data = std::fs::read(image).unwrap();
    let ptr = sym_addr(image, "_ptr");
    let value = read_at_vmaddr(&data, ptr, 8).unwrap();
    let target = Le::get_at::<u64>(&value, 0);
    let bytes = (target..).map_while(|at| read_at_vmaddr(&data, at, 1)).map(|byte| byte[0]);
    bytes.take_while(|&byte| byte != 0).collect()
}

fn pointer_source(offset: i64) -> String {
    format!(
        ".text\n.globl _main\n_main:\n adrp x0,_ptr@PAGE\n ldr x0,[x0,_ptr@PAGEOFF]\n ldrb w0,[x0]\n ret\n\
         .cstring\nl_base: .asciz \"abc\"\n.asciz \"XYZ\"\n.asciz \"def\"\n\
         .data\n.globl _ptr\n_ptr: .quad l_base+{offset}\n.subsections_via_symbols\n"
    )
}

#[test]
fn implicit_pointer_addends_keep_the_literal_they_address() {
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc("pointer.s", &pointer_source(5));
    let (image, _) = link(&t, &object, false);
    assert_eq!(pointer_target(&image), b"YZ");
    // The end of a string is not the next one, so nothing keeps that.
    let object = t.cc("pointer.s", &pointer_source(4));
    let (image, _) = link(&t, &object, false);
    let data = std::fs::read(&image).unwrap();
    let strings = section(&data, "__cstring").unwrap();
    let end = Le::get_at::<u64>(&read_at_vmaddr(&data, sym_addr(&image, "_ptr"), 8).unwrap(), 0);
    assert_eq!((read_at_vmaddr(&data, end - 4, 4).as_deref(), end), (Some(&b"abc\0"[..]), strings.address + 4));
}

/// Relinked in full (`-no_uuid` keeps a static image from being patched),
/// the image is a scratch link's; patched, it keeps the literals it had,
/// and the pointer reaches the one its new addend names.
#[test]
fn edited_implicit_addends_invalidate_retained_liveness() {
    for patched in [false, true] {
        let Some(t) = Md::with_tools() else { return };
        let extra: &[&str] = if patched { &[] } else { &["-no_uuid"] };
        let object = t.cc("pointer.s", &pointer_source(5));
        let (image, _) = link_with(&t, &object, true, extra);
        assert_eq!(pointer_target(&image), b"YZ");
        t.cc("pointer.s", &pointer_source(8));
        let (image, stats) = link_with(&t, &object, true, extra);
        assert_eq!(pointer_target(&image), b"def", "{stats}");
        assert_eq!(stats.contains("patch-link"), patched, "{stats}");
        let (fresh, _) = link_with(&t, &object, false, extra);
        if !patched {
            let same = std::fs::read(&image).unwrap() == std::fs::read(fresh).unwrap();
            assert!(same, "cached image differs from a scratch link");
        }
        let (image, _) = link_with(&t, &object, true, extra);
        assert_eq!(pointer_target(&image), b"def");
    }
}

#[test]
fn negative_explicit_addends_keep_earlier_literal_atoms() {
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc("negative.s", ".text\n.globl _main\n_main:\n adrp x0,l_base+4@PAGE\n add x0,x0,l_base+4@PAGEOFF\n ldrb w0,[x0]\n ret\n.cstring\n.asciz \"XYZ\"\nl_base: .asciz \"abc\"\n.asciz \"def\"\n.subsections_via_symbols\n");
    // Older LLVM assemblers fail to mask a negative ADDEND's 24-bit value.
    // Start with their valid +4 record and change only that signed field.
    let mut data = std::fs::read(&object).unwrap();
    let mut changed = 0;
    for segment in segments(&data) {
        for s in segment.sections {
            for i in 0..s.nreloc as usize {
                let at = s.reloff as usize + i * 8 + 4;
                let info = Le::get_at::<u32>(&data, at);
                if info >> 28 == 10 {
                    data[at..at + 4].copy_from_slice(&((info & 0xff00_0000) | 0x00ff_fffc).to_le_bytes());
                    changed += 1;
                }
            }
        }
    }
    assert_eq!(changed, 2);
    std::fs::write(&object, data).unwrap();
    let (image, _) = link(&t, &object, false);
    let data = std::fs::read(image).unwrap();
    let text = section(&data, "__text").unwrap();
    let at = text.file_offset as usize;
    let adrp = Le::get_at::<u32>(&data, at);
    let pages = bald_aarch64_encoding::adr_immediate(adrp) << 12;
    let address = (text.address & !0xfff).wrapping_add_signed(pages)
        + u64::from((Le::get_at::<u32>(&data, at + 4) >> 10) & 0xfff);
    assert_eq!(read_at_vmaddr(&data, address, 4).as_deref(), Some(&b"XYZ\0"[..]));
}

#[test]
fn global_literal_labels_keep_the_literal_their_addend_reaches() {
    // arm64 resolves a non-weak global C string label plus an offset through
    // the later string, so -dead_strip must keep that string too.
    let Some(t) = Md::with_tools() else { return };
    let source = pointer_source(5).replace("l_base", "_g").replace(".cstring\n", ".cstring\n.globl _g\n");
    let object = t.cc("global.s", &source);
    let (image, _) = link(&t, &object, false);
    assert_eq!(pointer_target(&image), b"YZ");
}

#[test]
fn relocatable_links_keep_literals_a_label_offset_spans_unfolded() {
    // `-r` copies `l_base+5` as written: folding "XYZ" into the first
    // object's copy would leave the offset in "def".
    let Some(t) = Md::with_tools() else { return };
    let first = t.cc("first.s", ".cstring\n.asciz \"qq\"\n.asciz \"XYZ\"\n.subsections_via_symbols\n");
    let second = t.cc("pointer.s", &pointer_source(5));
    let merged = t.path("merged.o");
    Command::new(bald_executable())
        .args(["--no-fork", "-r", "-arch", "arm64", "-o"])
        .args([&merged, &first, &second])
        .env("BALD_CACHE", "0")
        .checked_output();
    let (image, _) = link(&t, &merged, false);
    assert_eq!(pointer_target(&image), b"YZ");
}

/// x86-64 names a label with no symbol before it by section, whose address in
/// the object file the assembler folds into the field. Bald took the rest for
/// an offset from the string. That reached the string before, which is folded
/// into its first copy here.
#[test]
fn differences_from_a_section_keep_their_literal() {
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc_for(
        "x86_64-apple-macos11",
        "difference.s",
        ".text\n.globl _main\n_main: leaq _ptr(%rip),%rax\n ret\n\
         .data\n.p2align 4\nLfrom: .quad l_base - Lfrom\n.quad l_base + 5 - Lfrom\n.globl _ptr\n_ptr: .quad 0\n\
         .cstring\n.asciz \"0123456789abcdef\"\n.asciz \"xy\"\n.asciz \"0123456789abcdef\"\nl_base: .asciz \"abc\"\n.asciz \"def\"\n\
         .subsections_via_symbols\n",
    );
    let image = t.link_ok(&[&object], &["-static", "-arch", "x86_64", "-e", "_main"]);
    let data = std::fs::read(&image).unwrap();
    let from = section(&data, "__data").unwrap().address;
    for (at, text) in [(from, &b"abc\0"[..]), (from + 8, b"ef\0")] {
        let distance = Le::get_at::<u64>(&read_at_vmaddr(&data, at, 8).unwrap(), 0);
        assert_eq!(read_at_vmaddr(&data, from.wrapping_add(distance), text.len()).as_deref(), Some(text));
    }
}

/// Turn each `ARM64_RELOC_SUBTRACTOR` into an `ARM64_RELOC_ADDEND` of `addend`.
fn state_addends(object: &Path, addend: u32) {
    let mut data = std::fs::read(object).unwrap();
    let mut changed = 0;
    for s in segments(&data).into_iter().flat_map(|segment| segment.sections) {
        for i in 0..s.nreloc as usize {
            let at = s.reloff as usize + i * 8 + 4;
            let info = Le::get_at::<u32>(&data, at);
            if info >> 28 == 1 {
                data[at..at + 4].copy_from_slice(&(10 << 28 | info & 0x0600_0000 | addend).to_le_bytes());
                changed += 1;
            }
        }
    }
    assert_eq!(changed, 1);
    std::fs::write(object, data).unwrap();
}

/// A pointer can have an addend in its field and another in the record
/// before it. ld64.lld adds them up.
#[test]
fn pointers_add_a_stated_addend_to_the_stored_one() {
    let Some(t) = Md::with_tools() else { return };
    let object = t.cc("stated.s", &pointer_source(4).replace("l_base+4", "l_base - _main + 4"));
    state_addends(&object, 4);
    let (image, _) = link(&t, &object, false);
    assert_eq!(pointer_target(&image), b"def");
}

#[test]
fn bound_pointers_add_a_stated_addend_to_the_stored_one() {
    let Some(t) = crate::support::macos11_fixture() else { return };
    let source = ".text\n_f: ret\n.data\n.globl _pointer\n_pointer: .quad _target - _f + 16\n";
    let object = t.asm("arm64", source);
    state_addends(&object, 8);
    let provider = t.asm("arm64", ".data\n.globl _target\n_target: .quad 123\n");
    let flags = ["-dylib", "-install_name", "/provider.dylib"];
    let library = t.link("arm64", false, &[&provider], &flags, true).0.unwrap();
    let image = t.link("arm64", false, &[&object, &library], &["-dylib", "-no_fixup_chains"], true).0.unwrap();
    let binds = bald_test_support_macho::macho::objdump(&["--macho", "--bind"], &image);
    assert!(binds.contains(" 24 provider "), "{binds}");
}
