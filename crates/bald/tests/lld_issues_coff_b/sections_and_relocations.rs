//! Section grouping and alignment, guard tables and relocation edge cases.

use crate::{available, console, lld_link, ok, s, stderr, with, x64};
use bald_test_support_pe::coff_object::{TEXT, coff_object, section, sym};
use bald_test_support_pe::pe::{P, header_field, hex, pe_section, readobj};

fn words(bytes: &[u8]) -> Vec<u64> {
    bytes.chunks_exact(8).map(|chunk| u64::from_le_bytes(chunk.try_into().unwrap())).collect()
}

/// LLD #53620: a writable `.CRT$XIB` (from `#pragma data_seg`) next to the CRT's read-only
/// `.CRT$XIA`/`.CRT$XIZ` markers must still be placed between them in one `.CRT` grouping, or
/// the startup initializer is never run.
#[test]
fn lld_53620_writable_crt_initializer_sorts_between_markers() {
    if !available(&[]) {
        return;
    }
    let t = P::new();
    let crt = x64(
        &t,
        "crt",
        ".text\n.globl entry\nentry: ret\n\
         .section .CRT$XIA,\"dr\"\n.globl xi_a\nxi_a: .quad 0\n\
         .section .CRT$XIZ,\"dr\"\n.globl xi_z\nxi_z: .quad 0\n\
         .data\n.quad xi_a\n.quad xi_z\n.quad xib\n",
    );
    let initializer = x64(&t, "xib", ".section .CRT$XIB,\"dw\"\n.globl xib\nxib: .quad entry\n");
    let flags = console("a.exe");
    ok(&lld_link(&t, &with(&flags, &[s(&crt), s(&initializer)])));
    let pointers = words(&pe_section(&t.path("a.exe"), b".data").1);
    let (xi_a, xi_z, xib) = (pointers[0], pointers[1], pointers[2]);
    assert!(xi_a < xib && xib < xi_z, "XIA {xi_a:#x} XIB {xib:#x} XIZ {xi_z:#x}");
}

/// A `_load_config_used` whose guard fields name the linker's guard symbols.
const LOAD_CONFIG: &str = ".section .rdata,\"dr\"\n.p2align 3\n.globl _load_config_used\n_load_config_used:\n\
    .long 0x140\n.fill 0x58-4,1,0\n.quad __guard_check_icall_fptr\n.quad __guard_dispatch_icall_fptr\n\
    .quad __guard_fids_table\n.quad __guard_fids_count\n.long __guard_flags\n.fill 0x108-0x7c,1,0\n\
    .quad __guard_eh_cont_table\n.quad __guard_eh_cont_count\n.fill 0x140-0x118,1,0\n\
    .data\n.globl __guard_check_icall_fptr, __guard_dispatch_icall_fptr\n\
    __guard_check_icall_fptr: .quad 0\n__guard_dispatch_icall_fptr: .quad 0\n";

/// LLD #57331: with `/guard:cf /guard:ehcont` (as separate options, the way clang's `-Wl,`
/// passes them), the load configuration's EH continuation table must list the `.gehcont$y`
/// targets instead of being empty.
#[test]
fn lld_57331_separate_guard_ehcont_option_fills_table() {
    if !available(&[]) {
        return;
    }
    let t = P::new();
    let object = x64(
        &t,
        "eh",
        ".globl @feat.00\n@feat.00 = 0x4800\n.text\n.globl entry\nentry: call f\ncont: ret\n.globl f\nf: ret\n\
         .section .gehcont$y,\"dr\"\n.symidx cont\n",
    );
    let config = x64(&t, "lc", LOAD_CONFIG);
    let flags = console("e.exe");
    ok(&lld_link(&t, &with(&flags, &[s(&object), s(&config), "/guard:cf", "/guard:ehcont"])));
    let load_config = readobj(&["--coff-load-config"], &t.path("e.exe"));
    let count = load_config
        .lines()
        .find_map(|line| line.trim().strip_prefix("GuardEHContinuationCount:"))
        .unwrap_or_else(|| panic!("{load_config}"));
    assert_eq!(count.trim(), "1", "{load_config}");
}

/// LLD #62148: an `IMAGE_REL_AMD64_ABSOLUTE` (type 0) relocation is a no-op placeholder per
/// the PE specification, but lld-link rejects it as an unsupported relocation type.
#[test]
fn lld_62148_amd64_absolute_relocation_is_ignored() {
    if !available(&[]) {
        return;
    }
    let t = P::new();
    let body = [0xc3, 0x90, 0x90, 0x90, 0xaa, 0xbb, 0xcc, 0xdd];
    let object = t.path("abs.obj");
    std::fs::write(
        &object,
        coff_object(&[section(".text", &body, TEXT, &[(4, 0, 0)])], &[sym("entry", 0, 1, 2)], 0x8664),
    )
    .unwrap();
    let flags = console("abs.exe");
    ok(&lld_link(&t, &with(&flags, &[s(&object)])));
    let (_, text) = pe_section(&t.path("abs.exe"), b".text");
    assert_eq!(&text[..8], &body, "the ABSOLUTE relocation changed its field");
}

/// LLD #65855: an empty section that is referenced by a relocation (a pointer to a zero-sized
/// object, as Rust emits for empty linker-section arrays) is dropped and the reference is
/// rejected as being into a discarded section; it must link.
#[test]
#[ignore = "Bald has this bug (LLD #65855): a reference into an empty section is rejected as into a discarded section"]
fn lld_65855_reference_to_empty_section_links() {
    if !available(&[]) {
        return;
    }
    let t = P::new();
    let object = x64(
        &t,
        "zst",
        ".text\n.globl entry\nentry: ret\n.section .nothing,\"dr\"\nnothing:\n\
         .section .rdata,\"dr\"\n.globl keep\nkeep: .quad nothing\n",
    );
    let flags = console("z.exe");
    ok(&lld_link(&t, &with(&flags, &[s(&object), "/include:keep"])));
}

/// LLD #107124: an `IMAGE_REL_AMD64_ADDR32` to a symbol above 4 GiB (default x64 image base
/// 0x140000000) is silently truncated; the link must fail with a range diagnostic.
#[test]
fn lld_107124_out_of_range_addr32_is_diagnosed() {
    if !available(&[]) {
        return;
    }
    let t = P::new();
    let object =
        x64(&t, "a32", ".text\n.globl entry\nentry: movl target, %eax\nret\n.data\n.globl target\ntarget: .long 0\n");
    let flags = console("a32.exe");
    let output = lld_link(&t, &with(&flags, &[s(&object), "/base:0x140000000", "/fixed"]));
    assert!(!output.status.success(), "a truncated ADDR32 relocation was accepted");
    let error = stderr(&output);
    assert!(error.contains("ADDR32") || error.contains("range") || error.contains("32 bits"), "{error}");
}

/// LLD #137043: a section aligned to 8192 in a COFF object is placed with only the default
/// `/ALIGN:4096`; link.exe rejects this (LNK1164). Either the link fails or the section's
/// alignment is honoured, never silently broken.
#[test]
#[ignore = "Bald has this bug (LLD #137043): an 8192-byte section alignment above /ALIGN is silently ignored"]
fn lld_137043_section_alignment_above_align_is_not_ignored() {
    if !available(&[]) {
        return;
    }
    let t = P::new();
    let object = x64(
        &t,
        "al",
        ".text\n.globl entry\nentry: ret\n.fill 5000,1,0xcc\n\
         .data\n.p2align 13\n.globl big\nbig: .quad 1\n.quad big\n",
    );
    let flags = console("al.exe");
    let output = lld_link(&t, &with(&flags, &[s(&object)]));
    if !output.status.success() {
        return;
    }
    let image = t.path("al.exe");
    let base = hex(&header_field(&image, "ImageBase"));
    let big = words(&pe_section(&image, b".data").1)[1];
    assert_eq!((big - base) % 8192, 0, "big at RVA {:#x}", big - base);
}
