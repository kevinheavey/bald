#![cfg(target_os = "linux")]

use crate::support::assemble;
use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, scratch_dir, write_fixture};
use std::path::{Path, PathBuf};
use std::process::Command;

fn gas(dir: &Path, name: &str, source: &str) -> PathBuf {
    let src =
        write_fixture(dir.join(format!("{name}.s")), format!("{source}\n.section .note.GNU-stack,\"\",@progbits\n"));
    let obj = dir.join(format!("{name}.o"));
    Command::new("as").arg(&src).arg("-o").arg(&obj).checked_output();
    obj
}

fn linked(dir: &Path, personality: &str, args: &[&str]) {
    Command::new(bald_as(dir, personality)).current_dir(dir).env("BALD_CACHE", "0").args(args).checked_output();
}

fn readelf(args: &[&str], image: &Path) -> String {
    let out = Command::new("readelf").args(args).arg(image).checked_output();
    String::from_utf8(out.stdout).unwrap()
}

/// The PT_TLS header's fields, as `readelf -lW` prints them: offset, vaddr,
/// paddr, filesz, memsz, align.
fn pt_tls(image: &Path) -> Option<[u64; 6]> {
    let text = readelf(&["-lW"], image);
    let line = text.lines().find(|line| line.trim_start().starts_with("TLS "))?;
    let fields: Vec<u64> = line
        .split_whitespace()
        .skip(1)
        .filter_map(|field| u64::from_str_radix(field.trim_start_matches("0x"), 16).ok())
        .collect();
    Some([fields[0], fields[1], fields[2], fields[3], fields[4], fields[5]])
}

/// `name`'s `(address, sh_addralign)` from `readelf -SW`.
fn section(image: &Path, name: &str) -> (u64, u64) {
    let text = readelf(&["-SW"], image);
    let line = text
        .lines()
        .find(|line| line.split_whitespace().nth(1) == Some(name) || line.split_whitespace().nth(2) == Some(name))
        .unwrap_or_else(|| panic!("no {name} in {text}"));
    let after = line.split_once(']').unwrap().1;
    let fields: Vec<&str> = after.split_whitespace().collect();
    (u64::from_str_radix(fields[2], 16).unwrap(), fields.last().unwrap().parse().unwrap())
}

/// `name`'s `st_value` in `.symtab`.
fn symbol_value(image: &Path, name: &str) -> u64 {
    let text = readelf(&["-sW"], image);
    text.lines()
        .find_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.len() >= 8 && fields[7] == name).then(|| u64::from_str_radix(fields[1], 16).unwrap())
        })
        .unwrap_or_else(|| panic!("no {name} in {text}"))
}

#[test]
fn a34_tlslayout_01_gnu_empty_tls_sections_do_not_shape_pt_tls() {
    let t = &scratch_dir();
    gas(
        t,
        "a",
        ".section .tbss.x,\"awT\",@nobits\n.balign 64\nbx:\n\
         .section .tdata.y,\"awT\",@progbits\n.balign 4\ndy: .long 7\n\
         .text\n.globl _start\n_start: movq $dy@tpoff, %rax\n ret",
    );
    linked(t, "ld", &["a.o", "-o", "a.out"]);
    let tls = pt_tls(&t.join("a.out")).expect("PT_TLS");
    assert_eq!((tls[3], tls[4]), (4, 4), "PT_TLS filesz/memsz (GNU ld: 4/4): {tls:x?}");
    assert_eq!(tls[5], 64, "GNU preserves the merged template alignment even after dropping empty .tbss");

    gas(t, "b", ".section .tdata.e,\"awT\",@progbits\n.balign 16\n.text\n.globl _start\n_start: ret");
    linked(t, "ld", &["b.o", "-o", "b.out"]);
    assert_eq!(pt_tls(&t.join("b.out")), None, "GNU ld writes no PT_TLS for an empty .tdata");
}

#[test]
fn a34_tlslayout_02_gnu_shared_tlsdesc_records_are_lazy_plt_relocations() {
    let t = &scratch_dir();
    gas(t, "a", ".text\n.globl f\nf: leaq ext@tlsdesc(%rip), %rax\n call *ext@tlscall(%rax)\n ret");
    linked(t, "ld", &["-shared", "a.o", "-o", "a.so"]);
    let image = t.join("a.so");
    let relocs = readelf(&["-rW"], &image);
    let plt = relocs.split("Relocation section").find(|part| part.contains(".rela.plt")).unwrap_or("");
    assert!(plt.contains("R_X86_64_TLSDESC"), "GNU ld puts R_X86_64_TLSDESC in .rela.plt:\n{relocs}");
    let dynamic = readelf(&["-dW"], &image);
    assert!(
        dynamic.contains("TLSDESC_PLT") && dynamic.contains("TLSDESC_GOT"),
        "GNU ld writes DT_TLSDESC_PLT/DT_TLSDESC_GOT for lazy binding:\n{dynamic}"
    );
}

/// LLD 23 keeps .tdata's own alignment under -N, so the block starts unaligned
/// and the thread-pointer offsets it computes miss the variables at run time.
/// bald places the first TLS section at the block's strictest alignment.
#[test]
fn a34_tlslayout_03_lld_first_tls_section_starts_at_the_block_alignment() {
    let t = &scratch_dir();
    gas(
        t,
        "a",
        ".section .tdata,\"awT\",@progbits\na: .byte 1\n\
         .section .tbss,\"awT\",@nobits\n.balign 64\nb: .zero 4\n\
         .text\n.globl _start\n_start: movq $a@tpoff, %rax\n movq $b@tpoff, %rax",
    );
    linked(t, "ld.lld", &["-N", "a.o", "-o", "a.out"]);
    let image = t.join("a.out");
    let (tdata, align) = section(&image, ".tdata");
    assert_eq!(align, 1, "LLD keeps .tdata's own sh_addralign");
    assert_eq!(tdata % 64, 0, "the block starts at its strictest alignment");
    let tls = pt_tls(&image).expect("PT_TLS");
    assert_eq!(tls[1], tdata, "PT_TLS starts at .tdata");
    assert_eq!(symbol_value(&image, "b"), 64, "b's TLS offset");
}

#[test]
fn a34_tlslayout_04_gnu_tls_module_base_is_the_static_block_end_in_executables() {
    let t = &scratch_dir();
    gas(
        t,
        "a",
        ".text\n.globl _start\n_start:\n leaq _TLS_MODULE_BASE_@tlsdesc(%rip), %rax\n \
         call *_TLS_MODULE_BASE_@tlscall(%rax)\n leaq x@dtpoff(%rax), %rcx\n ret\n\
         .section .tdata,\"awT\",@progbits\n.balign 32\nx: .quad 1\n\
         .section .tbss,\"awT\",@nobits\ny: .zero 4\n\
         .data\n.quad _TLS_MODULE_BASE_",
    );
    linked(t, "ld", &["a.o", "-o", "a.out"]);
    let image = t.join("a.out");
    let tls = pt_tls(&image).expect("PT_TLS");
    assert_eq!((tls[4], tls[5]), (0xc, 0x20));
    assert_eq!(symbol_value(&image, "_TLS_MODULE_BASE_"), 0x20, "GNU ld: the TLS block end");
}

#[test]
fn a34_tlslayout_05_relaxed_initial_exec_keeps_no_got_slot() {
    let t = &scratch_dir();
    assemble(
        t,
        "aarch64-linux-gnu",
        "a",
        ".text\n.globl _start\n_start:\n adrp x0, :gottprel:v\n ldr x0, [x0, :gottprel_lo12:v]\n ret\n\
         .section .tdata,\"awT\",%progbits\nv: .xword 1\n",
    );
    assemble(
        t,
        "loongarch64-linux-gnu",
        "l",
        ".text\n.globl _start\n_start:\n pcalau12i $a0, %ie_pc_hi20(v)\n ld.d $a0, $a0, %ie_pc_lo12(v)\n ret\n\
         .section .tdata,\"awT\",@progbits\nv: .quad 1\n",
    );
    let has_got = |image: &Path| readelf(&["-SW"], image).lines().any(|line| line.contains(" .got "));
    for personality in ["ld", "ld.lld"] {
        let out = format!("a.{personality}");
        linked(t, personality, &["a.o", "-o", &out]);
        assert!(!has_got(&t.join(&out)), "{personality}: AArch64 relaxed IE leaves a .got (GNU ld/LLD: none)");
    }
    linked(t, "ld.lld", &["l.o", "-o", "l.out"]);
    assert!(!has_got(&t.join("l.out")), "ld.lld: LoongArch relaxed IE leaves a .got (LLD 23: none)");
}

#[test]
fn a34_tlslayout_06_gnu_sort_common_orders_tls_commons() {
    let t = &scratch_dir();
    gas(
        t,
        "a",
        ".tls_common t1,4,4\n.tls_common t2,100,64\n.tls_common t3,8,8\n.tls_common t4,1,1\n\
         .text\n.globl _start\n_start: movq $t1@tpoff, %rax",
    );
    let offsets = |image: &Path| ["t1", "t2", "t3", "t4"].map(|name| symbol_value(image, name));
    linked(t, "ld", &["--sort-common", "a.o", "-o", "d.out"]);
    assert_eq!(offsets(&t.join("d.out")), [0x70, 0, 0x68, 0x74], "--sort-common (GNU ld: t2, t3, t1, t4)");
    linked(t, "ld", &["--sort-common=ascending", "a.o", "-o", "a.out"]);
    assert_eq!(offsets(&t.join("a.out")), [4, 0x40, 8, 0], "--sort-common=ascending (GNU ld: t4, t1, t3, t2)");
}

/// A static link relaxes general-dynamic TLS to local-exec and drops every
/// call to `__tls_get_addr`, so nothing is left undefined. LLD reports
/// nothing under `--warn-unresolved-symbols`, and `--fatal-warnings` does
/// not fail the link.
#[test]
fn lld_warn_unresolved_symbols_ignores_a_relaxed_away_tls_get_addr() {
    let t = bald_test_support_host_tools::asm_links::AsmLinks::new();
    let object = t.obj(
        "gd",
        ".text\n.globl _start\n_start:\n  data16 leaq x@tlsgd(%rip), %rdi\n  \
         data16 data16 rex64 call __tls_get_addr@PLT\n  ret\n\
         .section .tdata,\"awT\",@progbits\n.globl x\nx: .long 1\n",
    );
    let output = t.link(&t.bald("ld.lld"), &["-static", "--warn-unresolved-symbols", "--fatal-warnings", &object]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success() && !stderr.contains("__tls_get_addr"), "{stderr}");
}

/// A call to `__tls_get_addr` no TLS sequence consumes survives relaxation:
/// LLD warns there under `--warn-unresolved-symbols`, settles the call to
/// zero, and fails only with `--fatal-warnings`.
#[test]
fn lld_warn_unresolved_symbols_reports_a_surviving_tls_get_addr_call() {
    let t = bald_test_support_host_tools::asm_links::AsmLinks::new();
    let object = t.obj("call", ".text\n.globl _start\n_start:\n  call __tls_get_addr@PLT\n  ret\n");
    let output = t.link(&t.bald("ld.lld"), &["-static", "--warn-unresolved-symbols", &object]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert!(stderr.contains("warning: undefined symbol: __tls_get_addr\n>>> referenced by"), "{stderr}");
    let output = t.link(&t.bald("ld.lld"), &["-static", "--warn-unresolved-symbols", "--fatal-warnings", &object]);
    assert!(!output.status.success());
}
