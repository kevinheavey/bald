#![cfg(target_os = "linux")]
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::{CheckedCommand, bald_bin, scratch_dir, uncached_in, write_fixture};
use std::path::{Path, PathBuf};
use std::process::Command;

/// Assembles x86-64 `source` with the host `as`.
fn assemble(dir: &Path, name: &str, source: &str) -> PathBuf {
    let src = write_fixture(dir.join(format!("{name}.s")), source);
    let obj = dir.join(format!("{name}.o"));
    Command::new("as").input_output(&src, &obj).checked_output();
    obj
}

fn link(dir: &Path, name: &str, tag: &str, args: &[&str]) -> Result<PathBuf, String> {
    let exe = dir.join(format!("{name}-{tag}.out"));
    let out =
        uncached_in(bald_bin(dir, &["ld", "ld.lld"]).join(name), dir).args(args).arg("-o").arg(&exe).output().unwrap();
    if out.status.success() { Ok(exe) } else { Err(String::from_utf8_lossy(&out.stderr).into_owned()) }
}

fn exit_code(exe: &Path) -> Option<i32> {
    Command::new(exe).output().unwrap().status.code()
}

/// GNU ld 2.42 links a static executable whose `INSERT` script names
/// `.eh_frame_hdr` (`SECTIONS { .eh_frame_hdr : { *(.eh_frame_hdr) } } INSERT
/// AFTER .rodata;`) even when no header table is built (no `--eh-frame-hdr`, as
/// for every `gcc -static` link): the statement stays empty and is removed, and
/// the program runs (exit 42).
#[test]
fn a34_ehrun_01_gnu_static_insert_of_an_empty_eh_frame_hdr_links_and_runs() {
    if !available("as") {
        println!("skipping: no host `as`");
        return;
    }
    let dir = scratch_dir();
    let mut ran = 0;
    for (tag, extra) in [
        ("tdata", ".section .tdata,\"awT\",@progbits\n.long 3\n"),
        ("relro", ".section .data.rel.ro,\"aw\"\n.quad 4\n"),
    ] {
        let obj = assemble(
            &dir,
            tag,
            &format!(
                ".globl _start\n_start:\n.cfi_startproc\n  mov $60, %eax\n  mov $42, %edi\n  syscall\n.cfi_endproc\n\
                 .section .rodata\n.long 1\n{extra}"
            ),
        );
        std::fs::write(dir.join("ins.ld"), "SECTIONS { .eh_frame_hdr : { *(.eh_frame_hdr) } } INSERT AFTER .rodata;\n")
            .unwrap();
        for (mode, header) in [
            ("-static", "--no-eh-frame-hdr"),
            ("-no-pie", "--no-eh-frame-hdr"),
            ("-static", "--eh-frame-hdr"),
            ("-no-pie", "--eh-frame-hdr"),
        ] {
            let args = [mode, header, obj.to_str().unwrap(), "-T", "ins.ld"];
            let exe = link(&dir, "ld", &format!("{tag}{mode}"), &args)
                .unwrap_or_else(|e| panic!("{tag} {mode}: GNU ld 2.42 links this and the program exits 42; bald: {e}"));
            assert_eq!(exit_code(&exe), Some(42), "{tag} {mode}");
            ran += 1;
        }
    }
    assert_eq!(ran, 8);
}

/// Compilers give a body that is only `__builtin_unreachable()` an unwind
/// record of no length, at the address of the next function. RISC-V and
/// LoongArch leave the length to relocations, so it is known only when the
/// link writes it. LLD mode, like LLD 23, could keep that record as the one
/// `.eh_frame_hdr` row at the address: throwing through the next function
/// ended the program. GNU ld 2.44 gives empty records no row.
#[test]
fn empty_functions_do_not_hide_the_next_from_the_unwinder() {
    const SOURCE: &str = r#"
        __asm__(".section .text.g,\"ax\",@progbits\nempty:\n.cfi_startproc\n.cfi_endproc\n.text");
        void h(int x);
        __attribute__((noinline, section(".text.g"))) int g(int x) { h(x); return x + 1; }
        void h(int x) { if (x) throw x; }
        int main(int argc, char **) { try { g(argc + 5); } catch (int e) { return e - 6; } return 1; }
    "#;
    for triple in ["riscv64-linux-gnu", "loongarch64-linux-gnu"] {
        let (cxx, qemu) = (format!("{triple}-g++"), format!("qemu-{}-static", triple.split('-').next().unwrap()));
        if !available(&cxx) || !available(&qemu) {
            eprintln!("skipping: {triple}: toolchain or qemu missing");
            continue;
        }
        let dir = scratch_dir();
        let source = write_fixture(dir.join("a.cc"), SOURCE);
        let tools = bald_bin(&dir, &["ld", "ld.lld"]);
        for (flavor, driver) in [("bfd", None), ("lld", Some("-fuse-ld=lld"))] {
            let exe = dir.join(flavor);
            Command::new(&cxx)
                .arg(format!("-B{}/", tools.display()))
                .args(["-O1", "-fno-toplevel-reorder"])
                .args(driver)
                .input_output(&source, &exe)
                .checked_output();
            let run = Command::new(&qemu).args(["-L", &format!("/usr/{triple}")]).arg(&exe).output().unwrap();
            assert_eq!(run.status.code(), Some(0), "{triple} {flavor}: {}", String::from_utf8_lossy(&run.stderr));
        }
    }
}
