//! Cross-architecture reproducers from closed Wild linker issues
//! (github.com/wild-linker/wild), run against Bald. Each test names the
//! issue it comes from and skips when its cross tools are missing.

use super::*;
use bald_test_support_drivers::write_fixture;
use bald_test_support_host_tools::skip_unless;

fn tool_available(tool: &str) -> bool {
    Command::new(tool).arg("--version").output().is_ok_and(|out| out.status.success())
}

fn cross_assemble(t: &TestDir, tool: &str, flags: &[&str], name: &str, source: &str) -> PathBuf {
    let src = write_fixture(t.path(name), source);
    let object = src.with_extension("o");
    checked(Command::new(tool).args(flags).arg(&src).arg("-o").arg(&object));
    object
}

fn bald_lld(t: &TestDir, emulation: &str, args: &[&str], inputs: &[impl AsRef<std::ffi::OsStr>], out: &Path) -> Output {
    Command::new(bald_as(t.dir.path(), "ld.lld"))
        .args(["-m", emulation])
        .args(args)
        .args(inputs)
        .arg("-o")
        .arg(out)
        .output()
        .unwrap()
}

fn bald(emulation: &str, args: &[&str], inputs: &[impl AsRef<std::ffi::OsStr>], out: &Path) -> Output {
    Command::new(bald_bfd_executable())
        .args(["--no-fork", "-m", emulation])
        .args(args)
        .args(inputs)
        .arg("-o")
        .arg(out)
        .output()
        .unwrap()
}

/// Wild #2984: AArch64 local-exec TLS in a shared object was accepted
/// without DF_STATIC_TLS, so the library read the executable's TLS.
#[test]
fn wild_2984_aarch64_local_exec_tls_in_shared_object() {
    let Some(t) = tool_available("aarch64-linux-gnu-as").then(TestDir::new) else { return };
    let object = cross_assemble(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "repro.s",
        ".section .tdata,\"awT\",%progbits\n.globl tls_var\n.type tls_var,%tls_object\ntls_var:\n.word 5\n.size tls_var,4\n.text\n.globl read_tls\nread_tls:\nmrs x0, tpidr_el0\nadd x0, x0, :tprel_hi12:tls_var\nadd x0, x0, :tprel_lo12_nc:tls_var\nldr w0, [x0]\nret\n",
    );
    let out = t.path("repro.so");
    // GNU ld 2.44 accepts this silently; LLD and mold reject it.
    let link = bald_lld(&t, "aarch64linux", &["-shared"], &[&object], &out);
    let stderr = String::from_utf8_lossy(&link.stderr);
    assert!(!stderr.contains("panicked"), "{stderr}");
    if link.status.success() {
        let dynamic = readelf_ok(&["-dW"], &out);
        assert!(dynamic.contains("STATIC_TLS"), "accepted without DF_STATIC_TLS:\n{dynamic}");
    } else {
        assert_eq!(link.status.code(), Some(1), "{stderr}");
    }
}

/// Wild #2983: AArch64 local-dynamic TLS in a static executable got a
/// negative DTP offset in its GOT.
#[test]
fn wild_2983_aarch64_local_dynamic_tls_in_static_executable() {
    let Some(t) = tool_available("aarch64-linux-gnu-as").then(TestDir::new) else { return };
    let object = cross_assemble(
        &t,
        "aarch64-linux-gnu-as",
        &[],
        "repro.s",
        ".text\n.globl _start\n.type _start,%function\n_start:\nadrp x0, :tlsldm:tvar\nadd x0, x0, :tlsldm_lo12_nc:tvar\nbl __tls_get_addr\nret\n.globl __tls_get_addr\n__tls_get_addr:\nret\n.section .tdata,\"awT\",%progbits\n.balign 8\n.globl tvar\n.type tvar,%tls_object\ntvar:\n.xword 5\n",
    );
    let out = t.path("repro");
    assert_success(&bald("aarch64linux", &["-static", "-e", "_start"], &[&object], &out));
    let headers = readelf_ok(&["-SW"], &out);
    if headers.contains(" .got ") {
        let got = readelf_ok(&["-x", ".got"], &out);
        assert!(!got.contains("f0ffffff ffffffff"), "negative module offset:\n{got}");
    }
}

/// Wild #3013: linking against a weak definition in a shared object turned
/// the output's global undefined import weak.
#[test]
fn wild_3013_weak_shared_definition_keeps_import_global() {
    for (target, emulation) in [("aarch64-linux-gnu", "aarch64linux"), ("x86_64-linux-gnu", "elf_x86_64")] {
        let t = TestDir::new();
        let flags = ["--target", target, "-O1", "-fPIC", "-ffreestanding", "-fno-stack-protector"];
        let probe =
            Command::new("clang").args(flags).args(["-c", "-x", "c", "/dev/null", "-o"]).arg(t.path("p.o")).output();
        if !probe.is_ok_and(|out| out.status.success()) {
            continue;
        }
        let consumer = compile_with(
            &t,
            "clang",
            &flags,
            "consumer.c",
            "void graph_target(void);\nvoid caller(void) { graph_target(); }\n",
        );
        let provider =
            compile_with(&t, "clang", &flags, "provider.c", "__attribute__((weak)) void graph_target(void) {}\n");
        let library = t.path("libprovider.so");
        assert_success(&bald(emulation, &["-shared", "-soname", "libprovider.so"], &[&provider], &library));
        let out = t.path("consumer.so");
        assert_success(&bald(emulation, &["-shared", "--no-as-needed"], &[&consumer, &library], &out));
        let symbols = readelf_ok(&["--dyn-syms", "-W"], &out);
        let line = symbols.lines().find(|line| line.ends_with(" graph_target")).unwrap_or_else(|| panic!("{symbols}"));
        assert!(line.contains("GLOBAL") && line.contains("UND"), "{target}: {line}");
    }
}

/// Wild #2916: RISC-V relaxation during `-r` left a stale R_RISCV_ALIGN, and
/// the final link then deleted the `ret` after it.
#[test]
fn wild_2916_riscv_relocatable_link_keeps_alignment_padding_consistent() {
    skip_unless!(tool_available("riscv64-linux-gnu-as") && tool_available("riscv64-linux-gnu-objdump"));
    let t = TestDir::new();
    let flags = ["-march=rv64gc", "-mabi=lp64d"];
    let gate = cross_assemble(
        &t,
        "riscv64-linux-gnu-as",
        &flags,
        "gate.s",
        ".option rvc\n.text\n.globl gate\n.type gate,@function\ngate:\n.option push\n.option norvc\naddi zero, zero, 0\n.option pop\n.p2align 3\nret\n.size gate, .-gate\n",
    );
    let start = cross_assemble(
        &t,
        "riscv64-linux-gnu-as",
        &flags,
        "start.s",
        ".option norvc\n.section .text.start,\"ax\",@progbits\n.globl _start\n_start:\ncall gate\naddi a0, zero, 0\naddi a7, zero, 93\necall\n",
    );
    write(
        &t,
        "layout.ld",
        "ENTRY(_start)\nSECTIONS {\n  . = 0x10000;\n  .text : ALIGN(8) { *(.text) *(.text.start) *(.text.*) }\n  /DISCARD/ : { *(.riscv.attributes) }\n}\n",
    );
    let partial = t.path("gate-r.o");
    assert_success(&bald("elf64lriscv", &["-r"], &[&gate], &partial));
    let script = t.path("layout.ld");
    for (inputs, name) in [([&gate, &start], "direct"), ([&partial, &start], "two-stage")] {
        let out = t.path(name);
        assert_success(&bald(
            "elf64lriscv",
            &["-static", "-e", "_start", "-T", script.to_str().unwrap()],
            &inputs,
            &out,
        ));
        let text = Command::new("riscv64-linux-gnu-objdump").arg("-d").arg(&out).output().unwrap();
        let text = String::from_utf8_lossy(&text.stdout);
        let gate_body: String = text
            .lines()
            .skip_while(|line| !line.contains("<gate>:"))
            .take_while(|line| !line.contains("<_start>:"))
            .collect::<Vec<_>>()
            .join("\n");
        assert!(gate_body.contains("ret"), "{name}: ret was deleted\n{gate_body}");
        if tool_available("qemu-riscv64") {
            let status = Command::new("qemu-riscv64").arg(&out).status().unwrap();
            assert_eq!(status.code(), Some(0), "{name}");
        }
    }
}

/// Wild #2053: the default image base was too far from address 0 for a
/// RISC-V `jal ra, 0`.
#[test]
fn wild_2053_riscv_jal_to_address_zero() {
    let Some(t) = tool_available("riscv64-linux-gnu-as").then(TestDir::new) else { return };
    let object =
        cross_assemble(&t, "riscv64-linux-gnu-as", &[], "test.s", ".text\n.globl _start\n_start:\njal ra, 0\nret\n");
    assert_success(&bald("elf64lriscv", &["-nostdlib"], &[&object], &t.path("test.out")));
}

/// Wild #1177: a RISC-V debug or non-alloc section referring to a TLS
/// symbol in a shared object was treated as a direct reference to a dynamic
/// symbol.
#[test]
fn wild_1177_non_alloc_reference_to_tls_symbol_in_shared_object() {
    skip_unless!(tool_available("riscv64-linux-gnu-as"));
    let tls = ".text\n.globl foo\n.section .tdata,\"awT\",@progbits\n.align 8\n.type foo,@object\n.size foo,8\nfoo:\n.8byte 42\n";
    for section in [".debug_info,\"\",@progbits", ".extra,\"R\",@progbits"] {
        let t = TestDir::new();
        let object =
            cross_assemble(&t, "riscv64-linux-gnu-as", &[], "tls.s", &format!("{tls}.section {section}\n.8byte foo\n"));
        assert_success(&bald("elf64lriscv", &["-shared", "-z", "now", "-z", "text"], &[&object], &t.path("tls.so")));
    }
}

/// Wild #401: on AArch64 a CALL26 to the weak untyped `__cxa_finalize` in
/// crtbeginS.o became `bl 0` instead of a PLT call.
#[test]
fn wild_401_aarch64_call_to_untyped_weak_shared_symbol_uses_plt() {
    skip_unless!(tool_available("aarch64-linux-gnu-gcc") && tool_available("aarch64-linux-gnu-objdump"));
    let t = TestDir::new();
    write(&t, "a.c", "int foo(void) { return 42; }\n");
    let linker = bald_as(t.dir.path(), "ld");
    checked(
        Command::new("aarch64-linux-gnu-gcc")
            .arg(format!("-B{}", linker.parent().unwrap().display()))
            .args(["-shared", "-fPIC", "a.c", "-o", "libx.so"])
            .current_dir(t.dir.path()),
    );
    let text = Command::new("aarch64-linux-gnu-objdump").arg("-d").arg(t.path("libx.so")).output().unwrap();
    let text = String::from_utf8_lossy(&text.stdout);
    assert!(text.contains("<__cxa_finalize@plt>"), "{text}");
    assert!(!text.lines().any(|line| line.trim_end().ends_with("\tbl\t0")), "{text}");
}
