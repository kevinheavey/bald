//! Batch b49: GNU ld bugzilla PRs 35105-35133.

use super::*;

/// Assemble a RISC-V 64 object whose `.riscv.attributes` holds exactly
/// `Tag_RISCV_arch` = `arch` (written byte by byte, so gas does not
/// validate or normalize the string) and which defines `name`.
fn b49_riscv_arch_object(t: &TestDir, name: &str, arch: &str) -> PathBuf {
    let source = format!(
        ".section .riscv.attributes,\"\",%0x70000003\n.byte 0x41\n.Lsec: .4byte .Lend - .Lsec\n\
         .asciz \"riscv\"\n.Lsub: .byte 1\n.4byte .Lend - .Lsub\n.byte 5\n.asciz \"{arch}\"\n.Lend:\n\
         .text\n.globl {name}\n{name}: ret\n"
    );
    gas(t, "riscv64-linux-gnu-as", &["-mno-arch-attr"], &format!("{name}.s"), &source)
}

/// PR ld/35105: an unversioned `Tag_RISCV_arch` (`rv64i_m`) dropped every
/// subset while parsing, and attribute merging then dereferenced a NULL
/// subset (GNU ld 2.44 segfaults).
/// Checks that `-r` and a final link reject it with an ordinary diagnostic.
#[test]
fn pr_35105_unversioned_riscv_arch_attribute_is_rejected() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let good = b49_riscv_arch_object(&t, "good", "rv64i2p1_m2p0");
    let bad = b49_riscv_arch_object(&t, "unversioned", "rv64i_m");
    for args in [&["-m", "elf64lriscv", "-r"][..], &["-m", "elf64lriscv", "-e", "good"]] {
        let stderr = rejected(&ld(args, &[&good, &bad], &t.path("out")));
        assert!(stderr.contains("unversioned.o"), "{args:?}: {stderr}");
    }
}

/// PR ld/35106: a `Tag_RISCV_arch` extension starting with a non-letter
/// (`9a1p0`) made the ISA parser index its extension-order table with a
/// negative offset.
/// Checks that `-r` and a final link reject it with an ordinary diagnostic.
#[test]
fn pr_35106_riscv_arch_extension_starting_with_digit_is_rejected() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let good = b49_riscv_arch_object(&t, "good", "rv64i2p1_m2p0");
    let bad = b49_riscv_arch_object(&t, "digit", "rv64i2p1_9a1p0");
    for args in [&["-m", "elf64lriscv", "-r"][..], &["-m", "elf64lriscv", "-e", "good"]] {
        let stderr = rejected(&ld(args, &[&good, &bad], &t.path("out")));
        assert!(stderr.contains("digit.o"), "{args:?}: {stderr}");
    }
}

/// PR ld/35109: a Z-prefixed `Tag_RISCV_arch` name whose second character
/// is a digit (`z9q1p0`) made subset comparison index the extension-order
/// table with -40.
/// Checks that merging it with another arch string, for `-r` and a final
/// link, either succeeds or fails cleanly, and a merged `-r` output keeps
/// the extension.
#[test]
fn pr_35109_riscv_z_extension_with_digit_merges_without_crashing() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let good = b49_riscv_arch_object(&t, "good", "rv64i2p1_m2p0_zicsr2p0_zifencei2p0");
    let odd = b49_riscv_arch_object(&t, "odd", "rv64i2p0_m2p0_zicsr2p0_z9q1p0");
    let relocatable = t.path("r.o");
    let out = ld(&["-m", "elf64lriscv", "-r"], &[&good, &odd], &relocatable);
    no_crash(&out);
    if out.status.success() {
        let attributes = readelf_stdout(&["-A"], &relocatable);
        assert!(attributes.contains("z9q1p0"), "{attributes}");
    }
    no_crash(&ld(&["-m", "elf64lriscv", "-e", "good"], &[&odd, &good], &t.path("exe")));
}

/// PR ld/35107: after rejecting a non-PIC `R_RISCV_HI20` in a shared link,
/// GNU ld went on relocating and indexed a NULL local GOT-offset array for a
/// later GOT reference to a local symbol (GNU ld 2.44 segfaults).
/// Checks that the link fails with the ordinary "recompile" diagnostic.
#[test]
fn pr_35107_riscv_shared_hi20_with_local_got_reference_is_rejected_cleanly() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "g.s",
        ".text\n.globl f\nf:\n lui a0, %hi(gvar)\n addi a0, a0, %lo(gvar)\n\
         1: auipc a1, %got_pcrel_hi(lvar)\n ld a1, %pcrel_lo(1b)(a1)\n ret\n\
         .data\n.globl gvar\ngvar: .word 1\nlvar: .word 2\n",
    );
    let stderr = rejected(&ld(&["-m", "elf64lriscv", "-shared"], &[&object], &t.path("g.so")));
    assert!(stderr.contains("R_RISCV_HI20") && stderr.contains("gvar"), "{stderr}");
}

/// PR ld/35125: `ld -pie -z undefs` on RISC-V refused an `R_RISCV_CALL_PLT`
/// to an undefined function with a misleading "can not be used when making
/// a shared object; recompile with -fPIC".
/// Checks that the link succeeds without that diagnostic.
#[test]
fn pr_35125_riscv_pie_z_undefs_accepts_call_plt_to_undefined() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "riscv64-linux-gnu-as", &[], "start.s", ".text\n.globl _start\n_start:\n call foo\n ret\n");
    let out = ld(&["-m", "elf64lriscv", "-pie", "-z", "undefs"], &[&object], &t.path("start"));
    assert_success(&out);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!stderr.contains("-fPIC"), "{stderr}");
}

/// PR ld/35132: x86-64 large-code-model references to a local IFUNC
/// (clang's `R_X86_64_GOTOFF64`, and `R_X86_64_GOT64` / `R_X86_64_PLTOFF64`
/// from a separate `-fPIC` caller) were refused as unsupported.
/// Checks that each PIE links without `DT_TEXTREL` and calls the resolved
/// implementation.
#[test]
fn pr_35132_x86_64_large_model_local_ifunc_references_link_and_run() {
    if !elf_x86_64_host() || !have(&["clang", "gcc"]) {
        return;
    }
    let t = TestDir::new();
    let definition = "static int implementation(void) { return 42; }\n\
                      static int (*resolve_selected(void))(void) { return implementation; }\n\
                      int selected(void) __attribute__((ifunc(\"resolve_selected\")));\n";
    let caller = "int selected(void);\nint main(void) { return selected() == 42 ? 0 : 1; }\n";
    let combined = format!("{definition}{caller}");
    let one = cc(&t, "clang", &["-fPIE", "-mcmodel=large"], "one.c", &combined);
    let mut links = vec![("one", vec![one])];
    for compiler in ["clang", "gcc"] {
        let def = cc(&t, compiler, &["-fPIC", "-mcmodel=large"], &format!("{compiler}_def.c"), definition);
        let user = cc(&t, compiler, &["-fPIC", "-mcmodel=large"], &format!("{compiler}_use.c"), caller);
        links.push((compiler, vec![user, def]));
    }
    for (name, objects) in links {
        let exe = t.path(&format!("{name}.exe"));
        let inputs: Vec<&Path> = objects.iter().map(PathBuf::as_path).collect();
        assert_success(&link_with(driver(&t, "clang"), &["-pie"], &inputs, &exe));
        let dynamic = readelf_stdout(&["-dW"], &exe);
        assert!(!dynamic.contains("TEXTREL"), "{name}: {dynamic}");
        let status = Command::new(&exe).status().unwrap();
        assert!(status.success(), "{name}: {status:?}");
    }
}
