#![cfg(target_os = "linux")]
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::{CheckedCommand, command_in};
use std::path::Path;
use std::process::{Command, Output};

fn bald(t: &TestDir, triple: &str, args: &[&str]) -> Output {
    let linker = bald_as(t.dir.path(), &format!("{triple}-ld.bfd"));
    Command::new(&linker).env("BALD_CACHE", "0").current_dir(t.dir.path()).args(args).output().expect("run bald")
}

/// Compile `source` (written to `name`) with `<triple>-gcc` and `flags`.
fn cc(t: &TestDir, triple: &str, name: &str, source: &str, flags: &[&str]) -> String {
    t.write(name, source);
    let object = format!("{name}.{triple}.o");
    let output = command_in(format!("{triple}-gcc"), t.dir.path())
        .args(flags)
        .args(["-c", name, "-o", &object])
        .output()
        .expect("run gcc");
    assert!(output.status.success(), "{triple}-gcc failed:\n{}", String::from_utf8_lossy(&output.stderr));
    object
}

/// GNU ld reports text relocations by default only on x86 (its x86 emulations
/// default `--warn-textrel` on: "creating DT_TEXTREL in a shared object");
/// aarch64-linux-gnu-ld and riscv64-linux-gnu-ld 2.44 (and the 2.42 arm,
/// ppc64le and s390x linkers) link the same library silently, so
/// `--fatal-warnings` succeeds.
#[test]
fn default_textrel_warning_is_x86_only() {
    let t = TestDir::new();
    let source = "static int levels[4] = {1, 2, 3, 4};\n\
                  const int *const level_table[] = {&levels[0], &levels[2]};\n";
    let mut bad = Vec::new();
    for triple in ["aarch64-linux-gnu", "riscv64-linux-gnu"] {
        if !available(&format!("{triple}-gcc")) {
            eprintln!("skipping: {triple}: no cross compiler");
            continue;
        }
        let object = cc(&t, triple, "table.c", source, &["-O2", "-fno-pic"]);
        let args = ["-shared", "--fatal-warnings", "-o", "libtable.so", object.as_str()];
        let reference = format!("/opt/bald-test/binutils-2.44-{triple}/bin/{triple}-ld");
        if Path::new(&reference).exists() {
            let output = command_in(&reference, t.dir.path()).args(args).output().unwrap();
            assert!(output.status.success(), "GNU {triple}-ld refused:\n{}", String::from_utf8_lossy(&output.stderr));
        }
        let output = bald(&t, triple, &args);
        if !output.status.success() {
            bad.push(format!("{triple}: {}", String::from_utf8_lossy(&output.stderr).trim()));
        }
    }
    assert!(bad.is_empty(), "bald refuses what GNU ld links silently:\n{}", bad.join("\n"));
}

/// GNU ld (elf32-arm `elf32_arm_merge_private_bfd_data` reports "uses VFP
/// register arguments, ... does not" and returns false; `lang_check` only makes
/// that fatal while `warn_mismatch` is set) links the program under
/// `--no-warn-mismatch`, keeping the first input's flags (the same objects with
/// a `printf` main, linked by `arm-linux-gnueabihf-gcc -Wl,--no-warn-mismatch`,
/// print 96354 under qemu-arm). Reference: the system arm-linux-gnueabihf-ld
/// 2.42 (2.44's elf32-arm and ldlang code paths are the same).
#[test]
fn arm_no_warn_mismatch_links_mixed_vfp_abi_objects() {
    let triple = "arm-linux-gnueabihf";
    bald_test_support_host_tools::skip_unless!(available(&format!("{triple}-gcc")), "skipping: no {triple}-gcc");
    let t = TestDir::new();
    let helper = cc(
        &t,
        triple,
        "helper.c",
        "int checksum(const unsigned char *p, int n) { int s = 0; while (n--) s = s * 31 + *p++; return s; }\n",
        &["-O2", "-mfloat-abi=softfp"],
    );
    let main = cc(
        &t,
        triple,
        "main.c",
        "int checksum(const unsigned char *, int);\n\
         int value(void) { return checksum((const unsigned char *)\"abc\", 3); }\n\
         void _start(void) { for (;;) value(); }\n",
        &["-O2"],
    );
    let args = ["--no-warn-mismatch", "-o", "image", main.as_str(), helper.as_str()];
    let reference = format!("{triple}-ld");
    if available(&reference) {
        command_in(&reference, t.dir.path()).args(args).checked_output();
    }
    let output = bald(&t, triple, &args);
    assert!(
        output.status.success(),
        "bald ignores --no-warn-mismatch for ARM VFP-ABI mismatches:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// GNU ld keeps one text-relocation policy, so the last of `-z text`,
/// `-z notext` and `--warn-textrel` wins: GNU ld 2.44
/// `ld -shared -z text --warn-textrel` links with "creating DT_TEXTREL in a
/// shared object", and `--warn-textrel -z notext` links silently. Bald
/// refused the first and warned for the second. GNU ld also names
/// "-z execstack command line option" when `--warn-execstack` reports it.
#[test]
fn gnu_textrel_policy_is_last_wins() {
    let triple = "x86_64-linux-gnu";
    bald_test_support_host_tools::skip_unless!(available(&format!("{triple}-gcc")), "skipping: no {triple}-gcc");
    let t = TestDir::new();
    let object = cc(&t, triple, "table.c", "extern int ext;\nint *const table = &ext;\n", &["-O2", "-fno-pic"]);
    let reference = "/opt/bald-test/binutils-2.44/bin/ld";
    for (options, warns) in
        [(&["-z", "text", "--warn-textrel"][..], true), (&["--warn-textrel", "-z", "notext"], false)]
    {
        let args: Vec<&str> =
            ["-shared", "-o", "libtable.so", object.as_str()].into_iter().chain(options.iter().copied()).collect();
        if Path::new(reference).exists() {
            let output = command_in(reference, t.dir.path()).args(&args).output().unwrap();
            assert!(output.status.success(), "GNU ld {options:?}:\n{}", String::from_utf8_lossy(&output.stderr));
            assert_eq!(String::from_utf8_lossy(&output.stderr).contains("DT_TEXTREL"), warns, "GNU ld {options:?}");
        }
        let output = bald(&t, triple, &args);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "bald {options:?}:\n{stderr}");
        assert_eq!(stderr.contains("DT_TEXTREL"), warns, "bald {options:?}:\n{stderr}");
    }
    let start = cc(&t, triple, "start.s", ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n", &[]);
    let output = bald(&t, triple, &["-z", "execstack", "--warn-execstack", "-o", "image", start.as_str()]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert!(stderr.contains("enabling an executable stack because of -z execstack command line option"), "{stderr}");
}

/// A shared library's `.gnu.warning.SYM` is reported at the reference, as an
/// object's is: a dynamic link of `mktemp` or `tmpnam` gets its warning so.
#[test]
fn a_shared_library_warning_names_the_reference() {
    let triple = "x86_64-linux-gnu";
    if !available(&format!("{triple}-gcc")) {
        eprintln!("skipping: no {triple}-gcc");
        return;
    }
    let t = TestDir::new();
    let library = "__asm__(\".section .gnu.warning.helper\\n.string \\\"helper is bad\\\"\\n.text\");\n\
                   int helper(void) { return 1; }\n";
    let library = cc(&t, triple, "library.c", library, &["-fPIC"]);
    let user = cc(&t, triple, "user.c", "int helper(void);\nvoid _start(void) {\n  helper(); }\n", &["-g"]);
    assert!(bald(&t, triple, &["-shared", "-o", "lib.so", &library]).status.success());
    let output = bald(&t, triple, &["-o", "out", &user, "lib.so"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert!(stderr.contains(&format!("{user}: in function `_start':")), "{stderr}");
    assert!(stderr.contains("user.c:3:(.text+0x"), "{stderr}");
    assert!(stderr.contains("): warning: helper is bad\n"), "{stderr}");
}

/// Objects whose header flags cannot be combined: the report names the one
/// that disagrees with those before it.
#[test]
fn an_incompatible_float_abi_names_its_object() {
    let triple = "riscv64-linux-gnu";
    if !available(&format!("{triple}-gcc")) {
        eprintln!("skipping: no {triple}-gcc");
        return;
    }
    let t = TestDir::new();
    let hard = cc(&t, triple, "hard.c", "int f(void) { return 1; }\n", &["-march=rv64gc", "-mabi=lp64d"]);
    let soft = cc(&t, triple, "soft.c", "void _start(void) {}\n", &["-march=rv64imac", "-mabi=lp64"]);
    let output = bald(&t, triple, &["-o", "out", &hard, &soft]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(stderr.contains(&format!("{soft}: incompatible RISC-V floating-point ABIs")), "{stderr}");
}
