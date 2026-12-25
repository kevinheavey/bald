#![cfg(target_os = "linux")]

use bald_test_support_base::bald_as;
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, uncached};
use std::path::{Path, PathBuf};
use std::process::Command;

fn mc(t: &TestDir, triple: &str, name: &str, source: &str) -> PathBuf {
    let src = t.write(&format!("{name}.s"), source);
    let obj = t.path(&format!("{name}.o"));
    Command::new("llvm-mc")
        .args([&format!("-triple={triple}"), "-filetype=obj", "-o"])
        .arg(&obj)
        .arg(&src)
        .checked_output();
    obj
}

/// Link with `linker` (bald's GNU personality when `None`); panics on failure.
fn link(t: &TestDir, linker: Option<&Path>, out: &str, args: &[&str], inputs: &[&Path]) -> PathBuf {
    let image = t.path(out);
    let program = linker.map_or_else(bald_bfd_executable, Path::to_path_buf);
    uncached(program).args(args).args(inputs).arg("-o").arg(&image).checked_output();
    image
}

fn readelf(args: &[&str], image: &Path) -> String {
    let out = Command::new("llvm-readelf").args(args).arg(image).output().expect("run llvm-readelf");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn sym(image: &Path, name: &str) -> u64 {
    let out = Command::new("llvm-nm").arg(image).output().expect("run llvm-nm");
    let text = String::from_utf8_lossy(&out.stdout);
    text.lines()
        .find_map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            (f.len() == 3 && f[2] == name).then(|| u64::from_str_radix(f[0], 16).unwrap())
        })
        .unwrap_or_else(|| panic!("{name} not defined in {}", image.display()))
}

fn section_addr(image: &Path, name: &str) -> u64 {
    readelf(&["-SW"], image)
        .lines()
        .find_map(|l| {
            let rest = l.trim_start().strip_prefix('[')?;
            let f: Vec<&str> = rest.split_once(']')?.1.split_whitespace().collect();
            (f.first() == Some(&name)).then(|| u64::from_str_radix(f[2], 16).unwrap())
        })
        .unwrap_or_else(|| panic!("no section {name} in {}", image.display()))
}

/// Dynamic relocations as (type, symbol name or "") pairs.
fn dyn_relocs(image: &Path) -> Vec<(String, String)> {
    readelf(&["-rW"], image)
        .lines()
        .filter_map(|l| {
            let f: Vec<&str> = l.split_whitespace().collect();
            let kind = f.get(2).filter(|k| k.starts_with("R_"))?;
            Some(((*kind).to_owned(), f.get(4).map_or(String::new(), |s| (*s).to_owned())))
        })
        .collect()
}

#[test]
fn riscv_gnu_writable_orphan_precedes_sdata() {
    let Some(t) = TestDir::with_tools(&["llvm-mc", "llvm-nm", "llvm-readelf"]) else { return };
    let obj = mc(
        &t,
        "riscv64-linux-gnu",
        "set",
        ".globl _start\n.text\n_start: lui a0, %hi(__global_pointer$)\n\
         .data\n.quad 1\n.section .sdata,\"aw\"\n.quad 2\n\
         .section myset,\"aw\"\n.zero 0x100\n.bss\n.zero 0x10000\n",
    );
    let mut bad = Vec::new();
    for mode in [&[][..], &["-static"][..]] {
        let image = link(&t, None, "set.out", mode, &[&obj]);
        let (set, sdata) = (section_addr(&image, "myset"), section_addr(&image, ".sdata"));
        let (begin, gp) = (sym(&image, "__SDATA_BEGIN__"), sym(&image, "__global_pointer$"));
        if (set, sdata, begin, gp) != (0x110bc, 0x111bc, 0x111bc, 0x119bc) {
            bad.push(format!(
                "{mode:?}: myset {set:#x}, .sdata {sdata:#x}, __SDATA_BEGIN__ {begin:#x}, __global_pointer$ {gp:#x}"
            ));
        }
    }
    assert!(
        bad.is_empty(),
        "GNU ld 2.44: myset 0x110bc, .sdata = __SDATA_BEGIN__ 0x111bc, __global_pointer$ 0x119bc\n{}",
        bad.join("\n")
    );
}

#[test]
fn arm_dynamic_executable_writes_own_tls_module_id_statically() {
    let Some(t) = TestDir::with_tools(&["clang", "llvm-mc", "llvm-readelf"]) else { return };
    let lib_obj = mc(
        &t,
        "armv7a-linux-gnueabihf",
        "tga",
        ".syntax unified\n.globl __tls_get_addr\n.type __tls_get_addr,%function\n__tls_get_addr: bx lr\n",
    );
    let lib = link(&t, None, "libtga.so", &["-shared"], &[&lib_obj]);
    let src = t.write(
        "t.c",
        "__thread int own = 7;\nstatic __thread int st = 9;\nint *p1(void) { return &own; }\n\
         int *p2(void) { return &st; }\nvoid _start(void) { p1(); p2(); }\n",
    );
    let obj = t.path("t.o");
    Command::new("clang")
        .args(["--target=armv7a-linux-gnueabihf", "-fPIC", "-O1", "-c"])
        .input_output(&src, &obj)
        .checked_output();
    let lld = bald_as(t.dir.path(), "ld.lld");
    let mut bad = Vec::new();
    for (personality, linker) in [("GNU", None), ("ld.lld", Some(lld.as_path()))] {
        for mode in ["-pie", "-no-pie"] {
            let args = [mode, "--dynamic-linker", "/lib/ld-linux-armhf.so.3"];
            let image = link(&t, linker, "tls.out", &args, &[&obj, &lib]);
            let tls: Vec<_> = dyn_relocs(&image).into_iter().filter(|(kind, _)| kind.contains("TLS")).collect();
            if !tls.is_empty() {
                bad.push(format!("{personality} {mode}: {tls:?}"));
            }
        }
    }
    assert!(bad.is_empty(), "GNU ld and LLD write module ID 1 with no TLS dynamic relocation:\n{}", bad.join("\n"));
}

#[test]
fn x86_64_gnu_protected_size_words_work_with_text_relocations_disabled() {
    let Some(t) = TestDir::with_tools(&["llvm-mc", "llvm-readelf"]) else { return };
    let obj = mc(
        &t,
        "x86_64-linux-gnu",
        "protected-size",
        ".data\n.globl value\n.protected value\n.type value,@object\nvalue: .quad 0\n.size value,8\n.text\n.reloc ., R_X86_64_SIZE64, value\n.quad 0\n.reloc ., R_X86_64_SIZE32, value\n.long 0\n",
    );
    let library = link(&t, None, "sizes.so", &["-shared", "-z", "text"], &[&obj]);
    assert!(dyn_relocs(&library).is_empty());
    let contents = readelf(&["-x", ".text"], &library);
    assert!(contents.contains("08000000 00000000 08000000"), "{contents}");
}

/// GNU ld leaves such a distance to the loader, whose fields are too narrow or of a type that it does not
/// know, so the program does not start. LLD makes a copy.
#[test]
fn x86_64_gnu_distance_in_data_to_a_library_variable_uses_a_copy() {
    let Some(t) = TestDir::with_tools(&["llvm-mc", "llvm-readelf"]) else { return };
    let source = ".globl obj\n.data\n.type obj,@object\n.size obj,8\nobj: .quad 5\n";
    let lib = link(&t, None, "libobj.so", &["-shared"], &[&mc(&t, "x86_64-linux-gnu", "lib", source)]);
    let mut bad = Vec::new();
    // An absolute global selects the full PIE scanner.
    for marker in ["", ".globl absolute_marker\nabsolute_marker = 7\n"] {
        for body in ["ret", "mov obj(%rip), %eax\n ret"] {
            let source = format!("{marker}.globl _start\n.text\n_start: {body}\n.data\n.long obj - .\n.quad obj - .\n");
            let main = mc(&t, "x86_64-linux-gnu", "main", &source);
            for mode in ["-no-pie", "-pie"] {
                let args = [mode, "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"];
                let relocs = dyn_relocs(&link(&t, None, "copy.out", &args, &[&main, &lib]));
                if relocs != [("R_X86_64_COPY".to_owned(), "obj".to_owned())] {
                    bad.push(format!("{mode}, {marker:?}, {body:?}: {relocs:?}"));
                }
            }
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// The loader can fill a 32-bit distance between two libraries, which it maps near each other. What it cannot
/// fill is refused.
#[test]
fn x86_64_gnu_distances_that_no_loader_can_fill_are_refused() {
    let Some(t) = TestDir::with_tools(&["llvm-mc", "llvm-readelf"]) else { return };
    let source = ".globl obj\n.data\n.type obj,@object\n.size obj,8\nobj: .quad 5\n";
    let lib = link(&t, None, "libobj.so", &["-shared"], &[&mc(&t, "x86_64-linux-gnu", "lib", source)]);
    let word = |name: &str, section: &str, field: &str| {
        let source = format!(".weak missing\n.globl _start\n.text\n_start: ret\n.section {section}\n{field} - .\n");
        mc(&t, "x86_64-linux-gnu", name, &source)
    };
    let near = word("near", ".data", ".long obj");
    assert_eq!(
        dyn_relocs(&link(&t, None, "near.so", &["-shared"], &[&near, &lib])),
        [("R_X86_64_PC32".to_owned(), "obj".to_owned())]
    );
    for (args, section, field) in [
        (["-shared", "-z", "text"], ".data", ".quad obj"),
        (["-shared", "-z", "text"], ".rodata", ".quad obj"),
        (["-pie", "-z", "nocopyreloc"], ".data", ".long obj"),
        (["-pie", "-z", "nocopyreloc"], ".data", ".quad obj"),
        (["-pie", "-z", "nocopyreloc"], ".rodata", ".long obj"),
        (["-no-pie", "-z", "nocopyreloc"], ".data", ".long obj"),
        (["-pie", "-z", "text"], ".data", ".long missing"),
        (["-pie", "-z", "text"], ".data", ".quad missing"),
    ] {
        let out = uncached(bald_bfd_executable())
            .args(args)
            .args(["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"])
            .arg(word("far", section, field))
            .args([&lib, Path::new("-o")])
            .arg(t.path("far.out"))
            .output()
            .expect("run bald");
        assert!(!out.status.success(), "{args:?} {section} {field}");
    }
}

/// The distances have to be right in a program that runs.
#[test]
fn x86_64_gnu_program_reaches_library_symbols_by_distances_in_data() {
    if !cfg!(target_arch = "x86_64") {
        return;
    }
    let Some(t) = TestDir::with_tools(&["gcc"]) else { return };
    let bin = t.path("bin");
    std::fs::create_dir_all(&bin).expect("create a directory");
    bald_as(&bin, "ld.bfd");
    let gcc = |args: &[&str]| {
        let mut command = uncached("gcc");
        command.arg(format!("-B{}", bin.display())).arg("-fuse-ld=bfd").arg("-L").arg(t.path("")).args(args);
        command.checked_output();
    };
    let path = |name: &str| t.path(name).display().to_string();
    let lib = t.write("lib.c", "int value = 5; int *own(void) { return &value; } int six(void) { return 6; }\n");
    gcc(&["-shared", "-fPIC", "-o", &path("libq.so"), &lib.display().to_string()]);
    let main = t.write(
        "main.c",
        "extern int value; int *own(void); int six(void); extern const int near_value, near_six; extern const long far_value, far_six;\n\
         int main(void) {\n\
         \x20 int *a = (int *)((char *)&near_value + near_value), *b = (int *)((char *)&far_value + far_value);\n\
         \x20 int (*f)(void) = (int (*)(void))((char *)&near_six + near_six), (*g)(void) = (int (*)(void))((char *)&far_six + far_six);\n\
         \x20 *a += 2;\n\
         \x20 return !(a == own() && b == own() && *own() == 7 && f == six && g == six && f() == 6);\n\
         }\n",
    );
    let words = t.write(
        "words.s",
        ".data\n.globl near_value, near_six, far_value, far_six\nfar_value: .quad value - .\nfar_six: .quad six - .\n\
         near_value: .long value - .\nnear_six: .long six - .\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let (main, words) = (main.display().to_string(), words.display().to_string());
    let rpath = format!("-Wl,-rpath,{}", t.path("").display());
    for (mode, code) in [("-no-pie", "-fno-pic"), ("-pie", "-fPIE")] {
        let program = path("program");
        gcc(&[mode, code, "-o", &program, &main, &words, "-lq", &rpath]);
        let out = Command::new(&program).output().expect("run the program");
        assert!(out.status.success(), "{mode}: {} {}", out.status, String::from_utf8_lossy(&out.stderr));
    }
}

/// A symbol from an assembly file can have a size and no type. GNU ld
/// copies it into the executable, as it does an object.
#[test]
fn x86_64_gnu_sized_library_data_without_a_type_is_copied() {
    let Some(t) = TestDir::with_tools(&["llvm-mc", "llvm-readelf"]) else { return };
    let lib_obj = mc(&t, "x86_64-linux-gnu", "bare", ".globl bare\n.data\n.size bare,8\nbare: .quad 7\n");
    let lib = link(&t, None, "libbare.so", &["-shared"], &[&lib_obj]);
    let main = mc(&t, "x86_64-linux-gnu", "main", ".globl _start\n.text\n_start: mov bare(%rip), %rax\n ret\n");
    for mode in ["-no-pie", "-pie"] {
        let args = [mode, "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"];
        let image = link(&t, None, "bare.out", &args, &[&main, &lib]);
        assert_eq!(dyn_relocs(&image), [("R_X86_64_COPY".to_owned(), "bare".to_owned())], "{mode}");
    }
}

#[test]
fn riscv_gnu_protected_ifunc_plt_slot_is_irelative() {
    let Some(t) = TestDir::with_tools(&["llvm-mc", "llvm-readelf"]) else { return };
    let def = mc(
        &t,
        "riscv64-linux-gnu",
        "def",
        ".text\nimpl: ret\nres: lla a0, impl\n ret\n.globl f\n.protected f\n\
         .type f, %gnu_indirect_function\n.set f, res\n.globl g\ng: call f\n ret\n",
    );
    let user = mc(&t, "riscv64-linux-gnu", "use", ".protected f\n.globl h\nh: lla a0, f\n ret\n");
    let image = link(&t, None, "libf.so", &["-shared"], &[&def, &user]);
    let relocs = dyn_relocs(&image);
    assert_eq!(
        relocs,
        [("R_RISCV_IRELATIVE".to_owned(), String::new())],
        "GNU ld 2.44 writes one R_RISCV_IRELATIVE and no JUMP_SLOT for the protected IFUNC"
    );
}
