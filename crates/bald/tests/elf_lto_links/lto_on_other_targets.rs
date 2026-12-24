#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_drivers::{CheckedCommand, ScratchDir, scratch_dir, uncached_in};
use std::path::PathBuf;
use std::process::Command;

fn compiler() -> std::ffi::OsString {
    std::env::var_os("BALD_A34_CLANG").unwrap_or_else(|| "clang".into())
}

fn have(tool: impl AsRef<std::ffi::OsStr>) -> bool {
    Command::new(tool).arg("--version").output().is_ok_and(|o| o.status.success())
}

fn llvm_gold() -> Option<PathBuf> {
    let out = Command::new(compiler()).arg("-print-file-name=LLVMgold.so").output().ok()?;
    let path = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
    (out.status.success() && path.is_file()).then_some(path)
}

struct Case {
    dir: ScratchDir,
}

impl Case {
    fn new() -> Self {
        let dir = scratch_dir();
        for name in ["ld", "ld.bfd", "ld.lld"] {
            bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), dir.join(name)).unwrap();
        }
        Self { dir }
    }

    fn clang(&self, args: &[&str]) -> std::process::Output {
        uncached_in(compiler(), &self.dir).arg(format!("-B{}/", self.dir.display())).args(args).output().unwrap()
    }
}

/// GNU ld 2.44 offers every input object to the loaded plugins'
/// claim handlers. LLVMgold 18 claims a clang fat LTO object
/// (`-flto -ffat-lto-objects`: machine code plus bitcode in `.llvm.lto`)
/// because it finds the bitcode in `.llvm.lto`, so with an explicit
/// `-plugin LLVMgold.so` (what `clang -flto` passes to a GNU linker) the fat
/// object is compiled from its bitcode into the generated LTO object, which
/// GNU ld places where the first claimed input was. With `m.o` (IR),
/// `a.o` (native) and `b.o` (fat) the `.init_array` is `m, b, a` and the
/// program prints `ctor main`, `ctor fb`, `ctor fa`. Seen identically with
/// GNU ld 2.44 for x86-64 and aarch64 (qemu); LLD 23 links fat objects from
/// machine code unless `--fat-lto-objects`, and so does the ld.lld
/// personality.
#[test]
fn gnu_llvmgold_claims_clang_fat_lto_objects_from_their_bitcode() {
    if !have(compiler()) || llvm_gold().is_none() {
        eprintln!("skipping: clang or LLVMgold 18 not found");
        return;
    }
    let case = Case::new();
    case.dir.write(
        "m.c",
        "#include <stdio.h>\nint fa(void); int fb(void);\n\
         __attribute__((constructor)) static void cm(void) { printf(\"ctor main\\n\"); }\n\
         int main(void) { printf(\"%d\\n\", fa() + fb()); return 0; }\n",
    );
    case.dir.write(
        "a.c",
        "#include <stdio.h>\n\
         __attribute__((constructor)) static void ca(void) { printf(\"ctor fa\\n\"); }\n\
         int fa(void) { return 1; }\n",
    );
    case.dir.write(
        "b.c",
        "#include <stdio.h>\n\
         __attribute__((constructor)) static void cb(void) { printf(\"ctor fb\\n\"); }\n\
         int fb(void) { return 2; }\n",
    );
    for (source, flags) in [("m.c", &["-flto"][..]), ("a.c", &[][..]), ("b.c", &["-flto", "-ffat-lto-objects"][..])] {
        let mut args = vec!["-O2", "-c", source];
        args.extend_from_slice(flags);
        let out = case.clang(&args);
        assert!(out.status.success(), "clang -c {source}: {}", String::from_utf8_lossy(&out.stderr));
    }
    let fat = std::fs::read(case.dir.join("b.o")).unwrap();
    let view = bald_elf64_view::Elf64View::parse(&fat).unwrap();
    assert!(
        view.sections().any(|section| view.section_name_eq(section, b".llvm.lto")),
        "clang must emit a genuine fat object with .llvm.lto; use a fat-LTO-capable clang (19 or newer)"
    );
    let out = case.clang(&["-flto", "-fuse-ld=bfd", "m.o", "a.o", "b.o", "-o", "prog"]);
    assert!(out.status.success(), "bald refused the link: {}", String::from_utf8_lossy(&out.stderr));
    let run = Command::new(case.dir.join("prog")).checked_output();
    assert_eq!(String::from_utf8_lossy(&run.stdout), "ctor main\nctor fb\nctor fa\n3\n");
    let out = case.clang(&["-flto", "-fuse-ld=lld", "m.o", "a.o", "b.o", "-o", "native"]);
    assert!(out.status.success(), "lld-mode link: {}", String::from_utf8_lossy(&out.stderr));
    let run = Command::new(case.dir.join("native")).checked_output();
    // The generated object takes the place of the first bitcode file, `m.o`,
    // not the end of the link (LLD #38738), while `b.o` stays machine code.
    assert_eq!(String::from_utf8_lossy(&run.stdout), "ctor main\nctor fa\nctor fb\n3\n");
}

/// The AArch64 cross GCC with its LTO back end, qemu-user and the glibc
/// cross sysroot, or why they are missing.
fn aarch64_gcc_lto() -> Result<(String, String, PathBuf), String> {
    let gcc = "aarch64-linux-gnu-gcc".to_owned();
    if !have(&gcc) {
        return Err("aarch64-linux-gnu-gcc not found".into());
    }
    let out = Command::new(&gcc).arg("-print-prog-name=lto1").output().map_err(|e| e.to_string())?;
    if !PathBuf::from(String::from_utf8_lossy(&out.stdout).trim()).is_file() {
        return Err("aarch64-linux-gnu-gcc has no lto1".into());
    }
    let qemu = ["qemu-aarch64-static", "qemu-aarch64"]
        .into_iter()
        .find(|qemu| Command::new(qemu).arg("--version").output().is_ok_and(|o| o.status.success()))
        .ok_or("qemu-aarch64 not found")?;
    let sysroot = std::env::var_os("BALD_A34_SYSROOT_AARCH64")
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("BALD_TEST_SYSROOT_PREFIX")
                .map(|prefix| PathBuf::from(prefix).join("usr/aarch64-linux-gnu"))
        })
        .unwrap_or_else(|| PathBuf::from("/usr/aarch64-linux-gnu"));
    if !sysroot.join("lib/libc.so.6").is_file() {
        return Err("no AArch64 glibc sysroot in /usr/aarch64-linux-gnu".into());
    }
    Ok((gcc, qemu.to_owned(), sysroot))
}

/// GNU ld lets an initialized definition in a shared library
/// override a COMMON symbol of a regular object, and it answers GCC's LTO
/// plugin the same way for a COMMON that is still in IR: the resolution
/// file reads `RESOLVED_DYN cm`, so `lto1` reaches `cm` through the GOT and
/// the AArch64 PIE (`aarch64-linux-gnu-ld` 2.44, Ubuntu 2.44-3ubuntu1.3)
/// imports it with `R_AARCH64_GLOB_DAT`. The program prints `547` under
/// qemu-aarch64 with glibc 2.39 (`lib_bump` sets `cm[1] = 7`, `bump` adds
/// 40, `cm[0]` is the library's 5).
#[test]
fn gnu_gcc_lto_common_overridden_by_an_initialized_library_definition_links_on_aarch64() {
    let (gcc, qemu, sysroot) = match aarch64_gcc_lto() {
        Ok(tools) => tools,
        Err(why) => {
            eprintln!("skipping: {why}");
            return;
        }
    };
    let case = Case::new();
    case.dir.write("lib.c", "int cm[64] = { 5 };\nvoid lib_bump(void) { cm[1] += 7; }\n");
    case.dir
        .write("c.c", "int cm[16];\nvoid bump(void) { cm[1] += 40; }\nint sum(void) { return cm[0] * 100 + cm[1]; }\n");
    case.dir.write(
        "m.c",
        "#include <stdio.h>\nvoid bump(void); int sum(void); void lib_bump(void);\n\
         int main(void) { lib_bump(); bump(); printf(\"%d\\n\", sum()); return 0; }\n",
    );
    let gcc_run = |args: &[&str]| {
        uncached_in(&gcc, &case.dir).arg(format!("-B{}/", case.dir.display())).args(args).checked_output();
    };
    gcc_run(&["-O2", "-fPIC", "-shared", "lib.c", "-o", "libl.so"]);
    gcc_run(&["-O2", "-fPIE", "-fcommon", "-flto", "-c", "c.c", "m.c"]);
    gcc_run(&["-O2", "-flto", "m.o", "c.o", "-L.", "-ll", "-o", "prog"]);
    let run = Command::new(&qemu)
        .arg("-L")
        .arg(&sysroot)
        .arg("-E")
        .arg(format!("LD_LIBRARY_PATH={}", case.dir.display()))
        .arg(case.dir.join("prog"))
        .checked_output();
    assert_eq!(String::from_utf8_lossy(&run.stdout), "547\n", "{}", String::from_utf8_lossy(&run.stderr));
}

/// A big-endian GCC LTO object named on the command line reaches GCC's
/// plugin in its own byte order. Small objects are read into the link's
/// arena and byte-swapped there. With an archive in the link the plugin
/// is given those bytes rather than the file, and handing `lto1` the
/// little-endian image failed with "ELF object format mismatch"
/// (s390x-linux-gnu-gcc 13, slim objects and a fat archive member). With
/// `-fno-use-linker-plugin` the fat member links from its machine code.
/// Both programs print `42` under qemu-s390x, as GNU ld 2.44's do.
#[test]
fn gnu_gcc_lto_objects_on_big_endian_s390x_reach_the_plugin_unswapped() {
    let gcc = "s390x-linux-gnu-gcc";
    let sysroot = PathBuf::from("/usr/s390x-linux-gnu");
    let qemu = ["qemu-s390x-static", "qemu-s390x"]
        .into_iter()
        .find(|qemu| Command::new(qemu).arg("--version").output().is_ok_and(|o| o.status.success()));
    let lto1 = Command::new(gcc).arg("-print-prog-name=lto1").output().ok();
    let (Some(qemu), Some(lto1)) = (qemu, lto1) else {
        eprintln!("skipping: s390x-linux-gnu-gcc or qemu-s390x not found");
        return;
    };
    if !PathBuf::from(String::from_utf8_lossy(&lto1.stdout).trim()).is_file()
        || !sysroot.join("lib/libc.so.6").is_file()
    {
        eprintln!("skipping: no s390x lto1 or glibc sysroot");
        return;
    }
    let case = Case::new();
    case.dir.write("f.c", "int f(int x) { return x * 2; }\n");
    case.dir.write("g.c", "int g(int x) { return x + 2; }\n");
    case.dir.write(
        "m.c",
        "#include <stdio.h>\nint f(int); int g(int);\nint main(void) { printf(\"%d\\n\", g(f(20))); return 0; }\n",
    );
    let gcc_run = |args: &[&str]| {
        uncached_in(gcc, &case.dir).arg(format!("-B{}/", case.dir.display())).args(args).checked_output();
    };
    gcc_run(&["-O2", "-flto", "-c", "m.c", "f.c"]);
    gcc_run(&["-O2", "-flto", "-ffat-lto-objects", "-c", "g.c"]);
    uncached_in("s390x-linux-gnu-ar", &case.dir).args(["rcs", "libg.a", "g.o"]).checked_output();
    gcc_run(&["-O2", "-flto", "m.o", "f.o", "libg.a", "-o", "prog"]);
    gcc_run(&["-O2", "-c", "m.c", "f.c"]);
    gcc_run(&["-O2", "-fno-use-linker-plugin", "m.o", "f.o", "libg.a", "-o", "native"]);
    for program in ["prog", "native"] {
        let run = Command::new(qemu).arg("-L").arg(&sysroot).arg(case.dir.join(program)).checked_output();
        assert_eq!(String::from_utf8_lossy(&run.stdout), "42\n", "{program}: {}", String::from_utf8_lossy(&run.stderr));
    }
}

/// `ld.lld -r` without a compiler's `-plugin` keeps GCC's slim IR, as ld.lld 23
/// and GNU ld do. Bald ran the `gcc` on PATH, which refuses AArch64's IR.
#[test]
fn a_bare_partial_link_keeps_the_slim_ir_of_a_cross_gcc() {
    let (gcc, qemu, sysroot) = match aarch64_gcc_lto() {
        Ok(tools) => tools,
        Err(why) => {
            eprintln!("skipping: {why}");
            return;
        }
    };
    let case = Case::new();
    case.dir.write("a.c", "int f(int x) { return x + 1; }\n");
    case.dir.write("b.c", "int f(int);\nint g(int x) { return f(x) * 2; }\n");
    case.dir.write("m.c", "#include <stdio.h>\nint g(int);\nint main(void) { printf(\"%d\\n\", g(20)); return 0; }\n");
    let gcc_run = |args: &[&str]| {
        uncached_in(&gcc, &case.dir).arg(format!("-B{}/", case.dir.display())).args(args).checked_output();
    };
    gcc_run(&["-O2", "-flto", "-c", "a.c", "b.c", "m.c"]);
    for linker in ["ld.lld", "ld.bfd"] {
        uncached_in(case.dir.join(linker), &case.dir).args(["-r", "a.o", "b.o", "-o", "ab.o"]).checked_output();
        gcc_run(&["-O2", "-flto", "m.o", "ab.o", "-o", "prog"]);
        let run = Command::new(&qemu).arg("-L").arg(&sysroot).arg(case.dir.join("prog")).checked_output();
        assert_eq!(String::from_utf8_lossy(&run.stdout), "42\n", "{linker}");
    }
}
