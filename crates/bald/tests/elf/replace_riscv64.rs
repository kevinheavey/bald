#![cfg(not(windows))]

mod replace_tls;

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_libc::bald_as_ld;
use bald_test_support_base::elf_tools::{available, read_at_va, readelf_stdout};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_incremental::loader_view::assert_loads_like;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A GNU cross toolchain, its glibc and the qemu that runs its programs.
struct Target {
    gcc: &'static str,
    gxx: &'static str,
    qemu: &'static str,
    sysroot: &'static str,
}

const A64: Target = Target {
    gcc: "aarch64-linux-gnu-gcc",
    gxx: "aarch64-linux-gnu-g++",
    qemu: "qemu-aarch64-static",
    sysroot: "/usr/aarch64-linux-gnu",
};

const RV: Target = Target {
    gcc: "riscv64-linux-gnu-gcc",
    gxx: "riscv64-linux-gnu-g++",
    qemu: "qemu-riscv64-static",
    sysroot: "/usr/riscv64-linux-gnu",
};

impl Target {
    fn cross(&self) -> bool {
        let found =
            available(self.gcc) && available(self.qemu) && Path::new(self.sysroot).join("lib/libc.so.6").exists();
        if !found {
            eprintln!("skipping: needs {}, its glibc and {}", self.gcc, self.qemu);
        }
        found
    }

    fn compile(&self, t: &TestDir, name: &str, source: &str, flags: &[&str]) -> PathBuf {
        let file = t.write(name, source);
        let object = file.with_extension("o");
        Command::new(self.gcc).arg("-c").args(flags).arg(&file).arg("-o").arg(&object).checked_output();
        object
    }

    /// Link `inputs` into `image` through the GCC driver (the C++ one for a
    /// directory with `main.cc`), with bald as `ld` or as `ld.lld`; cached
    /// unless the image is `fresh`. Returns stderr.
    fn link(&self, t: &TestDir, lld: bool, image: &str, flags: &[&str], inputs: &[PathBuf]) -> String {
        let tools = bald_as_ld(t);
        let mut command = Command::new(if t.path("main.cc").exists() { self.gxx } else { self.gcc });
        command.arg(format!("-B{}/", tools.display()));
        if lld {
            bald_as(&tools, "ld.lld");
            command.arg("-fuse-ld=lld");
        }
        command.args(["-Wl,--incremental", "-Wl,--stats", "-Wl,--no-fork"]).args(flags);
        command.arg("-o").arg(t.path(image)).args(inputs);
        command.env("BALD_CACHE", if image == "fresh" { "0".into() } else { t.path("cache") });
        let out = command.checked_output();
        String::from_utf8_lossy(&out.stderr).into_owned()
    }

    fn run(&self, t: &TestDir, image: &str) -> (Option<i32>, String) {
        let mut command = Command::new(self.qemu);
        command.args(["-L", self.sysroot, "-E"]).arg(format!("LD_LIBRARY_PATH={}", t.dir.path().display()));
        let out = command.arg(t.path(image)).output().unwrap();
        (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned())
    }

    /// Relink `image` after an edit: the patch is made, the image looks to the
    /// loader as a full link of the same inputs does, and runs as it does.
    #[track_caller]
    fn relink(&self, t: &TestDir, lld: bool, flags: &[&str], inputs: &[PathBuf]) -> (Option<i32>, String) {
        let log = self.link(t, lld, "out", flags, inputs);
        assert!(replaced(&log), "{flags:?}: {log}");
        self.link(t, lld, "fresh", flags, inputs);
        assert_loads_like(&t.path("out"), &t.path("fresh"));
        let ran = self.run(t, "out");
        assert_eq!(ran, self.run(t, "fresh"), "{flags:?}: {log}");
        ran
    }
}

fn replaced(log: &str) -> bool {
    log.contains("replace-link")
}

const LIBRARY: &str = "__thread int lib_tls = 40;\nint lib_var = 9;\n\
    int lib_fn(int x) { return x + lib_var + lib_tls; }\nint lib_other(int x) { return x * 5; }\n";

const MAIN: &str = "#include <stdio.h>\n__thread int tl_b = 7;\nint g_b = 11;\nextern int g_a;\n\
    typedef int (*fn)(int);\nfn get_fa(void);\nint fa(int), sw(int);\n\
    int fb(int x) { return x + g_a + tl_b; }\n\
    int main(int argc, char **argv) {\n    (void)argv;\n    fn f = get_fa();\n\
    printf(\"%d %d %d %d\\n\", fa(argc), f(2), f == fa, sw(argc + 2));\n    return 0;\n}\n";

/// The edited unit: `first` as the full link has it, and then with calls
/// to new imports (one bound on its first call), a new weak reference, a
/// library's variable and thread-local, a new function, a larger jump
/// table, and thread-local data of another shape.
fn unit(first: bool) -> String {
    let (more, grown, cases, data) = if first {
        ("", "", "", "")
    } else {
        (
            " + (int)strtol(\"12\", 0, 10) + tl_b + lib_tls + lib_other(x) + lib_var + (int)tl_new",
            "x += extra(x); puts(\"edited\"); if (wk2) x += wk2(x); tl_new += x;",
            "case 7: return 77; case 8: return 85; case 9: return 93;",
            "__thread long tl_new __attribute__((aligned(32))) = 1000;\n\
             int extra(int y) { return y * 77 + tl_a; }\n",
        )
    };
    format!(
        "#include <stdio.h>\n#include <stdlib.h>\n__thread int tl_a = 5;\nstatic __thread int tl_s;\n\
         extern __thread int tl_b;\nextern __thread int lib_tls;\nextern int g_b, lib_var;\nint g_a = 3;\n\
         int fa(int x);\nint fb(int x);\nint lib_fn(int);\nint lib_other(int);\n\
         __attribute__((weak)) int wk(int);\n__attribute__((weak)) int wk2(int);\n{data}\
         __attribute__((noinline)) static int loc(int x) {{ return x * 3 + g_b{more}; }}\n\
         typedef int (*fn)(int);\nfn fp = fb;\nfn get_fa(void) {{ return fa; }}\n\
         int fa(int x) {{ tl_s += x; {grown} tl_a += tl_b; if (wk) x += wk(1);\n\
         return loc(x) + fb(x) + tl_a + tl_s + lib_fn(x); }}\n\
         int sw(int v) {{ switch (v) {{ case 1: return 11; case 2: return 27; case 3: return 31;\n\
         case 4: return 47; case 5: return 59; case 6: return 61; {cases} default: return 0; }} }}\n"
    )
}

/// A link's relaxation shortens code by what its own layout decides, and
/// with it the size of each function the image exports: of `main`, and of
/// every function another object loads the address of, in a GNU link. So
/// a riscv64 image is re-placed where the link relaxes nothing, where the
/// objects leave it nothing to relax, or where it exports no function.
#[test]
fn a_pie_is_re_placed_as_a_full_link_lays_it_out() {
    type Case = (bool, &'static [&'static str], &'static [&'static str]);
    let a64: &[Case] = &[
        (false, &["-fPIE", "-ffunction-sections"], &["-pie"]),
        (true, &["-fPIE", "-ffunction-sections"], &["-pie"]),
        (false, &["-fPIC", "-ffunction-sections"], &["-pie"]),
    ];
    let rv: &[Case] = &[
        (false, &["-fPIE"], &["-pie", "-Wl,--no-relax"]),
        (false, &["-fPIE", "-mno-relax"], &["-pie"]),
        (true, &["-fPIE"], &["-pie"]),
        (true, &["-fPIE", "-ffunction-sections", "-falign-functions=16"], &["-pie", "-Wl,--gc-sections"]),
    ];
    for (target, cases) in [(&A64, a64), (&RV, rv)] {
        if !target.cross() {
            continue;
        }
        for &(lld, compiled, linked) in cases {
            let t = TestDir::new();
            let flags = [compiled, &["-O2", "-g"]].concat();
            let library = target.compile(&t, "lib.c", LIBRARY, &["-fPIC", "-O2"]);
            let mut shared = Command::new(target.gcc);
            shared.args(["-shared", "-Wl,-soname,libt.so", "-o"]).arg(t.path("libt.so")).arg(library);
            shared.checked_output();
            let inputs = [target.compile(&t, "main.c", MAIN, &flags), t.path("unit.o"), t.path("libt.so")];
            // A descriptor's access to a library's thread-local is a full link's.
            let pic = compiled.contains(&"-fPIC");
            let source = |first: bool| if pic { unit(first).replace(" + lib_tls", "") } else { unit(first) };
            target.compile(&t, "unit.c", &source(true), &flags);
            assert!(!replaced(&target.link(&t, lld, "out", linked, &inputs)));
            assert_eq!(target.run(&t, "out"), (Some(0), "88 102 1 31\n".to_owned()));
            target.compile(&t, "unit.c", &source(false), &flags);
            let ran = target.relink(&t, lld, linked, &inputs);
            assert_eq!(ran.0, Some(0));
            assert!(ran.1.starts_with("edited\nedited\n"), "{ran:?}");
            // The patched image is patched again.
            target.compile(&t, "unit.c", &source(false).replace("return 93;", "return 94;"), &flags);
            target.relink(&t, lld, linked, &inputs);
        }
    }
}

/// A static executable exports nothing, so the image is re-placed though
/// its link relaxes: with code that asks for alignments, whose padding a
/// link trims, and with code that leaves a link nothing to relax.
#[test]
fn a_static_riscv64_executable_is_re_placed_though_its_link_relaxes() {
    skip_unless!(RV.cross());
    let cases: [&[&str]; 3] = [
        &["-fno-pic"],
        &["-fno-pic", "-ffunction-sections", "-falign-functions=16", "-falign-loops=8"],
        &["-fPIE", "-mno-relax"],
    ];
    for compiled in cases {
        let t = TestDir::new();
        let flags = [compiled, &["-O2", "-g"]].concat();
        let inputs =
            [RV.compile(&t, "main.c", MAIN, &flags), t.path("unit.o"), RV.compile(&t, "lib.c", LIBRARY, &flags)];
        RV.compile(&t, "unit.c", &unit(true), &flags);
        assert!(!replaced(&RV.link(&t, false, "out", &["-static", "-Wl,--eh-frame-hdr"], &inputs)));
        assert_eq!(RV.run(&t, "out"), (Some(0), "88 102 1 31\n".to_owned()));
        // A static program's library reads thread-local data in more
        // objects than a template is laid out afresh for: the edit leaves
        // the template as it is.
        let edited = unit(false)
            .replace("__thread long tl_new __attribute__((aligned(32))) = 1000;\n", "")
            .replace(" + (int)tl_new", "")
            .replace(" tl_new += x;", "");
        RV.compile(&t, "unit.c", &edited, &flags);
        let ran = RV.relink(&t, false, &["-static", "-Wl,--eh-frame-hdr"], &inputs);
        assert_eq!(ran.0, Some(0), "{compiled:?}");
        assert!(ran.1.starts_with("edited\nedited\n"), "{ran:?}");
        RV.compile(&t, "unit.c", &edited.replace("return 93;", "return 94;"), &flags);
        RV.relink(&t, false, &["-static", "-Wl,--eh-frame-hdr"], &inputs);
    }
}

/// The unit of a shared library, and then with a function grown, a new
/// export and a call to a new import.
fn library_unit(first: bool) -> String {
    let (more, grown, cases, data) = if first {
        ("", "", "", "")
    } else {
        (
            " + (int)strtol(\"12\", 0, 10)",
            "x += extra(x); puts(\"edited\");",
            "case 7: return 77; case 8: return 85; case 9: return 93;",
            "int extra(int y) { return y * 77 + g_a; }\n",
        )
    };
    format!(
        "#include <stdio.h>\n#include <stdlib.h>\nextern int g_b;\nint g_a = 3;\nint fa(int x);\nint fb(int x);\n{data}\
         __attribute__((noinline)) static int loc(int x) {{ return x * 3 + g_b + atoi(\"0\"){more}; }}\n\
         typedef int (*fn)(int);\nfn fp = fb;\nfn get_fa(void) {{ return fa; }}\n\
         int fa(int x) {{ {grown} return loc(x) + fb(x); }}\n\
         int sw(int v) {{ switch (v) {{ case 1: return 11; case 2: return 27; case 3: return 31;\n\
         case 4: return 47; case 5: return 59; case 6: return 61; {cases} default: return 0; }} }}\n"
    )
}

/// A shared library's exports are sized by their code, so it is re-placed
/// where its link relaxes nothing; the program that uses it runs as with
/// a full link's.
#[test]
fn a_riscv64_shared_library_is_re_placed_for_the_program_that_uses_it() {
    skip_unless!(RV.cross());
    let main = "#include <stdio.h>\nint g_b = 11;\nextern int g_a;\ntypedef int (*fn)(int);\nfn get_fa(void);\n\
        int fa(int), sw(int);\nint fb(int x) { return x + g_a; }\n\
        int main(int argc, char **argv) {\n    (void)argv;\n    fn f = get_fa();\n\
        printf(\"%d %d %d %d\\n\", fa(argc), f(2), f == fa, sw(argc + 2));\n    return 0;\n}\n";
    for linked in [&["-Wl,--no-relax"][..], &["-Wl,--no-relax", "-Wl,--gc-sections", "-Wl,-z,now"]] {
        let t = TestDir::new();
        let flags = ["-fPIC", "-O2", "-g", "-ffunction-sections"];
        let linked = [&["-shared", "-Wl,-soname,libu.so"], linked].concat();
        let inputs = [t.path("unit.o")];
        RV.compile(&t, "unit.c", &library_unit(true), &flags);
        assert!(!replaced(&RV.link(&t, false, "libu.so", &linked, &inputs)));
        let program = RV.compile(&t, "main.c", main, &["-fPIE", "-O2"]);
        let mut driver = Command::new(RV.gcc);
        driver.arg(program).arg(t.path("libu.so")).arg("-o").arg(t.path("prog"));
        driver.checked_output();
        assert_eq!(RV.run(&t, "prog"), (Some(0), "18 22 1 31\n".to_owned()));
        for edit in ["return 93;", "return 94;"] {
            RV.compile(&t, "unit.c", &library_unit(false).replace("return 93;", edit), &flags);
            let log = RV.link(&t, false, "libu.so", &linked, &inputs);
            assert!(replaced(&log), "{linked:?}: {log}");
            RV.link(&t, false, "fresh", &linked, &inputs);
            assert_loads_like(&t.path("libu.so"), &t.path("fresh"));
            let ran = RV.run(&t, "prog");
            assert!(ran.1.starts_with("edited\nedited\n"), "{ran:?}: {log}");
            // The same program with the full link's library.
            std::fs::create_dir_all(t.path("full")).unwrap();
            std::fs::copy(t.path("fresh"), t.path("full/libu.so")).unwrap();
            let mut command = Command::new(RV.qemu);
            command.args(["-L", RV.sysroot, "-E"]).arg(format!("LD_LIBRARY_PATH={}", t.path("full").display()));
            let out = command.arg(t.path("prog")).output().unwrap();
            assert_eq!(ran, (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned()));
        }
    }
}

/// `_start` for a program without a C library: the global pointer a
/// relaxing link addresses data from, then `main`, then `exit`.
const START: &str = "\t.text\n\t.globl _start\n\t.type _start, @function\n_start:\n\t.option push\n\
    \t.option norelax\n\tla gp, __global_pointer$\n\t.option pop\n\tcall main\n\tli a7, 93\n\tecall\n\
    \t.size _start, .-_start\n";

fn symbol(image: &Path, name: &str) -> u64 {
    let table = readelf_stdout(&["-s", "-W"], image);
    let line = table.lines().find(|line| line.split_whitespace().nth(7) == Some(name)).expect("no such symbol");
    u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap()
}

/// A function that outgrows its place moves, and its old address, which
/// another object holds and calls through, jumps to it: by a `jal` where
/// that reaches, which changes no register, and farther through `t3`.
#[test]
fn a_moved_riscv64_function_leaves_a_jump_to_its_body() {
    skip_unless!(RV.cross());
    for (arch, far) in [("-march=rv64gc", false), ("-march=rv64g", false), ("-march=rv64gc", true)] {
        let t = TestDir::new();
        let flags = [arch, "-mabi=lp64d", "-O2", "-ffreestanding", "-fno-pic", "-ffunction-sections"];
        // With four megabytes of data, the patch's code is out of a `jal`'s reach.
        let (big, read) = if far { ("char big[4 << 20];\n", " + big[77]") } else { ("", "") };
        let main = format!(
            "typedef int (*fn)(int);\nint f(int), g(int);\nvolatile fn fp = f;\nvolatile fn gq = g;\n{big}\
             int main(void) {{ return fp(4) + gq(5) + (fp == f){read}; }}\n"
        );
        let small = "int ga = 3;\nint f(int x) { return x + ga; }\nint g(int x) { return x * 2; }\n";
        let large = "int ga = 3;\nint gb = 100;\nint f(int x) { if (x > 100) return x * ga + gb;\n\
            if (x < -5) return x - gb * ga; return x + ga + gb / 50 + (x & 1) * gb; }\n\
            int g(int x) { return x * 2; }\n";
        let inputs =
            [RV.compile(&t, "start.S", START, &flags), t.path("unit.o"), RV.compile(&t, "main.c", &main, &flags)];
        let link_flags = ["-nostdlib", "-static", "-Wl,--eh-frame-hdr"];
        RV.compile(&t, "unit.c", small, &flags);
        assert!(!replaced(&RV.link(&t, false, "out", &link_flags, &inputs)));
        assert_eq!(RV.run(&t, "out").0, Some(18));
        let was = symbol(&t.path("out"), "f");
        RV.compile(&t, "unit.c", large, &flags);
        // The pointer the other object holds is the function's still.
        assert_eq!(RV.relink(&t, false, &link_flags, &inputs).0, Some(20), "{arch} {far}");
        let body = symbol(&t.path("out"), "f");
        assert_ne!(body, was);
        let jump = read_at_va(&t.path("out"), was, 8);
        let words: Vec<u32> = jump.as_chunks::<4>().0.iter().map(|word| u32::from_le_bytes(*word)).collect();
        let distance = body.wrapping_sub(was) as i64;
        if far {
            // auipc t3, %pcrel_hi(body); jalr zero, %pcrel_lo(body)(t3)
            assert!(distance >= 1 << 20);
            let high = (distance + 0x800) >> 12;
            let low = (distance - (high << 12)) as u32 & 0xfff;
            assert_eq!(words, [0x0000_0e17 | (high as u32) << 12, 0x000e_0067 | low << 20]);
        } else {
            // jal zero, body
            let offset = distance as u32;
            let jal = 0x6f
                | ((offset >> 20) & 1) << 31
                | ((offset >> 1) & 0x3ff) << 21
                | ((offset >> 11) & 1) << 20
                | ((offset >> 12) & 0xff) << 12;
            assert_eq!(words, [jal, 0]);
        }
    }
}

/// Data that grows moves, and the unchanged object that reads it is laid
/// out again: its code as the compiler wrote it, which the image has
/// relaxed.
#[test]
fn riscv64_data_that_grows_moves_with_the_code_that_reads_it() {
    skip_unless!(RV.cross());
    let main = "#include <stdio.h>\nextern int table[];\nextern int count;\nint sum(void);\n\
        long first[4] = {5, 6, 7, 8};\n\
        int main(void) {\n    int s = 0;\n    for (int i = 0; i < count; i++) s += table[i];\n\
        printf(\"%d %d\\n\", s, sum() + (int)first[1] - 6);\n    return 0;\n}\n";
    let first = "int table[4] = {1, 2, 3, 4};\nint count = 4;\nint sum(void) { return table[0] + table[3]; }\n";
    let edited = "int table[40] = {1, 2, 3, 4, [39] = 100};\nint count = 40;\n\
        int sum(void) { return table[0] + table[39]; }\n";
    let t = TestDir::new();
    let flags = ["-fno-pic", "-O2"];
    let inputs = [RV.compile(&t, "main.c", main, &flags), t.path("unit.o")];
    RV.compile(&t, "unit.c", first, &flags);
    assert!(!replaced(&RV.link(&t, false, "out", &["-static", "-Wl,--eh-frame-hdr"], &inputs)));
    assert_eq!(RV.run(&t, "out"), (Some(0), "10 5\n".to_owned()));
    RV.compile(&t, "unit.c", edited, &flags);
    assert_eq!(RV.relink(&t, false, &["-static", "-Wl,--eh-frame-hdr"], &inputs), (Some(0), "110 101\n".to_owned()));
}

/// Assembly may run on from one section into the next: neither an edit nor
/// the room an incremental layout leaves for edits may part them.
#[test]
fn riscv64_code_that_runs_on_stays_next_to_what_it_runs_into() {
    skip_unless!(RV.cross());
    let split = |head: usize, last: &str, tail: usize| {
        format!(
            ".section .text.g,\"ax\"\n.globl g\ng: li a0, 1\n{}{last}\n.section .text.rest,\"ax\"\n{}ret\n",
            "addi a0, a0, 1\n".repeat(head),
            "addi a0, a0, 9\n".repeat(tail),
        )
    };
    let main = "#include <stdio.h>\nint g(void);\nint main(void) { printf(\"%d\\n\", g()); return 0; }\n";
    for (lld, flags, last) in [
        (false, &[][..], ""),
        (true, &[], ""),
        (true, &["-Wl,--no-eh-frame-hdr"], ""),
        // `gettid`, which returns; upper halves that look like `c.nop`, `c.unimp`; filler.
        (false, &[], "mv t0, a0\nli a7, 178\necall\n.section .text.back,\"ax\"\nmv a0, t0"),
        (true, &[], "lbu a1, 0(sp)"),
        (false, &[], ".option norvc\nli a1, 0"),
        (true, &[], "nop"),
    ] {
        let t = TestDir::new();
        let inputs = [RV.compile(&t, "main.c", main, &["-O1"]), t.path("g.o")];
        for (head, tail) in [(1, 1), (40, 1), (1, 40)] {
            RV.compile(&t, "g.s", &split(head, last, tail), &[]);
            RV.link(&t, lld, "out", flags, &inputs);
            let sum = 1 + head + 9 * tail;
            assert_eq!(RV.run(&t, "out"), (Some(0), format!("{sum}\n")), "lld: {lld}, {flags:?}, {last}");
        }
    }
}

/// A thread-local that changes places with its neighbour in the section still
/// has its old address, which says nothing of where the section goes.
#[test]
fn riscv64_swapped_thread_locals_stay_off_another_objects() {
    skip_unless!(RV.cross());
    let main = "#include <stdio.h>\nextern __thread int a;\nlong other(void);\n\
                int main(void) { printf(\"%lx %d\\n\", other(), a); return 0; }\n";
    let other = "__thread long first = 7;\nlong other(void) { return first; }\n";
    let word = |name: &str, value: u32| format!(".type {name}, @object\n{name}: .word {value}\n.size {name}, 4\n");
    let start = ".globl a\n.section .tdata,\"awT\"\n.p2align 2\n";
    for lld in [false, true] {
        let t = TestDir::new();
        let inputs =
            [RV.compile(&t, "main.c", main, &["-O1"]), RV.compile(&t, "other.c", other, &["-O1"]), t.path("d.o")];
        for data in [[word("a", 1), word("b", 9)], [word("b", 9), word("a", 1)]] {
            RV.compile(&t, "d.s", &format!("{start}{}", data.concat()), &[]);
            RV.link(&t, lld, "out", &[], &inputs);
            assert_eq!(RV.run(&t, "out"), (Some(0), "7 1\n".to_owned()), "lld: {lld}");
        }
    }
}

/// Exceptions unwind through re-placed code: its new frame descriptions
/// (whose ranges and advances RISC-V gives as pairs of labels), its landing
/// pads and its tables, which a static image's start-up code also
/// registers by the address of the section the patch moves.
#[test]
fn exceptions_unwind_through_re_placed_code() {
    let main = "#include <cstdio>\nint middle(int, int *);\nint depth(int x) { return x * 2; }\n\
        int main(int argc, char **) {\n    int count = 0, sum = 0;\n    for (int i = 0; i < 6; i++) {\n\
        try { sum += middle(i + argc - 1, &count); }\n\
        catch (int e) { std::printf(\"caught %d\\n\", e); sum += 100; }\n\
        catch (long e) { std::printf(\"long %ld\\n\", e); sum += 1000; }\n    }\n\
        std::printf(\"%d %d\\n\", sum, count);\n    return 0;\n}\n";
    let head = "int depth(int x);\nstruct Guard { int *p; ~Guard() { ++*p; } };\n";
    let first = "int thrower(int x) { if (x > 2) throw x; return x; }\n\
        int middle(int x, int *count) { Guard g{count}; return thrower(x) + depth(x); }\n";
    // A new function that throws, and a handler that throws again.
    let edited = "static int inner(int x) { if (x == 4) throw 44L; return x * 3; }\n\
        int thrower(int x) { if (x > 4) throw x * 3; return x + inner(x); }\n\
        int middle(int x, int *count) {\n    Guard g{count};\n\
        try { return thrower(x) + depth(x); } catch (long e) { ++*count; throw e + 1; }\n}\n";
    let a64: &[(&str, &str)] = &[("-fno-pic", "-static"), ("-fPIE", "-static-pie"), ("-fPIE", "-pie")];
    let rv: &[(&str, &str)] = &[("-fno-pic", "-static"), ("-fPIE", "-pie")];
    for (target, shapes) in [(&A64, a64), (&RV, rv)] {
        if !target.cross() || !available(target.gxx) {
            continue;
        }
        for &(pic, shape) in shapes {
            let t = TestDir::new();
            let flags = [pic, "-O2", "-g", "-ffunction-sections"];
            let inputs = [target.compile(&t, "main.cc", main, &flags), t.path("unit.o")];
            let link_flags = [shape, "-Wl,--eh-frame-hdr"];
            target.compile(&t, "unit.cc", &format!("{head}{first}"), &flags);
            assert!(!replaced(&target.link(&t, false, "out", &link_flags, &inputs)));
            assert_eq!(target.run(&t, "out"), (Some(0), "caught 3\ncaught 4\ncaught 5\n309 6\n".to_owned()));
            target.compile(&t, "unit.cc", &format!("{head}{edited}"), &flags);
            let ran = target.relink(&t, false, &link_flags, &inputs);
            assert_eq!(ran, (Some(0), "long 45\ncaught 15\n1136 7\n".to_owned()), "{shape}");
        }
    }
}

/// Where a patch cannot leave what a full link would, the link runs in
/// full, and says why; what a GNU link exports for loads through the GOT
/// follows the loads.
#[test]
fn what_a_riscv64_patch_cannot_match_links_in_full() {
    skip_unless!(RV.cross());
    // A GNU link exports `fa`, whose address another object loads. A
    // full link's relaxation would leave its code shorter than the patch
    // does: the size the image gives it is layout, and the patch is made.
    let t = TestDir::new();
    let flags = ["-fPIE", "-O2"];
    let library = RV.compile(&t, "lib.c", LIBRARY, &["-fPIC", "-O2"]);
    let mut shared = Command::new(RV.gcc);
    shared.args(["-shared", "-Wl,-soname,libt.so", "-o"]).arg(t.path("libt.so")).arg(library);
    shared.checked_output();
    let inputs = [RV.compile(&t, "main.c", MAIN, &flags), t.path("unit.o"), t.path("libt.so")];
    RV.compile(&t, "unit.c", &unit(true), &flags);
    RV.link(&t, false, "out", &["-pie"], &inputs);
    RV.compile(&t, "unit.c", &unit(false), &flags);
    let log = RV.link(&t, false, "out", &["-pie"], &inputs);
    assert!(replaced(&log), "{log}");
    RV.link(&t, false, "fresh", &["-pie"], &inputs);
    assert_eq!(RV.run(&t, "out"), RV.run(&t, "fresh"));
    bald_test_support_incremental::loader_view::assert_loads_like(&t.path("out"), &t.path("fresh"));
    // A GNU link exports what code loads through the GOT, as code that
    // may be in a shared library loads its own globals.
    let t = TestDir::new();
    let flags = ["-fPIC", "-O2"];
    let main = "int twice(int);\nint main(void) { return twice(4); }\n";
    let inputs = [RV.compile(&t, "main.c", main, &flags), t.path("unit.o")];
    let linked = ["-pie", "-Wl,--no-relax"];
    RV.compile(&t, "unit.c", "int a = 1;\nint twice(int x) { return 2 * x + a; }\n", &flags);
    RV.link(&t, false, "out", &linked, &inputs);
    assert_eq!(RV.run(&t, "out").0, Some(9));
    // A new global that is loaded so is exported, as a full link does.
    RV.compile(&t, "unit.c", "int a = 1;\nint b = 2;\nint twice(int x) { return 2 * x + a + b; }\n", &flags);
    assert_eq!(RV.relink(&t, false, &linked, &inputs).0, Some(11));
    // And one that is loaded no longer is exported no longer.
    RV.compile(&t, "unit.c", "int a = 1;\nint b = 2;\nint twice(int x) { return 2 * x + a; }\n", &flags);
    assert_eq!(RV.relink(&t, false, &linked, &inputs).0, Some(9));
    // A definition of an unchanged object that a changed one comes to
    // load is exported, and is no longer once none loads it.
    let t = TestDir::new();
    let held = RV.compile(&t, "held.c", "int c = 5;\nint d = 6;\n", &flags);
    let inputs = [RV.compile(&t, "main.c", main, &flags), t.path("unit.o"), held];
    RV.compile(&t, "unit.c", "extern int c;\nint twice(int x) { return 2 * x + c; }\n", &flags);
    RV.link(&t, false, "out", &linked, &inputs);
    RV.compile(&t, "unit.c", "extern int c, d;\nint twice(int x) { return 2 * x + c + d; }\n", &flags);
    assert_eq!(RV.relink(&t, false, &linked, &inputs).0, Some(19));
    RV.compile(&t, "unit.c", "extern int c;\nint twice(int x) { return 2 * x + c; }\n", &flags);
    assert_eq!(RV.relink(&t, false, &linked, &inputs).0, Some(13));
}

/// A function shorter than a jump (a compressed `ret`) that grows leaves
/// none where it was: it moves, and the object that calls it and takes its
/// address is laid out again, though the link had relaxed its call.
#[test]
fn a_riscv64_function_with_no_room_for_a_jump_moves_with_its_callers() {
    skip_unless!(RV.cross());
    let main = "#include <stdio.h>\nint tiny(int);\nint (*taken)(int) = tiny;\n\
        int main(void) { printf(\"%d %d\\n\", tiny(3), taken(4)); return 0; }\n";
    let t = TestDir::new();
    let flags = ["-fno-pic", "-O1", "-ffunction-sections"];
    let linked = ["-static", "-Wl,--eh-frame-hdr"];
    let inputs = [RV.compile(&t, "main.c", main, &flags), t.path("unit.o")];
    RV.compile(&t, "unit.c", "__attribute__((naked)) int tiny(int x) { __asm__(\"ret\"); }\n", &flags);
    assert!(!replaced(&RV.link(&t, false, "out", &linked, &inputs)));
    assert_eq!(RV.run(&t, "out"), (Some(0), "3 4\n".to_owned()));
    RV.compile(&t, "unit.c", "int tiny(int x) { return x * 3 + 1; }\n", &flags);
    assert_eq!(RV.relink(&t, false, &linked, &inputs), (Some(0), "10 13\n".to_owned()));
}

/// `_start` with a note that marks the object for branch target
/// identification, as the compiler marks the others.
const A64_START: &str = "\t.text\n\t.globl _start\n\t.type _start, %function\n_start:\n\tbti c\n\tbl main\n\
    \tmov x8, #93\n\tsvc #0\n\t.size _start, .-_start\n\t.section .note.gnu.property,\"a\"\n\t.p2align 3\n\
    \t.long 4\n\t.long 16\n\t.long 5\n\t.asciz \"GNU\"\n\t.long 0xc0000000\n\t.long 4\n\t.long 1\n\t.long 0\n";

/// qemu-user enforces branch target identification.
#[test]
fn a_moved_aarch64_function_leaves_a_landing_pad_and_a_branch() {
    skip_unless!(A64.cross());
    for protection in ["-mbranch-protection=bti", "-mbranch-protection=none"] {
        let t = TestDir::new();
        let flags = [protection, "-O2", "-ffreestanding", "-fno-pic", "-ffunction-sections"];
        // Another object holds the function's address, and calls through it.
        let main = "typedef int (*fn)(int);\nint f(int), g(int);\nvolatile fn fp = f;\nvolatile fn gp = g;\n\
            int main(void) { return fp(4) + gp(5) + (fp == f); }\n";
        let small = "int ga = 3;\nint f(int x) { return x + ga; }\nint g(int x) { return x * 2; }\n";
        let large = "int ga = 3;\nint gb = 100;\nint f(int x) { if (x > 100) return x * ga + gb;\n\
            if (x < -5) return x - gb * ga; return x + ga + gb / 50 + (x & 1) * gb; }\n\
            int g(int x) { return x * 2; }\n";
        let inputs =
            [A64.compile(&t, "start.S", A64_START, &flags), t.path("unit.o"), A64.compile(&t, "main.c", main, &flags)];
        let link_flags = ["-nostdlib", "-static", "-Wl,--eh-frame-hdr"];
        A64.compile(&t, "unit.c", small, &flags);
        assert!(!replaced(&A64.link(&t, false, "out", &link_flags, &inputs)));
        assert_eq!(A64.run(&t, "out").0, Some(18));
        let guarded = readelf_stdout(&["-n"], &t.path("out")).contains("BTI");
        assert_eq!(guarded, protection.ends_with("bti"));
        let was = symbol(&t.path("out"), "f");
        A64.compile(&t, "unit.c", large, &flags);
        // The pointer the other object holds is the function's still, and
        // an indirect call through it lands where it may.
        assert_eq!(A64.relink(&t, false, &link_flags, &inputs).0, Some(20));
        let body = symbol(&t.path("out"), "f");
        assert_ne!(body, was);
        let jump = read_at_va(&t.path("out"), was, 8);
        let words: Vec<u32> = jump.as_chunks::<4>().0.iter().map(|word| u32::from_le_bytes(*word)).collect();
        let branch = |from: u64| 0x1400_0000 | (((body - from) >> 2) as u32 & 0x03ff_ffff);
        if guarded {
            // bti c; b body
            assert_eq!(words, [0xd503_245f, branch(was + 4)]);
        } else {
            assert_eq!(words[0], branch(was));
        }
    }
}

/// A shared library's code reaches a thread-local through what the loader
/// fills: a descriptor's two words (on AArch64), the pair `__tls_get_addr`
/// is given (on RISC-V), or a slot that holds its offset from the thread
/// pointer. An edit that reads the ones the link made slots for is
/// re-placed; one that needs another, or leaves one unread, links in full.
#[test]
fn a_shared_library_code_reads_thread_locals_through_the_slots_its_link_made() {
    for target in [&A64, &RV] {
        if !target.cross() {
            continue;
        }
        let pic = ["-O0", "-fPIC", "-ffunction-sections", "-fdata-sections"];
        let optimized = [&pic[..], &["-O2"]].concat();
        let t = TestDir::new();
        let main = target.compile(&t, "main.c", replace_tls::MAIN, &["-O0"]);
        let mut program = Command::new(target.gcc);
        program.arg("-o").arg(t.path("program")).arg(&main).arg("-ldl");
        program.checked_output();
        for lld in [false, true] {
            let inputs = [
                target.compile(&t, "value.c", &replace_tls::value(500, 0, ""), &pic),
                target.compile(&t, "first.c", &replace_tls::first(10, "counter++ + quiet"), &pic),
                target.compile(&t, "second.c", &replace_tls::second(20), &pic),
                target.compile(&t, "third.c", &replace_tls::third(5), &optimized),
            ];
            let _ = std::fs::remove_file(t.path("cache"));
            assert!(!replaced(&target.link(&t, lld, "libuse.so", &["-shared"], &inputs)));
            assert_eq!(target.run(&t, "program").1, "581 3022 584 79\n");
            for (file, source, verdict, says) in replace_tls::edits() {
                let patched = verdict != "full";
                target.compile(&t, file, &source, if file == "third.c" { &optimized } else { &pic });
                let log = target.link(&t, lld, "libuse.so", &["-shared"], &inputs);
                // (An edit that moves nothing is patched where it is.)
                assert_eq!(replaced(&log) || log.contains("patch-link"), patched, "lld {lld}, {says}: {log}");
                assert_eq!(target.run(&t, "program").1, says, "lld {lld}: {log}");
                target.link(&t, lld, "fresh", &["-shared"], &inputs);
                assert_loads_like(&t.path("libuse.so"), &t.path("fresh"));
            }
        }
    }
}

/// A GNU link of a shared library binds a protected export locally (GNU ld
/// PR 33260, as LLD does): taking its address leaves the loader nothing to
/// bind. An object that stops taking it, or takes it again, is patched as a
/// full link lays it out.
#[test]
fn edits_taking_a_protected_exports_address_are_patched_as_full_links() {
    skip_unless!(RV.cross());
    let pic = ["-O1", "-fPIC", "-ffunction-sections"];
    let t = TestDir::new();
    let hub = |takes: bool, add: i32| {
        let taken = if takes { "int (*taken(void))(int) { return shown; }\n" } else { "" };
        format!("int shown(int);\n{taken}int through(int x) {{ return shown(x) + {add}; }}\n")
    };
    let shown = "__attribute__((visibility(\"protected\"))) int shown(int x) { return x * 2; }\n";
    let inputs = [RV.compile(&t, "shown.c", shown, &pic), RV.compile(&t, "hub.c", &hub(true, 1), &pic)];
    assert!(!replaced(&RV.link(&t, false, "libuse.so", &["-shared"], &inputs)));
    for (takes, add, patched, why) in [
        // (A constant alone is patched where it is, whatever reads it.)
        (true, 20, true, ""),
        (false, 20, true, ""),
        (false, 300, true, ""),
        (true, 300, true, ""),
    ] {
        RV.compile(&t, "hub.c", &hub(takes, add), &pic);
        let log = RV.link(&t, false, "libuse.so", &["-shared"], &inputs);
        assert_eq!(replaced(&log) || log.contains("patch-link"), patched, "{takes} {add}: {log}");
        assert!(log.contains(why), "{takes} {add}: {log}");
        RV.link(&t, false, "fresh", &["-shared"], &inputs);
        assert_loads_like(&t.path("libuse.so"), &t.path("fresh"));
    }
}

/// GNU ld exports a program's definition of a name a library it loads
/// defines too, whatever loads it: an edit to code that only calls it
/// leaves the export as it is, and the image is re-placed.
#[test]
fn an_export_that_overrides_a_librarys_definition_stands_through_an_edit() {
    skip_unless!(RV.cross());
    let t = TestDir::new();
    let library = RV.compile(
        &t,
        "lib.c",
        "int twice(int x) { return x * 2; }\nint lib_use(int x) { return twice(x); }\n",
        &["-fPIC", "-O2"],
    );
    let mut shared = Command::new(RV.gcc);
    shared.args(["-shared", "-Wl,-soname,libd.so", "-o"]).arg(t.path("libd.so")).arg(library);
    shared.checked_output();
    let main = "#include <stdio.h>\nint twice(int x) { return x * 3; }\nint lib_use(int), user(int);\n\
        int main(void) { printf(\"%d %d\\n\", lib_use(2), user(2)); return 0; }\n";
    let flags = ["-fPIE", "-O2"];
    let unit = |grown: &str| format!("int twice(int);\nint user(int x) {{ {grown}return twice(x) + 1; }}\n");
    let inputs = [RV.compile(&t, "main.c", main, &flags), t.path("unit.o"), t.path("libd.so")];
    let linked = ["-pie", "-Wl,--no-relax"];
    RV.compile(&t, "unit.c", &unit(""), &flags);
    assert!(!replaced(&RV.link(&t, false, "out", &linked, &inputs)));
    assert_eq!(RV.run(&t, "out"), (Some(0), "6 7\n".to_owned()));
    let exported = readelf_stdout(&["--dyn-syms", "-W"], &t.path("out"));
    assert!(exported.lines().any(|line| line.ends_with(" twice") && !line.contains(" UND ")), "{exported}");
    RV.compile(&t, "unit.c", &unit("int s = 0; for (int i = 0; i < 4; i++) s += twice(i) ^ 5; x += s; "), &flags);
    assert_eq!(RV.relink(&t, false, &linked, &inputs), (Some(0), "6 85\n".to_owned()));
}

/// An archive member's code the image has loads `x` through the GOT. GNU's
/// RISC-V links export it, which Bald does not (GNU ld PR 31398). An edit
/// stops loading `x` itself and calls a function of the member the link had
/// collected: the patch adds that section to the member, and the image, like
/// a full link, still does not export `x`.
#[test]
fn a_member_a_patch_adds_to_still_loads_what_it_exports() {
    skip_unless!(RV.cross());
    let t = TestDir::new();
    let flags = ["-fPIC", "-O2", "-ffunction-sections", "-fdata-sections"];
    let member =
        RV.compile(&t, "m.c", "int x = 4;\nint a(int v) { return v + x; }\nint b(int v) { return v * 3; }\n", &flags);
    let archive = t.path("libm.a");
    let mut ar = Command::new("riscv64-linux-gnu-ar");
    ar.arg("rcs").arg(&archive).arg(member).checked_output();
    let main = "int f(int);\nint main(void) { return f(1); }\n";
    let inputs = [RV.compile(&t, "main.c", main, &flags), t.path("unit.o"), archive];
    let linked = ["-pie", "-Wl,--gc-sections", "-Wl,--no-relax"];
    RV.compile(&t, "unit.c", "extern int x;\nint a(int);\nint f(int v) { return a(v) + x; }\n", &flags);
    RV.link(&t, false, "out", &linked, &inputs);
    assert_eq!(RV.run(&t, "out").0, Some(9));
    RV.compile(&t, "unit.c", "int a(int), b(int);\nint f(int v) { return a(v) + b(v); }\n", &flags);
    assert_eq!(RV.relink(&t, false, &linked, &inputs).0, Some(8));
    let exported = readelf_stdout(&["--dyn-syms", "-W"], &t.path("out"));
    assert!(!exported.lines().any(|line| line.ends_with(" x") && !line.contains(" UND ")), "{exported}");
}

/// GCC reads the C library's stack guard directly in a fixed executable,
/// which holds a copy of it then: an edit leaves that be.
#[test]
fn a64_objects_that_read_a_librarys_variable_directly_are_re_placed() {
    skip_unless!(A64.cross());
    let t = TestDir::new();
    let flags = ["-O1", "-fno-pic", "-fstack-protector-all"];
    let source = |name: &str, extra: &str| {
        format!(
            "extern char **environ;\nvoid sink(char *);\nint {name}(int x) {{\n  char b[40]; b[x % 40] = (char)x;\n\
             \x20 sink(b); {extra} return b[3] + x + (environ != 0);\n}}\n"
        )
    };
    let main = "extern int printf(const char *, ...);\nvoid sink(char *p) { p[3] = 1; }\nint a(int), b(int);\n\
                int main(void) { printf(\"%d\\n\", a(1) + b(2)); return 0; }\n";
    let inputs = [
        A64.compile(&t, "main.c", main, &flags),
        A64.compile(&t, "a.c", &source("a", ""), &flags),
        A64.compile(&t, "b.c", &source("b", ""), &flags),
    ];
    // The last edit adds an import. Of the loader the program uses the guard
    // alone, whose version LLD marks weak where only weak references need it.
    let edits = ["", "x = x * 3 + 1; x ^= x >> 3;", "x = x * 5 + 1; sink(b + 1); x += b[2];", "x += atoi(b);"];
    for lld in [false, true] {
        for (i, extra) in edits.iter().enumerate() {
            A64.compile(&t, "b.c", &format!("int atoi(const char *);\n{}", source("b", extra)), &flags);
            if i == 0 {
                A64.link(&t, lld, "out", &["-no-pie"], &inputs);
            } else {
                A64.relink(&t, lld, &["-no-pie"], &inputs);
            }
        }
        std::fs::remove_file(t.path("out")).unwrap();
    }
}

/// What the objects an edit leaves alone hold of a moved function's
/// address finds the function, not the jump their calls go through: in the
/// forms compilers write, which the link may have made shorter.
#[test]
fn pointers_to_a_moved_function_find_it_on_each_machine() {
    let main = "#include <stdio.h>\nint moving(int);\nvoid *own(void);\nint (*table[])(int) = {moving, 0};\n\
        int (*const fixed[])(int) = {moving, 0};\nint caller(int);\nint main(void) {\n\
        \x20 int (*volatile here)(int) = moving;\n  int (*volatile there)(int) = moving;\n\
        \x20 printf(\"%x %x %x\\n\", *(unsigned *)here, *(unsigned *)table[0], *(unsigned *)fixed[0]);\n\
        \x20 printf(\"%d %d %d %d\\n\", here == there, here == table[0], here == fixed[0], (void *)here == own());\n\
        \x20 printf(\"%d\\n\", here(3) + moving(4) + caller(5));\n  return 0;\n}\n";
    let caller = "int moving(int);\nint caller(int x) { return moving(x) + 1; }\n";
    let moving = |statements| {
        let body = "x = x * 7 + (x >> 3) + calls++;\n".repeat(statements);
        format!("static int calls;\nint moving(int x) {{ {body} return x; }}\nvoid *own(void) {{ return moving; }}\n")
    };
    let pie: (&[&str], &[&str]) = (&["-fPIE"], &["-pie"]);
    let packed: (&[&str], &[&str]) = (&["-fPIE"], &["-pie", "-Wl,-z,pack-relative-relocs"]);
    let kept: (&[&str], &[&str]) = (&["-fPIE"], &["-pie", "-Wl,--no-relax"]);
    let fixed: (&[&str], &[&str]) = (&["-fno-pie"], &["-no-pie"]);
    let fixed_kept: (&[&str], &[&str]) = (&["-fno-pie"], &["-no-pie", "-Wl,--no-relax"]);
    let model = |model: &'static [&str]| -> (&[&str], &[&str]) { (model, &["-no-pie"]) };
    let all = [pie, kept, fixed, fixed_kept];
    // (RISC-V has no packed records.)
    let of_a64 = [packed, model(&["-fno-pie", "-mcmodel=tiny"])];
    let of_rv = [model(&["-fno-pie", "-mcmodel=medany"])];
    for (target, more) in [(&A64, &of_a64[..]), (&RV, &of_rv)] {
        if !target.cross() {
            continue;
        }
        for (compile, link) in all.iter().chain(more) {
            let t = TestDir::new();
            let flags = [&["-O0", "-ffunction-sections", "-fdata-sections"][..], compile].concat();
            target.compile(&t, "moving.c", &moving(1), &flags);
            let main = target.compile(&t, "main.c", main, &flags);
            let inputs = [main, t.path("moving.o"), target.compile(&t, "caller.c", caller, &flags)];
            target.link(&t, false, "out", link, &inputs);
            for statements in [60, 150, 1, 300] {
                target.compile(&t, "moving.c", &moving(statements), &flags);
                let (status, out) = target.relink(&t, false, link, &inputs);
                assert_eq!(status, Some(0), "{compile:?} {link:?}");
                assert!(out.contains("\n1 1 1 1\n"), "{compile:?} {link:?}: {out}");
            }
        }
    }
}

/// A debugger steps into a function that a patch moved from a call, in an
/// unchanged object, that goes to the jump at its old address.
#[test]
fn a_debugger_steps_through_the_jump_to_a_moved_function() {
    let main = "int grows(int);\nint main(int c, char **v) {\n  int r = 1;\n  r += grows(c);\n  return r;\n}\n";
    let grows = |body: &str| {
        format!("int g; __attribute__((noinline)) int grows(int x) {{\n  g += x; {body}\n  return x + g; }}")
    };
    for (target, machine) in [(&A64, "aarch64"), (&RV, "riscv64")] {
        if !target.cross() {
            continue;
        }
        let t = TestDir::new();
        let compile =
            |name: &str, source: &str| target.compile(&t, name, source, &["-O0", "-g", "-ffunction-sections"]);
        let inputs = [compile("main.c", main), compile("grows.c", &grows(""))];
        target.link(&t, false, "out", &["-static"], &inputs);
        compile("grows.c", &grows("for (int i = 0; i < x; i++) g += i * x; g *= 7; g ^= x << 3; g += g / 3;"));
        let log = target.link(&t, false, "out", &["-static"], &inputs);
        assert!(log.contains("replace-link"), "{log}");
        let (image, socket) = (t.path("out").display().to_string(), t.path("socket").display().to_string());
        let debug = |tool: &str, first: &[&str], flag: &str, commands: &[&str], frame: &str| {
            if !available(tool) {
                return;
            }
            let _ = std::fs::remove_file(&socket);
            let mut program = Command::new(target.qemu).args(["-g", &socket, &image]).spawn().unwrap();
            for _ in 0..500 {
                if Path::new(&socket).exists() {
                    break;
                }
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            let mut command = Command::new(tool);
            command.args(first);
            command.args(commands.iter().flat_map(|step| [flag, step]));
            let out = command.arg(&image).output().unwrap();
            let _ = program.kill();
            program.wait().unwrap();
            let out = String::from_utf8_lossy(&out.stdout);
            let stopped = |line: &str| line.starts_with("#0") || line.starts_with("frame #0");
            assert!(out.lines().any(|line| stopped(line) && line.contains(frame)), "{machine}: {out}");
        };
        let connect = format!("target remote {socket}");
        let commands = [&connect, "break main.c:4", "continue", "step", "backtrace 1"];
        debug("gdb-multiarch", &["-nx", "-batch"], "-ex", &commands, "grows (");
        let connect = format!("process connect unix-connect://{socket}");
        // LLDB 18 can lose a RISC-V program as it connects to the emulator.
        if machine == "riscv64" {
            continue;
        }
        let place = format!("target modules load --file {image} --slide 0");
        let commands = [&connect, &place, "b main.c:4", "continue", "step", "frame info"];
        debug("lldb", &["--no-lldbinit", "-b"], "-o", &commands, "`grows(");
    }
}
