//! GNU links of `-mcmodel=small` PowerPC64 objects whose TOC entries exceed
//! the 64 KiB one TOC pointer reaches: runs of files get a TOC each, and a
//! call between two of them goes through a stub that moves r2.
use bald_test_support_base::cross::{gcc_file, gnu_and_qemu};
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_libc::bald_as_ld;
use bald_test_support_base::elf_tools::readelf;
use bald_test_support_drivers::{CheckedCommand, elf_flavor, write_fixture};
use bald_test_support_elf::elf_harness::bald_ld;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

struct Target {
    gcc: &'static str,
    gxx: &'static str,
    qemu: &'static [&'static str],
}

const LE: Target = Target {
    gcc: "powerpc64le-linux-gnu-gcc",
    gxx: "powerpc64le-linux-gnu-g++",
    qemu: &["qemu-ppc64le-static", "qemu-ppc64le"],
};
/// ELFv1.
const BE: Target = Target {
    gcc: "powerpc64-linux-gnu-gcc",
    gxx: "powerpc64-linux-gnu-g++",
    qemu: &["qemu-ppc64-static", "qemu-ppc64"],
};

struct Cross {
    t: TestDir,
    bdir: PathBuf,
    target: &'static Target,
    qemu: &'static str,
    sysroot: PathBuf,
}

/// Unused TOC entries: two files' do not fit in one TOC.
const FILLER: &str = "asm(\".section .toc,\\\"aw\\\"\\n .space 40000\\n .previous\");\n";

impl Cross {
    fn new(target: &'static Target) -> Option<Self> {
        let Some((gcc, qemu)) = gnu_and_qemu(target.gcc, target.qemu) else {
            eprintln!("skipping: no {} or qemu", target.gcc);
            return None;
        };
        let t = TestDir::new();
        let bdir = bald_as_ld(&t);
        let sysroot = gcc_file(gcc, "libc.a").parent().and_then(Path::parent).unwrap().to_path_buf();
        Some(Self { t, bdir, target, qemu, sysroot })
    }

    /// Compile `source` for small-model code, with TOC entries to fill it.
    fn small(&self, name: &str, source: &str, flags: &[&str]) -> PathBuf {
        let source = write_fixture(self.t.path(name), format!("{FILLER}{source}"));
        let object = source.with_extension("o");
        let compiler = if name.ends_with(".cc") { self.target.gxx } else { self.target.gcc };
        Command::new(compiler)
            .args(["-O1", "-mcmodel=small", "-fno-section-anchors", "-c"])
            .args(flags)
            .input_output(source, &object)
            .checked_as("PPC64 compiler");
        object
    }

    fn link(&self, driver: &str, args: &[&str], inputs: &[&Path], out: &str) -> PathBuf {
        let image = self.t.path(out);
        Command::new(driver)
            .arg(format!("-B{}", self.bdir.display()))
            .args(inputs)
            .args(args)
            .arg(format!("-L{}", self.t.dir.path().display()))
            .output_file(&image)
            .checked_as("PPC64 link");
        image
    }

    fn output(&self, image: &Path) -> String {
        let output = Command::new(self.qemu)
            .arg("-L")
            .arg(&self.sysroot)
            .env("LD_LIBRARY_PATH", self.t.dir.path())
            .arg(image)
            .output()
            .unwrap();
        assert!(output.status.success(), "{}: {output:?}", image.display());
        String::from_utf8(output.stdout).unwrap()
    }
}

fn each(test: impl Fn(&Cross)) {
    for target in [&LE, &BE] {
        if let Some(cross) = Cross::new(target) {
            test(&cross);
        }
    }
}

const MAIN: &str = r#"
#include <stdio.h>
#include <stdlib.h>
extern int first(int), second(int), third(int);
extern int (*callback)(int);
__thread int counter = 3;
int shared = 100;
int plain(int x) { return x * shared; }
int main(void) {
    int values[] = {4, 1, 3, 2};
    int order(const void *, const void *);
    callback = plain;
    qsort(values, 4, sizeof *values, order);
    printf("%d %d %d %d\n", values[0], values[1], values[2], values[3]);
    int one = first(1), two = second(2), three = third(3);
    printf("%d %d %d\n", one, two, three);
    printf("%d %d\n", counter, shared);
    return 0;
}
"#;
const FIRST: &str = r#"
extern int second(int), shared;
extern __thread int counter;
int (*callback)(int);
int first(int x) {
    int sum;
    counter++;
    sum = second(x);
    sum += callback(x);
    return sum + shared;
}
"#;
const SECOND: &str = r#"
#include <string.h>
extern int third(int), shared;
extern __thread int counter;
static __thread int own = 5;
int second(int x) { counter += 10; own += x; shared++; return third(x) + own; }
int order(const void *a, const void *b) {
    int x, y;
    memcpy(&x, a, 4), memcpy(&y, b, 4);
    counter += x == y;
    return (x > y) - (x < y);
}
"#;
const THIRD: &str = r#"
#include <stdlib.h>
extern int shared;
extern __thread int counter;
static int leaf = 7;
int third(int x) { counter += 100; return abs(-x) * leaf + shared; }
"#;

/// Calls and callbacks between files with different TOC pointers, shared TLS
/// and address slots, and calls into the C library. A TOC section named by a
/// script holds the GOT and every `.toc` as GNU ld's own does.
#[test]
fn programs_with_several_tocs_run() {
    each(|p| {
        for (mode, compile) in [("-static", "-fno-pie"), ("-no-pie", "-fno-pie"), ("-pie", "-fPIE")] {
            let objects = [("main.c", MAIN), ("first.c", FIRST), ("second.c", SECOND), ("third.c", THIRD)]
                .map(|(name, source)| p.small(name, source, &[compile]));
            let inputs = objects.each_ref().map(PathBuf::as_path);
            for args in [&[][..], &["-Wl,--gc-sections"], &["-Wl,--emit-relocs"], &["-Wl,--icf=all"]] {
                let image = p.link(p.target.gcc, &[&[mode], args].concat(), &inputs, "program");
                assert_eq!(p.output(&image), "1 2 3 4\n316 124 123\n324 102\n", "{mode} {args:?}");
                if p.target.gcc == LE.gcc && mode != "-static" {
                    // DT_PPC64_OPT says that the image has several TOCs.
                    let dynamic = Command::new(readelf()).arg("-dW").arg(&image).output().unwrap();
                    let dynamic = String::from_utf8_lossy(&dynamic.stdout).into_owned();
                    let opt = dynamic.lines().find(|line| line.contains("70000003")).expect(&dynamic);
                    assert!(opt.ends_with("0x2"), "{opt}");
                }
            }
        }
    });
}

/// The unwinder finds the TOC pointer each frame saved, so an exception
/// reaches a handler in a file with another one.
#[test]
fn exceptions_cross_tocs() {
    each(|p| {
        let thrower = "int depth = 3; struct Error { int value; };\n\
                       void thrower(int x) { if (x) throw Error{x * depth}; depth++; }";
        let middle = "extern void thrower(int); int unwound;\n\
                      struct Guard { ~Guard() { unwound++; } };\n\
                      void middle(int x) { Guard guard; thrower(x); thrower(0); }";
        let main = "#include <cstdio>\nstruct Error { int value; }; extern int unwound, depth; void middle(int);\n\
                    int caught = 1000;\n\
                    int main() { for (int i = 0; i < 3; i++) try { middle(i); } catch (Error &e) { caught += e.value; }\n\
                    std::printf(\"%d %d %d\\n\", caught, unwound, depth); }";
        for (mode, compile) in [("-static", "-fno-pie"), ("-pie", "-fPIE")] {
            let objects = [("main.cc", main), ("middle.cc", middle), ("thrower.cc", thrower)]
                .map(|(name, source)| p.small(name, source, &[compile]));
            let image = p.link(p.target.gxx, &[mode], &objects.each_ref().map(PathBuf::as_path), "exceptions");
            assert_eq!(p.output(&image), "1015 3 5\n");
        }
    });
}

/// A library's TOCs each have the slots of preemptible symbols and of
/// general- and local-dynamic TLS their code uses, relocated by the loader.
#[test]
fn shared_libraries_copy_dynamic_slots() {
    each(|p| {
        let one = "extern int shared; extern __thread int counter; static __thread int own[2] = {1, 2};\n\
                   int two(int); int one(int x) {\n\
                   own[x & 1]++; x = two(x); return x + own[0] + own[1] + shared + counter; }";
        let two = "int shared = 10; __thread int counter = 20; static __thread int own[2] = {3, 4};\n\
                   int one(int); int two(int x) { own[x & 1]++; counter++; return own[0] * own[1] + shared++; }";
        let main = "#include <stdio.h>\nint one(int), two(int); extern int shared; extern __thread int counter;\n\
                    int main(void) { int a = one(1), b = two(0);\n\
                    printf(\"%d %d %d %d\\n\", a, b, shared, counter); }";
        let library = [("one.c", one), ("two.c", two)].map(|(name, source)| p.small(name, source, &["-fPIC"]));
        let main = p.small("main.c", main, &["-fPIE"]);
        for relr in [&[][..], &["-Wl,-z,pack-relative-relocs"]] {
            let args = [&["-shared"], relr].concat();
            p.link(p.target.gcc, &args, &library.each_ref().map(PathBuf::as_path), "libtocs.so");
            let image = p.link(p.target.gcc, &["-pie"], &[&main, &p.t.path("libtocs.so")], "dynamic");
            assert_eq!(p.output(&image), "61 31 12 22\n");
        }
    });
}

/// Editing an input relinks to what a first link writes.
#[test]
fn edited_programs_relink() {
    each(|p| {
        let sources = [("main.c", MAIN), ("first.c", FIRST), ("second.c", SECOND), ("third.c", THIRD)];
        let objects = sources.map(|(name, source)| p.small(name, source, &["-fno-pie"]));
        let inputs = objects.each_ref().map(PathBuf::as_path);
        p.link(p.target.gcc, &["-no-pie"], &inputs, "program");
        for edit in ["leaf = 9", "added = 5, leaf = 9"] {
            p.small("third.c", &THIRD.replace("leaf = 7", edit), &["-fno-pie"]);
            let again = p.link(p.target.gcc, &["-no-pie"], &inputs, "program");
            let first = p.link(p.target.gcc, &["-no-pie"], &inputs, &format!("fresh{}", edit.len()));
            assert!(std::fs::read(again).unwrap() == std::fs::read(first).unwrap(), "{edit}");
        }
    });
}

/// Big-endian ELFv2, which has no C library here.
#[test]
fn big_endian_elfv2_programs_run() {
    let Some(p) = Cross::new(&BE) else { return };
    let start = ".abiversion 2\n.text\n.globl _start\n_start:\n lis 2,.TOC.@ha\n addi 2,2,.TOC.@l\n bl entry\n nop\n\
                 li 0,1\n sc\n";
    let start = write_fixture(p.t.path("start.s"), start);
    let object = start.with_extension("o");
    Command::new(BE.gcc).args(["-mabi=elfv2", "-c"]).input_output(start, &object).checked_as("PPC64 assembler");
    let flags = ["-mabi=elfv2", "-fno-pie", "-ffreestanding"];
    let one = "extern int two(int); int here = 4; int (*volatile pointer)(int) = two;\n\
               int entry(void) { int n = two(here); n += pointer(1); return n + here; }";
    let two = "extern int here; int own = 3; int two(int x) { here++; return x * own + 10; }";
    let (one, two) = (p.small("one.c", one, &flags), p.small("two.c", two, &flags));
    let image = p.t.path("elfv2");
    let output = link(&["-m", "elf64ppc"], &[&object, &one, &two], &image, "gnu");
    assert!(output.status.success(), "{output:?}");
    let output = Command::new(p.qemu).arg(&image).output().unwrap();
    assert_eq!(output.status.code(), Some(41), "{output:?}");
}

fn link(args: &[&str], inputs: &[&Path], image: &Path, personality: &str) -> Output {
    bald_ld().args(["-flavor", elf_flavor(personality)]).args(args).output_file(image).args(inputs).output().unwrap()
}

/// GNU ld refuses a call that cannot restore r2 after it, unless the callee
/// needs no TOC pointer; `--no-multi-toc` and one file with more entries than
/// a TOC holds, which has nothing to divide; and lld never makes several.
#[test]
fn what_needs_one_toc_is_refused() {
    let Some(p) = Cross::new(&LE) else { return };
    let object = |name: &str, text: &str| {
        let source = write_fixture(p.t.path(name), format!(" .abiversion 2\n{text}"));
        let object = source.with_extension("o");
        Command::new(LE.gcc).arg("-c").input_output(source, &object).checked_as("PPC64 assembler");
        object
    };
    let toc = |bytes: u32| {
        format!(" .section .toc,\"aw\",@progbits\n .p2align 3\n .quad 1\n .space {bytes}\n.Lend: .quad 2\n .text\n")
    };
    let function = |name: &str| {
        format!(
            " .section .text.{name},\"ax\",@progbits\n .p2align 2\n .globl {name}\n .type {name},@function\n\
             {name}: addis 2,12,(.TOC.-{name})@ha\n addi 2,2,(.TOC.-{name})@l\n .localentry {name},.-{name}\n"
        )
    };
    let user = |bytes| format!("{}{} ld 3,.Lend@toc(2)\n", toc(bytes), function("user"));
    let leaf =
        " blr\n .section .text.leaf,\"ax\",@progbits\n .p2align 2\n .globl leaf\n .type leaf,@function\nleaf: blr\n";
    let callee = object("callee.s", &(user(40000) + leaf));
    let caller = |name: &str, call: &str| {
        object(name, &format!("{}{} ld 3,.Lend@toc(2)\n {call}\n blr\n", toc(40000), function("_start")))
    };
    let (image, nop, large) = (p.t.path("image"), "lacks a `nop` after it", "the TOC is too large");
    let plain = caller("plain.s", "bl user\n nop");
    let alone = object("alone.s", &(user(70000) + " blr\n"));
    for (args, inputs, personality, want) in [
        (&[][..], [&plain, &callee], "gnu", ""),
        (&["-shared", "-Bsymbolic"], [&plain, &callee], "gnu", ""),
        (&[], [&caller("bare.s", "bl user\n mr 3,3"), &callee], "gnu", nop),
        (&[], [&caller("tail.s", "b user"), &callee], "gnu", nop),
        (&[], [&caller("leaf.s", "bl leaf\n mr 3,3"), &callee], "gnu", ""),
        (&[], [&caller("leaf_tail.s", "b leaf"), &callee], "gnu", ""),
        (&["--no-multi-toc"], [&plain, &callee], "gnu", large),
        (&[], [&caller("short.s", "nop"), &alone], "gnu", large),
        (&[], [&plain, &callee], "lld", large),
    ] {
        let output = link(&[&["-m", "elf64lppc"], args].concat(), &inputs.map(PathBuf::as_path), &image, personality);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let expected = if want.is_empty() { output.status.success() } else { !output.status.success() };
        assert!(expected && stderr.contains(want), "{args:?} {inputs:?} {personality}: want `{want}`: {stderr}");
    }
}

/// `.got : { *(.got .toc) }`, as in GNU ld's own script.
#[test]
fn a_script_with_the_toc_in_the_got_links() {
    let Some(p) = Cross::new(&LE) else { return };
    let script = "SECTIONS { . = 0x10000000 + SIZEOF_HEADERS; .init : { KEEP(*(.init)) } .text : { *(.text*) }\n\
                  .fini : { KEEP(*(.fini)) } .rodata : { *(.rodata*) } .eh_frame : { *(.eh_frame) }\n\
                  . = ALIGN(0x10000); .tdata : { *(.tdata*) } .tbss : { *(.tbss*) }\n\
                  .init_array : { *(.init_array*) } .fini_array : { *(.fini_array*) }\n\
                  .got : ALIGN(256) { *(.got .toc) } .data : { *(.data*) } .bss : { *(.bss*) *(COMMON) } }";
    let script = write_fixture(p.t.path("got.lds"), script);
    let object = |name: &str, source: &str| p.small(name, source, &["-fno-pie"]);
    let objects = [
        object(
            "one.c",
            "int two(int); int here = 4; __thread int t = 6;\n\
                         int main(void) { int n = two(here); return n + here + t; }",
        ),
        object("two.c", "extern __thread int t; extern int here; int two(int x) { here++; return x * t++; }"),
    ];
    let image = p.t.path("scripted");
    let args = ["-static", "-nostdlib", "-Wl,-e,entry", &format!("-Wl,-T,{}", script.display())];
    let entry = write_fixture(
        p.t.path("entry.s"),
        // The thread block is zeros below the stack.
        " .abiversion 2\n .globl entry\nentry: lis 2,.TOC.@ha\n addi 2,2,.TOC.@l\n addis 13,1,-1\n bl main\n nop\n \
         li 0,1\n sc\n",
    );
    let inputs = [&entry, &objects[0], &objects[1]].map(PathBuf::as_path);
    assert_eq!(p.link(LE.gcc, &args, &inputs, "scripted"), image);
    let output = Command::new(p.qemu).arg(&image).output().unwrap();
    assert_eq!(output.status.code(), Some(6), "{output:?}");
}

/// A function that needs r2 does not stand in for another file's: that file's
/// calls of it have no `nop`, and its ELFv1 descriptor has another TOC pointer.
#[test]
fn identical_functions_stay_with_their_tocs() {
    each(|p| {
        let file = |n: u32| {
            let source = format!(
                "int atoi(const char *);\n\
                 static __attribute__((noinline)) int help(const char *p) {{ return atoi(p) + 1; }}\n\
                 int own{n} = {n}; int (*pointer{n})(const char *) = help;\n\
                 __attribute__((noinline)) int twice{n}(const char *p) {{ return help(p) * own{n}; }}"
            );
            p.small(&format!("file{n}.c"), &source, &["-fPIE", "-ffunction-sections"])
        };
        let main = "#include <stdio.h>\nextern int (*pointer1)(const char *), (*pointer2)(const char *);\n\
                    int twice1(const char *), twice2(const char *);\n\
                    int main(void) { printf(\"%d %d %d %d\\n\", twice1(\"5\"), twice2(\"5\"), pointer1(\"7\"), pointer2(\"7\")); }";
        let objects = [p.small("main.c", main, &["-fPIE"]), file(1), file(2)];
        for mode in ["-static", "-pie"] {
            let inputs = objects.each_ref().map(PathBuf::as_path);
            let image = p.link(p.target.gcc, &[mode, "-Wl,--icf=all"], &inputs, "folded");
            assert_eq!(p.output(&image), "6 12 8 8\n", "{mode}");
        }
    });
}

/// A function that only branches on a condition to one that uses r2 needs
/// its TOC pointer too.
#[test]
fn a_conditional_branch_needs_the_toc_pointer() {
    conditional_branch(".align 3");
}

/// Copied GOT slots are aligned before a `.toc` that is not.
#[test]
fn unaligned_toc_sections_start_a_toc() {
    conditional_branch("");
}

fn conditional_branch(align: &str) {
    let Some(p) = Cross::new(&LE) else { return };
    let assembly = format!(
        " .abiversion 2
 .section .toc,\"aw\"
 {align}
 .space 40001
 .text
 .globl either
 .type either,@function
either: cmpdi 3,0
 beq other
 li 3,1
 blr
 .size either,.-either
 .section .text.other,\"ax\"
 .type other,@function
other: addis 2,12,(.TOC.-other)@ha
 addi 2,2,(.TOC.-other)@l
 .localentry other,.-other
 ld 3,shared@got(2)
 lwa 3,0(3)
 blr
"
    );
    let source = write_fixture(p.t.path("either.s"), assembly);
    let object = source.with_extension("o");
    Command::new(LE.gcc).arg("-c").input_output(source, &object).checked_as("PPC64 assembler");
    let main = "#include <stdio.h>\nint shared = 77; int either(long);\n\
                int main(void) { printf(\"%d %d\\n\", either(0), either(1)); }";
    for (mode, compile) in [("-static", "-fno-pie"), ("-pie", "-fPIE")] {
        let main = p.small("main.c", main, &[compile]);
        let image = p.link(LE.gcc, &[mode], &[&main, &object], "conditional");
        assert_eq!(p.output(&image), "77 1\n", "{mode}");
    }
}

/// GNU ld's own script puts `.toc` into `.got`. Thread-local data that
/// overlaps `.got` on paper is not what the TOC pointers have to reach.
#[test]
fn thread_local_data_is_no_toc() {
    each(|p| {
        let ld = p.target.gcc.replace("gcc", "ld");
        let output = Command::new(ld).arg("--verbose").output().expect("run GNU ld");
        let text = String::from_utf8(output.stdout).unwrap();
        let rule = "==================================================\n";
        let script = write_fixture(p.t.path("default.ld"), text.split(rule).nth(1).expect("GNU ld's script"));
        let main = "#include <stdio.h>\n__thread char big[50000]; int other(void);\n\
                    int main(void) { big[49999] = 1; printf(\"%d %d\\n\", big[49999], other()); }";
        let other = "__thread char more[20000]; int value = 2;\n\
                     int other(void) { more[19999] = value; return more[19999] + value; }";
        let objects = [("main.c", main, "medium"), ("other.c", other, "small")].map(|(name, source, model)| {
            let source = write_fixture(p.t.path(name), source);
            let object = source.with_extension("o");
            Command::new(p.target.gcc)
                .args(["-O1", "-fno-pie", "-c", &format!("-mcmodel={model}")])
                .input_output(source, &object)
                .checked_as("PPC64 compiler");
            object
        });
        let inputs = objects.each_ref().map(PathBuf::as_path);
        let script = format!("-Wl,-T,{}", script.display());
        let image = p.link(p.target.gcc, &["-no-pie", &script], &inputs, "scripted");
        assert_eq!(p.output(&image), "1 4\n");
    });
}
