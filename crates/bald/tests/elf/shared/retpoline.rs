use super::*;
use bald_test_support_cross_tools::i386;
use bald_test_support_lld::{Flavor, reference_lld, reference_lld_path};

const CALLS: &str = ".text\n.globl call_all\n.type call_all, @function\ncall_all:\n \
    call lib_a@PLT\n call lib_b@PLT\n call lib_c@PLT\n ret\n";
const CALLEES: &str = ".text\n.globl lib_a, lib_b, lib_c\n.type lib_a, @function\n\
    .type lib_b, @function\n.type lib_c, @function\nlib_a:\nlib_b:\nlib_c:\n ret\n";
/// Both linkers put `.plt` and `.got.plt` (and `.got.plt[0]`'s `.dynamic`)
/// at the same addresses, so their bytes compare directly.
const PINNED: &str = "SECTIONS {\n . = 0x1000;\n .interp : { *(.interp) }\n \
    .hash : { *(.hash) }\n .gnu.hash : { *(.gnu.hash) }\n .dynsym : { *(.dynsym) }\n \
    .dynstr : { *(.dynstr) }\n .rela.dyn : { *(.rela.dyn) }\n .rela.plt : { *(.rela.plt) }\n \
    .rel.dyn : { *(.rel.dyn) }\n .rel.plt : { *(.rel.plt) }\n . = 0x10000;\n \
    .plt : { *(.plt) }\n .text : { *(.text) }\n . = 0x30000;\n .got.plt : { *(.got.plt) }\n \
    .dynamic : { *(.dynamic) }\n .got : { *(.got) }\n}\n";

fn section_bytes(image: &Path, name: &str) -> Option<Vec<u8>> {
    let table = readelf_ok(&["-SW"], image);
    let row = table.lines().find(|line| line.contains(&format!(" {name} ")))?;
    let cols: Vec<&str> = row.split_once(']')?.1.split_whitespace().collect();
    let hex = |at: usize| usize::from_str_radix(cols[at], 16).unwrap();
    let file = std::fs::read(image).unwrap();
    Some(file[hex(3)..hex(3) + hex(4)].to_vec())
}

fn disassemble(image: &Path, section: &str) -> String {
    let out = checked(Command::new("objdump").args(["-d", "-j", section]).arg(image));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// x86-64's lazy and `-z now` forms and i386's PIC and absolute ones are
/// the reference ld.lld's byte for byte, `.got.plt`'s lazy slots included.
#[test]
fn retpoline_plts_match_lld() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let script = t.write("pinned.lds", PINNED);
    for bits in ["64", "32"] {
        let flag = format!("-m{bits}");
        let calls = t.obj(&format!("calls{bits}.s"), CALLS, &[&flag]);
        let callees = t.obj(&format!("callees{bits}.s"), CALLEES, &[&flag]);
        let library = t.path(&format!("libcallees{bits}.so"));
        let emulation = if bits == "32" { "elf_i386" } else { "elf_x86_64" };
        checked(
            reference_lld(Flavor::LdLld)
                .args(["-m", emulation, "-shared", "-soname", "libcallees.so", "-o"])
                .args([&library, &callees]),
        );
        for (kind, now) in [
            ("-shared", false),
            ("-shared", true),
            ("-pie", false),
            ("-pie", true),
            ("-no-pie", false),
            ("-no-pie", true),
        ] {
            let mut images = Vec::new();
            for linker in [bald_bfd_executable(), reference_lld_path(Flavor::LdLld)] {
                let image = t.path(&format!("out{bits}{kind}{now}{}", images.len()));
                let mut command = Command::new(linker);
                command.args(["-m", emulation, kind, "-z", "retpolineplt", "-e", "call_all"]);
                if now {
                    command.args(["-z", "now"]);
                }
                checked(command.arg("-T").arg(&script).output_file(&image).arg(&calls).arg(&library));
                images.push(image);
            }
            for section in [".plt", ".got.plt"] {
                let [bald, lld] = [&images[0], &images[1]].map(|image| section_bytes(image, section));
                assert!(bald.is_some(), "{bits} {kind} now={now}: no {section}");
                assert_eq!(bald, lld, "{bits} {kind} now={now}: {section}");
            }
            // lld's lazy header, or its `-z now` thunk, then three entries.
            let plt = section_bytes(&images[0], ".plt").unwrap();
            let size = if bits == "64" && now { 32 + 3 * 16 } else { 48 + 3 * 32 };
            assert_eq!(plt.len(), size, "{bits} {kind} now={now}");
        }
    }
}

/// lld refuses a forced IBT mark over a retpoline PLT; `-z mark-plt` would
/// have glibc rewrite the entries into indirect branches.
#[test]
fn retpolineplt_refuses_forced_ibt_and_mark_plt() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("start.s", ".globl _start\n_start:\n ret\n");
    // Each driver rejects only conflicts between options it implements.
    for (flavor, other) in [("ld.lld", "force-ibt"), ("ld.bfd", "ibt"), ("ld.bfd", "mark-plt")] {
        for (first, second) in [(other, "retpolineplt"), ("retpolineplt", other)] {
            let args = ["-flavor", flavor, "-z", first, "-z", second];
            let (_, out) = t.link(&args);
            assert!(!out.status.success(), "{args:?}");
            let stderr = String::from_utf8_lossy(&out.stderr);
            let message = format!("-z {other} may not be used with -z retpolineplt");
            assert!(stderr.contains(&message), "{args:?}: {stderr}");
        }
    }
    // `-z ibtplt` alone yields to it, as lld's IBT PLT does.
    t.link_ok(&["-z", "ibtplt", "-z", "retpolineplt"]);
}

/// An i386 PIC image that takes the address of one IFUNC and only calls
/// another reached the second with a plain `jmp *slot(%ebx)`. In lld's output
/// no `.iplt` stub jumps through memory.
#[test]
fn i386_iplt_stubs_all_use_retpolines_beside_an_address_taken_one() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let source = ".globl called, taken, f\n.hidden called, taken\n\
        .type called, @gnu_indirect_function\n.type taken, @gnu_indirect_function\n\
        impl: ret\ncalled: taken: lea impl@GOTOFF(%ebx), %eax\n ret\n\
        f: call called@PLT\n lea taken@GOTOFF(%ebx), %eax\n ret\n";
    let object = t.obj("ifuncs.s", source, &["-m32"]);
    for kind in ["-shared", "-pie"] {
        let image = t.path(&format!("ifuncs{kind}"));
        checked(
            Command::new(bald_bfd_executable())
                .args(["-flavor", "ld.lld", "-m", "elf_i386", kind, "-z", "retpolineplt", "-e", "f", "-o"])
                .args([&image, &object]),
        );
        let code = disassemble(&image, ".iplt");
        assert!(code.contains("pause") && code.contains("ret"), "{kind}: {code}");
        assert!(!code.lines().any(|line| line.contains("jmp") && line.contains('*')), "{kind}: {code}");
    }
}

const LIBRARY: &str = "int lib_a(int x) { return x + 1; }\nint lib_b(int x) { return x * 2; }\n";
const PROGRAM: &str = r#"
#include <dlfcn.h>
#include <stdio.h>
extern int lib_a(int), lib_b(int);
static int impl(int x) { return x + 100; }
static void *resolve(void) { return (void *)impl; }
int ifn(int) __attribute__((ifunc("resolve")));
int (*volatile through)(int) = ifn;
int main(int argc, char **argv) {
    int sum = lib_a(1) + lib_b(2) + ifn(3) + through(4);
    if (argc > 1) {
        void *plugin = dlopen(argv[1], RTLD_LAZY);
        int (*entry)(int) = plugin ? (int (*)(int))dlsym(plugin, "plugin") : 0;
        sum += entry ? entry(5) : -1000;
    }
    printf("%d\n", sum);
    return 0;
}
"#;
const PLUGIN: &str = r#"
extern int lib_a(int), lib_b(int);
static int impl(int x) { return x + 1000; }
static void *resolve(void) { return (void *)impl; }
int ifn(int) __attribute__((ifunc("resolve")));
int plugin(int x) { return lib_a(x) + lib_b(x) + ifn(x); }
"#;

/// Lazy binding goes through the retpoline PLT's resolver path, `-z now`
/// through its thunk, and IFUNCs through the `.iplt` thunk, in programs, a
/// dlopen'd library and a static executable, with IBT-marked inputs too:
/// the retpoline PLT outranks the IBT one, as in lld.
#[test]
fn retpoline_plts_bind_lazily_and_run() {
    let Some(t) = TestDir::x86_64() else { return };
    let dir = t.dir.path().to_str().unwrap().to_owned();
    let source = |name: &str, text: &str| t.write(name, text);
    let (library, program, plugin) = (source("lib.c", LIBRARY), source("main.c", PROGRAM), source("plugin.c", PLUGIN));
    let rpath = format!("-Wl,-rpath,{dir}");
    for cet in ["-fcf-protection=none", "-fcf-protection=full"] {
        checked(
            driver_output(&t, "cc", &[cet, "-shared", "-fPIC", "-Wl,-z,retpolineplt"], &t.path("libretpoline.so"))
                .arg(&library),
        );
        let plugin_so = t.path("plugin.so");
        checked(
            driver_output(&t, "cc", &[cet, "-shared", "-fPIC", "-Wl,-z,retpolineplt"], &plugin_so).arg(&plugin).args([
                "-L",
                &dir,
                "-lretpoline",
                &rpath,
            ]),
        );
        let plt = disassemble(&plugin_so, ".plt");
        assert!(plt.contains("lfence") && !plt.contains("endbr64"), "{plt}");
        for (pie, bind) in
            [("-pie", "-Wl,-z,lazy"), ("-pie", "-Wl,-z,now"), ("-no-pie", "-Wl,-z,lazy"), ("-no-pie", "-Wl,-z,now")]
        {
            let exe = t.path("main");
            checked(driver_output(&t, "cc", &[cet, pie, bind, "-Wl,-z,retpolineplt"], &exe).arg(&program).args([
                "-L",
                &dir,
                "-lretpoline",
                "-ldl",
                &rpath,
            ]));
            let out = checked(Command::new(&exe).arg(&plugin_so));
            // 2 + 4 + 103 + 104, then the plugin's 6 + 10 + 1005.
            assert_eq!(String::from_utf8_lossy(&out.stdout), "1234\n", "{cet} {pie} {bind}");
            let plt = disassemble(&exe, ".plt");
            assert!(plt.contains("lfence") && !plt.contains("endbr64"), "{plt}");
            let iplt = disassemble(&exe, ".iplt");
            let indirect = iplt.lines().any(|line| line.contains("jmp    *"));
            assert!(iplt.contains("lfence") && !indirect, "{iplt}");
        }
    }
    if glibc_static_available() {
        let exe = t.path("static");
        checked(driver_output(&t, "cc", &["-static", "-Wl,-z,retpolineplt"], &exe).arg(&program).arg(&library));
        // glibc's own IFUNCs (memcpy, strlen, ...) go through `.iplt` too.
        assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "213\n");
        assert!(disassemble(&exe, ".iplt").contains("lfence"));
    }
}

const FREESTANDING: &str = r#"
struct rel { unsigned long offset, info; };
extern const struct rel __rel_iplt_start[], __rel_iplt_end[];
static int seven(void) { return 7; }
static int (*resolve(void))(void) { return seven; }
int pick(void) __attribute__((ifunc("resolve")));
int (*volatile through)(void) = pick;
void _start(void) {
    for (const struct rel *r = __rel_iplt_start; r < __rel_iplt_end; r++) {
        unsigned long *slot = (unsigned long *)r->offset;
        *slot = ((unsigned long (*)(void))*slot)();
    }
    __asm__ volatile("int $0x80" ::"a"(1), "b"(pick() * 10 + through()));
    __builtin_unreachable();
}
"#;

/// An i386 static executable (there is no 32-bit libc to run a dynamic one)
/// reaches its IFUNC through the `.iplt` retpoline thunk, which hands the
/// target back in %eax with the caller's %eax restored.
#[test]
fn i386_iplt_stubs_run_through_the_retpoline_thunk() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let flags = ["-m32", "-ffreestanding", "-fno-pic", "-fno-stack-protector", "-O1"];
    let src = t.write("free.c", FREESTANDING);
    let object = t.path("free.o");
    let compiled = Command::new("cc").args(flags).arg("-c").output_file(&object).arg(&src).output();
    bald_test_support_host_tools::skip_unless!(
        compiled.is_ok_and(|out| out.status.success()),
        "skipping: cc cannot build i386 objects"
    );
    t.objects.push(object);
    let exe = t.link_ok(&["-m", "elf_i386", "-static", "-z", "retpolineplt"]);
    assert!(disassemble(&exe, ".iplt").contains("lfence"));
    match run_status(&exe) {
        Some(code) => assert_eq!(code, 77),
        None => eprintln!("skipping: the run: the host does not execute i386 binaries"),
    }
}

/// The exit code of `exe`, or `None` when the host cannot execute it.
fn run_status(exe: &Path) -> Option<i32> {
    match i386::run(exe) {
        Err(error) if error.raw_os_error() == Some(8) && std::env::var_os("BALD_TEST_I386_RUNNER").is_none() => None,
        result => {
            Some(result.expect("run i386 retpoline image").status.code().expect("i386 image terminated by signal"))
        }
    }
}
