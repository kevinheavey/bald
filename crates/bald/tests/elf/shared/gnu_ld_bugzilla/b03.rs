//! Batch b03: GNU ld PRs 858-2112.

use super::*;

/// `compiler <args> -o <out>` linking through Bald inside the temp dir; the
/// link must succeed.
fn b03_driver_link(t: &TestDir, compiler: &str, args: &[&str], name: &str) -> PathBuf {
    let out = t.path(name);
    let result = driver(t, compiler).args(args).arg("-o").arg(&out).output().unwrap();
    assert_success(&result);
    out
}

/// `(VMA, LMA, size)` of output section `name`, from `objdump -h`.
#[track_caller]
fn b03_section(file: &Path, name: &str) -> (u64, u64, u64) {
    let headers = objdump(&["-h"], file);
    let line = headers
        .lines()
        .find(|line| line.split_whitespace().nth(1) == Some(name))
        .unwrap_or_else(|| panic!("no {name} in\n{headers}"));
    let fields: Vec<_> = line.split_whitespace().collect();
    let hex = |field: &str| u64::from_str_radix(field, 16).unwrap();
    (hex(fields[3]), hex(fields[4]), hex(fields[2]))
}

/// PR ld/878: `-pie` stopped providing `__init_array_start` and friends
/// (they were only defined for non-shared links), so glibc's start-up code
/// failed to link.
/// Checks that a PIE iterating the arrays through the hidden bounds links,
/// runs its constructors and sees consistent array sizes.
#[test]
fn pr_878_pie_provides_init_array_bounds() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = r#"#include <stdio.h>
typedef void (*fn)(void);
#define H __attribute__((visibility("hidden")))
extern fn __init_array_start[] H, __init_array_end[] H;
extern fn __fini_array_start[] H, __fini_array_end[] H;
extern fn __preinit_array_start[] H, __preinit_array_end[] H;
static int hits;
static void a(void) { hits++; }
static void b(void) { hits++; }
__attribute__((section(".init_array"), used)) static fn ia = a;
__attribute__((section(".init_array"), used)) static fn ib = b;
__attribute__((section(".fini_array"), used)) static fn fa = a;
int main(void) {
  printf("%d %d %d %d\n", hits, (int)(__init_array_end - __init_array_start),
         (int)(__fini_array_end - __fini_array_start),
         (int)(__preinit_array_end - __preinit_array_start));
  return 0;
}
"#;
    let object = cc(&t, "gcc", &["-fpie", "-O1"], "m.c", source);
    let exe = b03_driver_link(&t, "gcc", &["-pie", object.to_str().unwrap()], "m");
    let out = run(&exe);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(out.status.success(), "{stdout}{}", String::from_utf8_lossy(&out.stderr));
    let counts: Vec<i64> = stdout.split_whitespace().map(|n| n.parse().unwrap()).collect();
    assert_eq!(counts.len(), 4, "{stdout}");
    assert_eq!(counts[0], 2, "both constructors must run: {stdout}");
    assert!(counts[1] >= 2, "init array must hold both entries: {stdout}");
    assert!(counts[2] >= 1, "fini array must hold its entry: {stdout}");
    assert_eq!(counts[3], 0, "no preinit entries: {stdout}");
}

/// PR ld/882: a version script's `local:` patterns were ignored for
/// executables, so `bar`/`bar_d` defined in both the executable and a DSO
/// stayed exported and preempted the DSO's own definitions.
/// Checks that the DSO's `foo` then calls its own `bar`, reading its own
/// `bar_d`.
#[test]
fn pr_882_version_script_hides_executable_symbols() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let lib_src = "#include <stdio.h>\nint bar_d = -1;\nvoid bar(void) { printf(\"DSO: bar_d: %d\\n\", bar_d); }\n\
                   void foo(void) { bar(); }\n";
    let main_src = "#include <stdio.h>\nint bar_d = 0;\nextern void foo(void);\n\
                    void bar(void) { printf(\"main: bar_d: %d\\n\", bar_d); }\n\
                    int main(void) { bar(); foo(); bar(); return 0; }\n";
    let lib_obj = cc(&t, "gcc", &["-fPIC"], "foo.c", lib_src);
    let main_obj = cc(&t, "gcc", &[], "main.c", main_src);
    write(&t, "main.v", "{\n  local: bar*;\n};\n");
    b03_driver_link(&t, "gcc", &["-shared", lib_obj.to_str().unwrap()], "libfoo.so");
    let args = [main_obj.to_str().unwrap(), "libfoo.so", "-Wl,--version-script,main.v"];
    let exe = b03_driver_link(&t, "gcc", &args, "foo");
    let out = run_with_library_path(&exe, t.dir.path());
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{stdout}{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(stdout, "main: bar_d: 0\nDSO: bar_d: -1\nmain: bar_d: 0\n");
    let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &exe);
    assert!(!dynsyms.lines().any(|line| matches!(line.split_whitespace().nth(7), Some("bar" | "bar_d"))), "{dynsyms}");
}

/// PR ld/948: an output section with `AT()` whose only content is an
/// `. = ALIGN(16)` (no input sections) got LMA == VMA instead of its `AT()`
/// load address.
/// Checks that `.rodata` and the following `.bss` keep their `AT()` LMAs.
#[test]
fn pr_948_at_lma_kept_for_section_without_input() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = ".text\n.globl _start\n_start: ret\n.data\n.long 1234\n.bss\n.long 0\n";
    let object = gas(&t, "as", &["--64"], "a.s", source);
    write(
        &t,
        "script.ld",
        "MEMORY\n{\n  code : ORIGIN = 0x20000000, LENGTH = 0x1000\n  data : ORIGIN = 0x40000000, LENGTH = 0x1000\n}\n\
         SECTIONS\n{\n\
         .text : AT(0) { *(.text) } >code\n\
         .data : AT((LOADADDR(.text) + SIZEOF(.text) + 0x1000 - 1) & ~(0x1000 - 1)) { *(.data) } >data\n\
         .rodata : AT(LOADADDR(.data) + SIZEOF(.data)) { *(.rodata) . = ALIGN(16); edata = .; } >data\n\
         .bss : AT(LOADADDR(.rodata) + SIZEOF(.rodata)) { *(.bss) *(COMMON) . = ALIGN(4); end = .; } >data\n}\n",
    );
    let out = t.path("a.out");
    assert_success(&ld(&["-T", t.path("script.ld").to_str().unwrap()], &[&object], &out));
    let (data_vma, data_lma, data_size) = b03_section(&out, ".data");
    assert_eq!((data_vma, data_lma, data_size), (0x4000_0000, 0x1000, 4));
    let (rodata_vma, rodata_lma, rodata_size) = b03_section(&out, ".rodata");
    assert_eq!((rodata_vma, rodata_size), (0x4000_0004, 0xc));
    assert_eq!(rodata_lma, 0x1004, ".rodata must keep its AT() LMA");
    let (bss_vma, bss_lma, _) = b03_section(&out, ".bss");
    assert_eq!((bss_vma, bss_lma), (0x4000_0010, 0x1010));
}

/// PR ld/975: `-pie -z nocombreloc` produced `DT_TEXTREL` (and
/// `R_X86_64_NONE` entries in `.rela.text`) for PIC code.
/// Checks the PIE runs and has no text relocations or NONE relocations.
#[test]
fn pr_975_pie_nocombreloc_has_no_textrel() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = "#include <stdio.h>\nconst int bar = 20;\nvoid foo(void) { printf(\"hello: %d\\n\", bar); }\n\
                  int main(void) { foo(); return 0; }\n";
    let object = cc(&t, "gcc", &["-fPIC"], "y.c", source);
    let exe = b03_driver_link(&t, "gcc", &["-pie", object.to_str().unwrap(), "-Wl,-z,nocombreloc"], "y");
    let out = run(&exe);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "hello: 20\n");
    let dynamic = readelf_ok(&["-dW"], &exe);
    assert!(!dynamic.contains("TEXTREL"), "{dynamic}");
    let relocs = readelf_ok(&["-rW"], &exe);
    assert!(!relocs.contains("R_X86_64_NONE"), "{relocs}");
    assert!(!relocs.contains(".rela.text"), "{relocs}");
}

/// PR ld/996: ld kept one file descriptor open per input object, so linking
/// many objects under a low `ulimit -n` failed.
/// Checks that 200 objects link with a 16-descriptor limit.
#[test]
fn pr_996_many_objects_link_under_low_fd_limit() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let start = gas(&t, "as", &["--64"], "start.s", ".globl _start\n_start: ret\n");
    let data = gas(&t, "as", &["--64"], "d.s", ".data\n.long 1\n");
    let mut inputs = vec![start.to_str().unwrap().to_owned()];
    for i in 0..200 {
        let copy = t.path(&format!("d{i}.o"));
        std::fs::copy(&data, &copy).unwrap();
        inputs.push(copy.to_str().unwrap().to_owned());
    }
    let out = t.path("out");
    let result = Command::new("sh")
        .arg("-c")
        .arg("ulimit -n 16 && exec \"$0\" \"$@\"")
        .arg(bald_bfd_executable())
        .arg("--no-fork")
        .args(&inputs)
        .arg("-o")
        .arg(&out)
        .output()
        .unwrap();
    assert_success(&result);
    let (_, _, size) = b03_section(&out, ".data");
    assert_eq!(size, 200 * 4);
}

/// PR ld/1042: with a vDSO-style script that sends `.dynamic` to `:text
/// :dynamic` and has no place for the linker-made (empty) ppc32 `.plt`, ld
/// put the orphan in PT_DYNAMIC ahead of `.dynamic` and failed ("The first
/// section in the PT_DYNAMIC segment is not the .dynamic section").
/// Checks the link succeeds and PT_DYNAMIC covers exactly `.dynamic`.
#[test]
fn pr_1042_ppc32_script_pt_dynamic_starts_with_dynamic() {
    if !have(&["powerpc-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "powerpc-linux-gnu-as",
        &["-a32"],
        "a.s",
        "\t.text\n\t.globl f\n\t.type f,@function\nf:\tblr\n\t.size f, .-f\n",
    );
    write(
        &t,
        "v.lds",
        "SECTIONS\n{\n  . = 0x100000 + SIZEOF_HEADERS;\n  .hash : { *(.hash) } :text\n\
         .dynsym : { *(.dynsym) }\n  .dynstr : { *(.dynstr) }\n  .text : { *(.text) }\n\
         .got ALIGN(4) : { *(.got.plt) *(.got) }\n  .dynamic : { *(.dynamic) } :text :dynamic\n\
         _end = .;\n  /DISCARD/ : { *(.data .bss) }\n}\n\
         PHDRS\n{\n  text PT_LOAD FILEHDR PHDRS FLAGS(5);\n  dynamic PT_DYNAMIC FLAGS(4);\n}\n",
    );
    let out = t.path("vdso32.so");
    let script = t.path("v.lds");
    let args = ["-shared", "-m", "elf32ppclinux", "-s", "-soname=linux-vdso32.so.1", "-T", script.to_str().unwrap()];
    assert_success(&ld(&args, &[&object], &out));
    let (dynamic_vma, _, dynamic_size) = b03_section(&out, ".dynamic");
    let headers = readelf_ok(&["-lW"], &out);
    let pt_dynamic: Vec<_> = headers
        .lines()
        .find(|line| line.trim_start().starts_with("DYNAMIC"))
        .unwrap_or_else(|| panic!("no PT_DYNAMIC\n{headers}"))
        .split_whitespace()
        .map(|field| u64::from_str_radix(field.trim_start_matches("0x"), 16).unwrap_or(0))
        .collect();
    assert_eq!(pt_dynamic[2], dynamic_vma, "PT_DYNAMIC must start at .dynamic\n{headers}");
    assert_eq!(pt_dynamic[5], dynamic_size, "PT_DYNAMIC must cover only .dynamic\n{headers}");
}

/// PR ld/1066: `--export-dynamic` did nothing in a link without shared
/// libraries, so a static binary could not carry a dynamic symbol table for
/// `dlopen`ed modules; `--export-dynamic --no-dynamic-linker` is the fix.
/// Checks the output has `.dynsym` exporting the globals, `PT_DYNAMIC` and
/// no `PT_INTERP`, with and without `-static`.
#[test]
fn pr_1066_export_dynamic_without_shared_inputs() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = ".globl _start\n.type _start,@function\n_start: ret\n\
                  .globl exported\n.type exported,@function\nexported: ret\n.data\n.globl var\nvar: .long 1\n";
    let object = gas(&t, "as", &["--64"], "a.s", source);
    for (name, extra) in [("plain", &[][..]), ("static", &["-static"][..])] {
        let out = t.path(name);
        let mut args = extra.to_vec();
        args.extend(["--export-dynamic", "--no-dynamic-linker"]);
        assert_success(&ld(&args, &[&object], &out));
        let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &out);
        for symbol in ["exported", "var", "_start"] {
            assert!(
                dynsyms.lines().any(|line| line.split_whitespace().nth(7) == Some(symbol)),
                "{name}: {symbol} not exported\n{dynsyms}"
            );
        }
        let headers = readelf_ok(&["-lW"], &out);
        assert!(headers.contains("DYNAMIC"), "{name}\n{headers}");
        assert!(!headers.contains("INTERP"), "{name}\n{headers}");
    }
}

/// PR ld/1147: ld crashed linking an ARM program with a data blob made by
/// `objcopy -I binary -O elf32-littlearm` (no ARM section data, no mapping
/// symbols).
/// Checks the link succeeds and the program prints the blob under qemu.
#[test]
fn pr_1147_arm_objcopy_binary_blob_links() {
    if !have(&["arm-linux-gnueabihf-as", "arm-linux-gnueabihf-objcopy", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    std::fs::write(t.path("data"), "data\n").unwrap();
    checked(
        Command::new("arm-linux-gnueabihf-objcopy")
            .args(["-Ibinary", "-Oelf32-littlearm", "data", "data.o"])
            .current_dir(t.dir.path()),
    );
    let program = "\t.syntax unified\n\t.arm\n\t.text\n\t.globl _start\n_start:\n\tmov r0, #1\n\
                   \tldr r1, =_binary_data_start\n\tldr r2, =_binary_data_size\n\tmov r7, #4\n\tsvc #0\n\
                   \tmov r0, #0\n\tmov r7, #1\n\tsvc #0\n";
    let object = gas(&t, "arm-linux-gnueabihf-as", &[], "p.s", program);
    let exe = t.path("prog");
    assert_success(&ld(&["-m", "armelf_linux_eabi"], &[&object, &t.path("data.o")], &exe));
    let out = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "data\n");
}

/// PR ld/1157: `ld -shared` refused `-Bstatic` ("-static and -shared may not
/// be used together"), so a shared library could not pull a static archive
/// in instead of its `.so` sibling.
/// Checks `-shared -Bstatic -lLogger` and `-shared -static -lLogger` take the
/// archive (no DT_NEEDED, `logger` defined) and `-Bdynamic` takes the `.so`.
#[test]
fn pr_1157_shared_with_bstatic_uses_archive() {
    if !elf_x86_64_host() || !have(&["ar"]) {
        return;
    }
    let t = TestDir::new();
    let logger = cc(&t, "gcc", &["-fPIC"], "l.c", "int logger(void) { return 42; }\n");
    let mylib = cc(&t, "gcc", &["-fPIC"], "m.c", "extern int logger(void);\nint mylib(void) { return logger(); }\n");
    std::fs::create_dir(t.path("lib")).unwrap();
    checked(Command::new("ar").arg("rc").arg(t.path("lib/libLogger.a")).arg(&logger));
    assert_success(&ld(&["-shared"], &[&logger], &t.path("lib/libLogger.so")));
    let search = format!("-L{}", t.path("lib").display());
    let cases = [("bstatic.so", &["-Bstatic", "-lLogger", "-Bdynamic"][..]), ("static.so", &["-static", "-lLogger"])];
    for (name, flags) in cases {
        let out = t.path(name);
        let mut args = vec!["-shared", search.as_str(), mylib.to_str().unwrap()];
        args.extend(flags);
        assert_success(&ld(&args, &[], &out));
        let dynamic = readelf_ok(&["-dW"], &out);
        assert!(!dynamic.contains("libLogger"), "{name}\n{dynamic}");
        let symbols = nm(&[], &out);
        assert!(symbols.lines().any(|line| line.ends_with(" T logger")), "{name}\n{symbols}");
    }
    let out = t.path("dynamic.so");
    assert_success(&ld(&["-shared", search.as_str(), mylib.to_str().unwrap(), "-Bdynamic", "-lLogger"], &[], &out));
    let dynamic = readelf_ok(&["-dW"], &out);
    assert!(dynamic.contains("[libLogger.so]"), "{dynamic}");
}

/// PR ld/1208: a hidden undefined symbol (`foo@GOTOFF` on i386, a direct
/// PC-relative reference on x86-64) that only a shared library defines made
/// ld hit an internal error / write a bad output.
/// Checks the link is refused with the "hidden symbol isn't defined"
/// diagnostic, on both i386 and x86-64.
#[test]
fn pr_1208_hidden_undefined_defined_only_in_dso_is_refused() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let cases =
        [("elf_i386", "--32", "x: leal foo@GOTOFF(%ebx), %eax\n"), ("elf_x86_64", "--64", "x: leaq foo(%rip), %rax\n")];
    for (emulation, flag, code) in cases {
        let lib_obj = gas(&t, "as", &[flag], &format!("f-{emulation}.s"), ".data\n.globl foo\nfoo: .long 1\n");
        let lib = t.path(&format!("libfoo-{emulation}.so"));
        assert_success(&ld(&["-m", emulation, "-shared"], &[&lib_obj], &lib));
        let source = format!(".text\n.globl x\n{code}ret\n.hidden foo\n");
        let object = gas(&t, "as", &[flag], &format!("x-{emulation}.s"), &source);
        let result = ld(&["-m", emulation, "-e", "x"], &[&object, &lib], &t.path(&format!("y-{emulation}")));
        let stderr = rejected(&result);
        assert!(stderr.contains("hidden symbol") && stderr.contains("foo"), "{emulation}: {stderr}");
    }
}

/// PR ld/1301: `ld -u foo -r` segfaulted when `foo` was a thread-local
/// definition (the TLS check dereferenced a missing BFD).
/// Checks `-ufoo` with a TLS `foo` from an object and from an archive works
/// for `-r` and `-shared`, keeping `foo` a global TLS symbol.
#[test]
fn pr_1301_undefined_option_naming_tls_symbol() {
    if !elf_x86_64_host() || !have(&["ar"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "gcc", &["-fPIC"], "x.c", "__thread int foo;\n");
    let archive = t.path("libx.a");
    checked(Command::new("ar").arg("rc").arg(&archive).arg(&object));
    for (name, input) in [("obj", &object), ("ar", &archive)] {
        let relocatable = t.path(&format!("foo-{name}.o"));
        assert_success(&ld(&["-ufoo", "-r"], &[input], &relocatable));
        let symbols = readelf_ok(&["-sW"], &relocatable);
        assert!(
            symbols.lines().any(|line| line.ends_with(" foo") && line.contains("TLS") && line.contains("GLOBAL")),
            "{name}\n{symbols}"
        );
        let shared = t.path(&format!("libfoo-{name}.so"));
        assert_success(&ld(&["-ufoo", "-shared"], &[input], &shared));
        let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &shared);
        assert!(dynsyms.lines().any(|line| line.ends_with(" foo") && line.contains("TLS")), "{name}\n{dynsyms}");
    }
}

/// PR ld/1396: after `ld -r` merged an object with a *static* `foo` in a
/// NOCROSSREFS section and one calling a global `foo`, the final link
/// resolved the call to the local symbol and reported a "prohibited cross
/// reference".
/// Checks both input orders link cleanly and `func` calls the global `foo`.
#[test]
fn pr_1396_nocrossrefs_ignores_local_symbol_after_relocatable_link() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O0", "-fno-pie", "-fplt"];
    let cross1 = cc(&t, "gcc", &flags, "cross1.c", "extern int foo();\nint func() { return foo(); }\n");
    let cross2 = cc(&t, "gcc", &flags, "cross2.c", "int foo() { return 1; }\n");
    let cross4 = cc(
        &t,
        "gcc",
        &flags,
        "cross4.c",
        "__attribute__ ((section (\".nocrossrefs\"))) static void foo() {}\nvoid (*dummy) () = foo;\n",
    );
    write(
        &t,
        "cross3.t",
        "NOCROSSREFS(.nocrossrefs .text)\nSECTIONS\n{\n  .text : { *(.text) *(.text.*) }\n\
         .nocrossrefs : { *(.nocrossrefs) }\n  .data : { *(.data) *(.data.*) }\n\
         .bss : { *(.bss) *(COMMON) }\n  /DISCARD/ : { *(*) }\n}\n",
    );
    let script = t.path("cross3.t");
    for (name, order) in [("a", [&cross1, &cross4]), ("b", [&cross4, &cross1])] {
        let partial = t.path(&format!("partial-{name}.o"));
        assert_success(&ld(&["-r"], &[order[0], order[1]], &partial));
        let out = t.path(&format!("cross3-{name}"));
        let args = ["-T", script.to_str().unwrap(), "--no-error-rwx-segments"];
        let result = ld(&args, &[&partial, &cross2], &out);
        let stderr = assert_success(&result);
        assert!(!stderr.contains("prohibited cross reference"), "{name}: {stderr}");
        let symbols = nm(&[], &out);
        let global_foo = symbols
            .lines()
            .find(|line| line.ends_with(" T foo"))
            .map(|line| u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap())
            .unwrap_or_else(|| panic!("{name}: no global foo\n{symbols}"));
        let disassembly = objdump(&["-d"], &out);
        let func = disassembly.split("<func>:").nth(1).unwrap_or_else(|| panic!("{disassembly}"));
        let call = func.lines().find(|line| line.contains("call")).unwrap_or_else(|| panic!("{func}"));
        assert!(call.contains(&format!("{global_foo:x} <foo>")), "{name}: {call}\n{symbols}");
    }
}

/// PR ld/1540: an executable referencing both `foo@VER_1` and plain `foo`
/// from a DSO whose `foo@@VER_1` and `foo@VER_0` come from local aliases hit
/// an internal error in `elf_i386_copy_indirect_symbol`.
/// Checks the link succeeds on i386 and x86-64 and both data words get a
/// dynamic relocation against `foo@VER_1`.
#[test]
fn pr_1540_versioned_reference_and_plain_reference_to_dso_symbol() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    write(&t, "vers3.ver", "VER_0 {\n  global: foo;\n  local: old*; new*;\n};\nVER_1 {\n} VER_0;\n");
    let vers1 = " .data\n .symver my_foo, foo@VER_1\n .dc.a my_foo\n";
    let vers2 = " .data\n .dc.a foo\n";
    let vers3 = " .data\n .global old_foo\n .global new_foo\n .symver old_foo, foo@VER_0\n\
                 .symver new_foo, foo@@VER_1\nnew_foo:\n .dc.a new_foo\n .size new_foo, . - new_foo\n\
                 old_foo:\n .dc.a old_foo\n .size old_foo, . - old_foo\n";
    let version_script = t.path("vers3.ver");
    for (emulation, flag, reloc) in [("elf_i386", "--32", "R_386_32"), ("elf_x86_64", "--64", "R_X86_64_64")] {
        let o1 = gas(&t, "as", &[flag], &format!("vers1-{emulation}.s"), vers1);
        let o2 = gas(&t, "as", &[flag], &format!("vers2-{emulation}.s"), vers2);
        let o3 = gas(&t, "as", &[flag], &format!("vers3-{emulation}.s"), vers3);
        let lib = t.path(&format!("vers3-{emulation}.so"));
        let lib_args = ["-m", emulation, "-shared", "--version-script", version_script.to_str().unwrap()];
        assert_success(&ld(&lib_args, &[&o3], &lib));
        let exe = t.path(&format!("vers-{emulation}"));
        assert_success(&ld(&["-m", emulation], &[&o1, &o2, &lib], &exe));
        let relocs = readelf_ok(&["-rW"], &exe);
        let foo_relocs = relocs.lines().filter(|line| line.contains(reloc) && line.contains("foo@VER_1")).count();
        assert_eq!(foo_relocs, 2, "{emulation}\n{relocs}");
    }
}

/// PR ld/2112: `SYM = ADDR(mem);` naming a MEMORY region rather than an
/// output section crashed ld (internal error in `elf_link_output_extsym`).
/// Checks the link fails with an ordinary "undefined section" diagnostic.
#[test]
fn pr_2112_addr_of_memory_region_is_a_clean_error() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--64"], "a.s", ".text\n.globl _start\n_start: ret\n.data\n.quad SYM\n");
    write(
        &t,
        "t.ld",
        "MEMORY { mem : ORIGIN = 0x100000, LENGTH = 0x10000 }\n\
         SECTIONS\n{\n  .text : { *(.text) } > mem\n  .data : { *(.data) } > mem\n  SYM = ADDR(mem);\n}\n",
    );
    let (script, map) = (t.path("t.ld"), t.path("out.map"));
    let args = ["-T", script.to_str().unwrap(), "-Map", map.to_str().unwrap()];
    let stderr = rejected(&ld(&args, &[&object], &t.path("out")));
    assert!(stderr.contains("mem"), "{stderr}");
    assert!(stderr.contains("undefined section"), "{stderr}");
}
