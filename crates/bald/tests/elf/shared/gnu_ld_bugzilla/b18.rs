//! Batch b18: GNU ld PRs 16807-17492.

use super::*;

/// `(vma, bytes)` of section `name` in `image`, from `objdump -s`.
fn b18_section(image: &Path, name: &str) -> (u64, Vec<u8>) {
    let dump = objdump(&["-s", "-j", name], image);
    let mut start = None;
    let mut bytes = Vec::new();
    for line in dump.lines().filter(|line| line.starts_with(' ')) {
        let line = line.trim_start();
        let Some((address, rest)) = line.split_once(' ') else { continue };
        let Ok(address) = u64::from_str_radix(address, 16) else { continue };
        start.get_or_insert(address);
        let hex: String = rest.chars().take(35).filter(|c| !c.is_whitespace()).collect();
        for pair in hex.as_bytes().chunks(2) {
            bytes.push(u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap());
        }
    }
    (start.unwrap_or_else(|| panic!("no {name} in {}:\n{dump}", image.display())), bytes)
}

/// The little-endian u64 at `offset` of `bytes`.
fn b18_u64(bytes: &[u8], offset: usize) -> u64 {
    u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap())
}

/// The address `nm` gives `symbol` in `image`.
fn b18_symbol(image: &Path, symbol: &str) -> u64 {
    let symbols = nm(&[], image);
    let line = symbols
        .lines()
        .find(|line| line.split_whitespace().nth(2) == Some(symbol))
        .unwrap_or_else(|| panic!("{symbol} missing:\n{symbols}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// Can `gcc -m32` link a C program through Bald?
fn b18_i386_ok(t: &TestDir) -> bool {
    let probe = t.path("probe32.c");
    std::fs::write(&probe, "int main (void) { return 0; }\n").unwrap();
    let ok = link_with(driver(t, "gcc"), &["-m32"], &[&probe], &t.path("probe32")).status.success();
    if !ok {
        eprintln!("skipping: no i386 C library");
    }
    ok
}

/// PR ld/16807: merging the `.rsrc` sections of several resource objects
/// placed resource data at unaligned offsets, so Windows looked up the wrong
/// resources.
/// Checks every merged leaf is 8-byte aligned and holds its own data.
#[test]
fn pr_16807_pe_merged_resources_are_aligned_and_intact() {
    if !have(&["x86_64-w64-mingw32-as", "x86_64-w64-mingw32-windres"]) {
        return;
    }
    let t = TestDir::new();
    let main = gas(&t, "x86_64-w64-mingw32-as", &[], "m.s", "\t.text\n\t.globl start\nstart:\n\tret\n");
    let mut resources = Vec::new();
    for (name, rc) in [
        ("a", "1 RCDATA { \"abc\" }\n2 RCDATA { \"hello\" }\n"),
        ("b", "3 RCDATA { \"xyzzy12\" }\n7 RCDATA { \"q\" }\n"),
    ] {
        let source = t.path(&format!("{name}.rc"));
        std::fs::write(&source, rc).unwrap();
        let object = t.path(&format!("{name}.res.o"));
        checked(bald_test_support_base::cross::mingw_windres().arg(&source).args(["-O", "coff", "-o"]).arg(&object));
        resources.push(object);
    }
    let exe = t.path("x.exe");
    assert_success(&ld(&["-m", "i386pep", "-e", "start"], &[&main, &resources[0], &resources[1]], &exe));
    let headers = objdump(&["-p"], &exe);
    let image_base = headers
        .lines()
        .find(|line| line.split_whitespace().next() == Some("ImageBase"))
        .map(|line| u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap())
        .unwrap();
    let leaves: Vec<(u64, usize)> = headers
        .lines()
        .filter_map(|line| {
            let rest = line.split_once("Leaf: Addr: 0x")?.1;
            let (addr, rest) = rest.split_once(',')?;
            let size = rest.split_once("Size: 0x")?.1.split(',').next()?;
            Some((u64::from_str_radix(addr, 16).ok()?, usize::from_str_radix(size, 16).ok()?))
        })
        .collect();
    assert_eq!(leaves.len(), 4, "{headers}");
    let (vma, rsrc) = b18_section(&exe, ".rsrc");
    let mut data = Vec::new();
    for (rva, size) in &leaves {
        assert_eq!(rva % 8, 0, "resource data at {rva:#x} is not 8-byte aligned:\n{headers}");
        let offset = (image_base + rva - vma) as usize;
        data.push(String::from_utf8_lossy(&rsrc[offset..offset + size]).into_owned());
    }
    assert_eq!(data, ["abc", "hello", "xyzzy12", "q"], "{headers}");
}

/// PR ld/16821: on x86-64 PE, symbols assigned in a linker script
/// (`__image_base__`, `. - size`, `ABSOLUTE(.)`) were truncated to 32 bits
/// when the image lives above 4 GiB.
/// Checks the values relocated into `.data` keep their high bits.
#[test]
fn pr_16821_pe_script_symbols_above_4gib_keep_high_bits() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "a.s",
        "\t.text\n\t.globl start\nstart:\n\tret\n\t.data\n\
         \t.quad __image_base__\n\t.quad __ImageBase\n\t.quad abs_end\n\t.quad list\n",
    );
    let script = t.path("s.ld");
    std::fs::write(
        &script,
        "SECTIONS {\n  .text __image_base__ + __section_alignment__ : { *(.text) }\n\
         \x20 .data ALIGN(__section_alignment__) : { start_d = .; *(.data) end_d = .; abs_end = ABSOLUTE(.); }\n\
         \x20 d_size = end_d - start_d;\n  list = . - d_size;\n\
         \x20 .reloc ALIGN(__section_alignment__) : { *(.reloc) }\n}\n",
    )
    .unwrap();
    let exe = t.path("a.exe");
    let script = script.to_str().unwrap();
    let out = ld(&["-m", "i386pep", "--image-base", "0x180040000", "-e", "start", "-T", script], &[&object], &exe);
    assert_success(&out);
    let (vma, data) = b18_section(&exe, ".data");
    assert_eq!(b18_u64(&data, 0), 0x1_8004_0000, "__image_base__");
    assert_eq!(b18_u64(&data, 8), 0x1_8004_0000, "__ImageBase");
    assert_eq!(b18_u64(&data, 16), vma + 32, "ABSOLUTE(.) at the end of .data");
    assert_eq!(b18_u64(&data, 24), vma, ". - d_size");
}

/// PR ld/16833: ld refused to link an output section whose inputs mix
/// SHF_LINK_ORDER sections and plain ones ("has both ordered and unordered
/// sections").
/// Checks the link succeeds, keeping every byte and the ordered inputs in
/// the order of their linked-to sections.
#[test]
fn pr_16833_link_order_and_plain_inputs_mix() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let ordered = gas(
        &t,
        "as",
        &[],
        "a.s",
        "\t.section .text.b,\"ax\",@progbits\n\t.globl _start\n_start:\n\tret\n\
         \t.section .text.a,\"ax\",@progbits\n\tnop\n\tret\n\
         \t.section .meta,\"ao\",@progbits,.text.a\n\t.byte 0xaa\n\
         \t.section .meta,\"ao\",@progbits,.text.b\n\t.byte 0xbb\n",
    );
    let plain = gas(&t, "as", &[], "b.s", "\t.section .meta,\"a\",@progbits\n\t.byte 0xcc\n");
    for (name, inputs) in [("x", [&ordered, &plain]), ("y", [&plain, &ordered])] {
        let exe = t.path(name);
        assert_success(&ld(&[], &[inputs[0], inputs[1]], &exe));
        let (_, meta) = b18_section(&exe, ".meta");
        assert_eq!(meta.len(), 3, "{meta:x?}");
        assert!(meta.contains(&0xcc), "{meta:x?}");
        assert!(meta.windows(2).any(|pair| pair == [0xbb, 0xaa]), "ordered entries not sorted: {meta:x?}");
    }
}

/// PR ld/16835: a `.def` file's `BASE=` moved `__image_base__` but left
/// `__ImageBase` at the default image base.
/// Checks both symbols equal the image base the `.def` file sets.
#[test]
fn pr_16835_def_file_base_sets_image_base_symbols() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "a.s",
        "\t.text\n\t.globl foo\nfoo:\n\tret\n\t.data\n\t.quad __image_base__\n\t.quad __ImageBase\n",
    );
    let def = t.path("x.def");
    std::fs::write(&def, "LIBRARY x.dll BASE=0x180000000\nEXPORTS\n foo\n").unwrap();
    let dll = t.path("x.dll");
    assert_success(&ld(&["-m", "i386pep", "--shared"], &[&object, &def], &dll));
    let headers = objdump(&["-p"], &dll);
    let base = headers.lines().any(|line| line.starts_with("ImageBase") && line.ends_with("0000000180000000"));
    assert!(base, "{headers}");
    let (_, data) = b18_section(&dll, ".data");
    assert_eq!(b18_u64(&data, 0), 0x1_8000_0000, "__image_base__");
    assert_eq!(b18_u64(&data, 8), 0x1_8000_0000, "__ImageBase");
}

/// PR ld/16846: with LTO, a regular TLS definition seen before the IR
/// reference to it was reported as "TLS definition ... mismatches non-TLS
/// reference" (plugin symbols carry no type).
/// Checks both input orders link and the program reads the variable.
#[test]
fn pr_16846_lto_reference_to_regular_tls_definition() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let foo = cc(&t, "gcc", &[], "foo.c", "__thread int foo = 7;\n");
    let bar = cc(&t, "gcc", &["-flto"], "bar.c", "extern __thread int foo;\nint bar(void) { return foo; }\n");
    let main = cc(&t, "gcc", &["-flto"], "main.c", "extern int bar(void);\nint main(void) { return bar(); }\n");
    for (name, inputs) in [("m1", [&main, &bar, &foo]), ("m2", [&main, &foo, &bar])] {
        let exe = t.path(name);
        assert_success(&link_with(driver(&t, "gcc"), &["-flto"], &[inputs[0], inputs[1], inputs[2]], &exe));
        assert_eq!(Command::new(&exe).output().unwrap().status.code(), Some(7), "{name}");
    }
}

/// PR ld/16867: an object whose debug info lives in a separate file
/// (`--add-gnu-debuglink`) made ld report "relocation ... has invalid symbol
/// index" while looking up the line of an undefined reference.
/// Checks the link fails with just the undefined-reference diagnostic.
#[test]
fn pr_16867_undefined_reference_with_separate_debug_file() {
    if !elf_x86_64_host() || !have(&["objcopy", "strip"]) {
        return;
    }
    let t = TestDir::new();
    let start = gas(&t, "as", &["-gdwarf-2"], "start.s", " .text\n .globl _start\n_start:\n .dc.a main\n nop\n");
    let dir = t.dir.path();
    checked(Command::new("objcopy").args(["--only-keep-debug", "start.o", "debug_start.o"]).current_dir(dir));
    checked(Command::new("strip").args(["--strip-debug", "start.o"]).current_dir(dir));
    checked(Command::new("objcopy").args(["--add-gnu-debuglink=debug_start.o", "start.o"]).current_dir(dir));
    let stderr = rejected(&ld(&[], &[&start], &t.path("x")));
    assert!(stderr.contains("undefined reference to `main'"), "{stderr}");
    assert!(!stderr.contains("invalid symbol index"), "{stderr}");
}

/// PR ld/16924 (WORKSFORME): R_PPC_ADDR16 on `lwz r3, foo(0)` must fit a
/// signed 16-bit value; an address at 0xffff0004 was accepted because only
/// 16 bits of sign were checked.
/// Checks 0xfffe0004 and 0xffff0004 are rejected and 0xffff8004 links.
#[test]
fn pr_16924_ppc_addr16_overflow_is_signed() {
    if !have(&["powerpc-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = "\t.text\n\t.globl _start\n_start:\n\tlwz 3, foo(0)\nfoo:\n";
    let object = gas(&t, "powerpc-linux-gnu-as", &[], "a.s", source);
    for (base, fits) in [("0xFFFE0000", false), ("0xFFFF0000", false), ("0xFFFF8000", true)] {
        let script = t.path(&format!("{base}.ld"));
        std::fs::write(&script, format!("SECTIONS {{ . = {base}; .all . : {{ *(.text) }} }}\n")).unwrap();
        let exe = t.path(&format!("{base}.out"));
        let out = ld(&["-m", "elf32ppc", "-T", script.to_str().unwrap()], &[&object], &exe);
        if fits {
            assert_success(&out);
            assert_eq!(b18_section(&exe, ".all").1, [0x80, 0x60, 0x80, 0x04], "lwz r3,-32764(0)");
        } else {
            let stderr = rejected(&out);
            assert!(stderr.contains("R_PPC_ADDR16"), "{base}: {stderr}");
        }
    }
}

/// PR ld/16937: an AArch64 executable defining a TLS variable exported it
/// in `.dynsym` though no shared library referenced it, so a dlopened
/// library defining the same variable bound to the executable's copy.
/// Checks the executable's dynamic symbol table leaves the variable out.
#[test]
fn pr_16937_aarch64_executable_does_not_export_unreferenced_tls() {
    if !have(&["aarch64-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let lib_object = cc(&t, "aarch64-linux-gnu-gcc", &["-fPIC"], "lib.c", "int lib_fn(void) { return 1; }\n");
    let lib = t.path("libl.so");
    assert_success(&link_with(driver(&t, "aarch64-linux-gnu-gcc"), &["-shared"], &[&lib_object], &lib));
    let main = cc(
        &t,
        "aarch64-linux-gnu-gcc",
        &[],
        "main.c",
        "__thread int live;\nint lib_fn(void);\nint main(void) { live += 5; return live + lib_fn() - 6; }\n",
    );
    let exe = t.path("m");
    assert_success(&link_with(driver(&t, "aarch64-linux-gnu-gcc"), &[], &[&main, &lib], &exe));
    let dynsyms = readelf_stdout(&["--dyn-syms", "-W"], &exe);
    assert!(!dynsyms.contains(" live"), "{dynsyms}");
}

/// PR ld/17057: i386 shared libraries using TLS descriptors
/// (`-mtls-dialect=gnu2`) hit an assertion when they also had PLT entries,
/// and without PLT entries lacked the relocations the loader needs.
/// Checks both libraries link and a program reaches the variable through
/// them.
#[test]
fn pr_17057_i386_tlsdesc_shared_libraries_work() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    if !b18_i386_ok(&t) {
        return;
    }
    let flags = ["-m32", "-fPIC", "-O2", "-mtls-dialect=gnu2"];
    let tls = cc(&t, "gcc", &flags, "x.c", "__thread int my_tls = 1;\nint *my_tls_addr(void) { return &my_tls; }\n");
    let call = cc(&t, "gcc", &flags, "y.c", "extern void foo (void);\nvoid bar (void) { foo (); }\n");
    let main = cc(
        &t,
        "gcc",
        &["-m32"],
        "m.c",
        "#include <stdio.h>\nint *my_tls_addr(void);\nvoid foo(void) {}\n\
         int main(void) { *my_tls_addr() += 41; printf(\"%d\\n\", *my_tls_addr()); return 0; }\n",
    );
    for (name, inputs) in [("x", vec![call.as_path(), tls.as_path()]), ("y", vec![tls.as_path()])] {
        let lib = t.path(&format!("lib{name}.so"));
        assert_success(&ld(&["-m", "elf_i386", "-shared"], &inputs, &lib));
        let relocs = readelf_stdout(&["-rW"], &lib);
        assert!(relocs.contains("R_386_TLS_DESC"), "{relocs}");
        let exe = t.path(&format!("m{name}"));
        assert_success(&link_with(driver(&t, "gcc"), &["-m32"], &[&main, &lib], &exe));
        let run = run_with_library_path(&exe, t.dir.path());
        assert!(run.status.success(), "{name}: {run:?}");
        assert_eq!(String::from_utf8_lossy(&run.stdout), "42\n", "{name}");
    }
}

/// PR ld/17085: an LTO hello world linked through the plugin got extra
/// dynamic symbols and a DT_NEEDED for libgcc_s, because libraries gcc
/// passes with `-pass-through` were added outside `--as-needed`.
/// Checks the LTO build needs the same libraries and dynamic symbols as the
/// non-LTO build.
#[test]
fn pr_17085_lto_hello_world_gets_no_extra_dynamic_deps() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "h.c", "#include <stdio.h>\nint main(void) { puts(\"hi\"); return 0; }\n");
    let mut shapes = Vec::new();
    for (name, flags) in [("plain", &["-O2"][..]), ("lto", &["-O2", "-flto"][..])] {
        let exe = t.path(name);
        assert_success(&link_with(driver(&t, "gcc"), flags, &[&t.path("h.c")], &exe));
        let dynamic = readelf_stdout(&["-d"], &exe);
        let needed: Vec<&str> = dynamic.lines().filter(|line| line.contains("(NEEDED)")).collect();
        let needed: Vec<String> =
            needed.iter().map(|line| line.split_whitespace().last().unwrap().to_owned()).collect();
        let dynsyms = readelf_stdout(&["--dyn-syms", "-W"], &exe).lines().filter(|line| line.contains(": ")).count();
        shapes.push((needed, dynsyms));
    }
    assert!(!shapes[1].0.iter().any(|lib| lib.contains("libgcc_s")), "{:?}", shapes[1]);
    assert_eq!(shapes[0], shapes[1]);
}

/// PR ld/17110: SH `-relax` crashed while reading the debug line info of an
/// object to report an undefined reference (the relocator looked up output
/// segments for the input file).
/// Checks the link fails with ordinary undefined-reference diagnostics.
#[test]
fn pr_17110_sh4_relax_undefined_reference_with_line_info() {
    if !have(&["sh4-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "sh4-linux-gnu-as",
        &["-relax"],
        "t.s",
        "\t.text\n\t.little\n\t.align 2\n\t.type quit, @function\nquit:\n\t.file 1 \"foo.c\"\n\
         \tsts.l pr,@-r15\n\tmov r4,r5\n.L3:\n\tmov.l .L4,r1\n\t.uses .L3\n\t.loc 1 40 0\n.L5:\n\t.align 2\n\
         .L4:\n\t.long trap\n\t.size quit, .-quit\n\t.align 2\n\t.global main\n\t.type main, @function\nmain:\n\
         \tmov.l .L9,r1\n\tmov.l r2,@r1\n.L8:\n\tmov.l .L10,r1\n\t.uses .L8\n\t.align 2\n.L9:\n\t.long global\n\
         .L10:\n\t.long quit\n\t.size main, .-main\n",
    );
    let stderr = rejected(&ld(&["--relax"], &[&object], &t.path("x")));
    assert!(stderr.contains("undefined reference to `trap'"), "{stderr}");
    assert!(stderr.contains("undefined reference to `global'"), "{stderr}");
    assert_success(&ld(&["--relax", "--defsym", "trap=0x10", "--defsym", "global=0x20"], &[&object], &t.path("y")));
}

/// PR ld/17226: SPARC `--gc-sections` crashed sweeping GOT references
/// (a typo in the local GOT refcount bookkeeping).
/// Checks a static `-fPIC` program with a collected GOT user links with
/// `--gc-sections -relax`, drops the unused function and runs.
#[test]
fn pr_17226_sparc_gc_sections_with_got_references() {
    if !have(&["sparc64-linux-gnu-gcc", "qemu-sparc64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "sparc64-linux-gnu-gcc",
        &["-fPIC", "-ffunction-sections", "-fdata-sections"],
        "g.c",
        "#include <stdlib.h>\nstatic int unusedint = 5;\nint usedint = 1;\n\
         int unused(void) { return unusedint; }\nint foo(void) { return usedint; }\n\
         int main(void) { if (foo()) exit(0); abort(); }\n",
    );
    let exe = t.path("g");
    let args = ["-static", "-Wl,--gc-sections", "-Wl,-relax"];
    assert_success(&link_with(driver(&t, "sparc64-linux-gnu-gcc"), &args, &[&object], &exe));
    let symbols = nm(&[], &exe);
    assert!(!symbols.lines().any(|line| line.ends_with(" unused")), "{symbols}");
    let run = qemu_run("qemu-sparc64-static", "/usr/sparc64-linux-gnu", &exe);
    assert!(run.status.success(), "{run:?}");
}

/// PR ld/17277: ARM `-shared` turned PC-relative `movw`/`movt` against a
/// hidden symbol in another section into bogus R_ARM_NONE dynamic relocs
/// and set DT_TEXTREL.
/// Checks the library has no dynamic relocations or TEXTREL and the pair
/// computes the symbol's offset.
#[test]
fn pr_17277_arm_movw_movt_pcrel_shared_has_no_textrel() {
    if !have(&["arm-linux-gnueabihf-as", "arm-linux-gnueabihf-objdump"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "p.s",
        "\t.syntax unified\n\t.arm\n\t.arch armv7-a\n\t.text\n\t.globl foo\n\t.type foo,%function\n\
         foo:\tmovw r0, #:lower16:symbol - 1f - 8\n\tmovt r0, #:upper16:symbol - 1f - 8\n1:\tadd r0, pc\n\tbx lr\n\
         \t.data\n\t.globl symbol\n\t.hidden symbol\nsymbol:\t.long 22\n",
    );
    let lib = t.path("p.so");
    assert_success(&ld(&["-m", "armelf_linux_eabi", "-shared"], &[&object], &lib));
    let dynamic = readelf_stdout(&["-dW"], &lib);
    assert!(!dynamic.contains("TEXTREL"), "{dynamic}");
    let relocs = readelf_stdout(&["-rW"], &lib);
    assert!(!relocs.contains("R_ARM_"), "{relocs}");
    let disassembly = tool_stdout("arm-linux-gnueabihf-objdump", &["-d"], &lib);
    let immediate = |mnemonic: &str| {
        let line = disassembly.lines().find(|line| line.contains(mnemonic)).unwrap_or_else(|| panic!("{disassembly}"));
        let value = line.split('#').nth(1).unwrap().split_whitespace().next().unwrap();
        value.parse::<u64>().unwrap()
    };
    let offset = (immediate("movt\tr0") << 16) | immediate("movw\tr0");
    assert_eq!(b18_symbol(&lib, "foo") + 16 + offset, b18_symbol(&lib, "symbol"), "{disassembly}");
}

/// PR ld/17287: under `--as-needed`, a library that was itself not needed
/// still counted as providing (via its DT_NEEDED) the library a later
/// shared library needed, so that library was dropped and the link failed.
/// Checks `-lbar -ldummy -lfoo` links, needs libbar and libfoo, and runs.
#[test]
fn pr_17287_as_needed_ignores_needed_entries_of_unneeded_libraries() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let foo = cc(&t, "gcc", &["-fPIC"], "foo.c", "void foo() {}\n");
    let bar = cc(&t, "gcc", &["-fPIC"], "bar.c", "extern void foo();\nvoid bar() { foo (); }\n");
    let dummy = cc(&t, "gcc", &["-fPIC"], "dummy.c", "");
    let app = cc(&t, "gcc", &[], "app.c", "extern void bar();\nint main() { bar(); return 0; }\n");
    assert_success(&link_with(driver(&t, "gcc"), &["-shared"], &[&foo], &t.path("libfoo.so")));
    assert_success(&link_with(driver(&t, "gcc"), &["-shared"], &[&bar], &t.path("libbar.so")));
    let args = ["-shared", "-Wl,--no-as-needed", "-L.", "-lfoo"];
    assert_success(&link_with(driver(&t, "gcc"), &args, &[&dummy], &t.path("libdummy.so")));
    let exe = t.path("app");
    let args = ["-Wl,--as-needed", "-L.", "-lbar", "-ldummy", "-lfoo"];
    let mut command = driver(&t, "gcc");
    command.arg(&app).args(args).arg("-o").arg(&exe);
    assert_success(&command.output().unwrap());
    let dynamic = readelf_stdout(&["-d"], &exe);
    assert!(dynamic.contains("[libbar.so]") && dynamic.contains("[libfoo.so]"), "{dynamic}");
    assert!(!dynamic.contains("[libdummy.so]"), "{dynamic}");
    assert!(run_with_library_path(&exe, t.dir.path()).status.success());
}

/// PR ld/17321: x86-64 PE executables could not get a base relocation
/// section, so ASLR (`-pie`) images crashed; `--enable-reloc-section` was
/// added.
/// Checks the option gives the executable a `.reloc` with a DIR64 entry and
/// DYNAMIC_BASE.
#[test]
fn pr_17321_pe_enable_reloc_section_for_executables() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "a.s",
        "\t.text\n\t.globl start\nstart:\n\tret\n\t.data\nptr:\t.quad start\n",
    );
    let exe = t.path("a.exe");
    assert_success(&ld(&["-m", "i386pep", "-e", "start", "--enable-reloc-section"], &[&object], &exe));
    let headers = objdump(&["-h"], &exe);
    assert!(headers.contains(".reloc"), "{headers}");
    let private = objdump(&["-p"], &exe);
    assert!(private.contains("DIR64"), "{private}");
    assert!(private.contains("DYNAMIC_BASE"), "{private}");
}

/// PR ld/17369: the PT_PHDR segment had PF_X set.
/// Checks PT_PHDR is read-only in x86-64 and i386 executables.
#[test]
fn pr_17369_phdr_segment_is_not_executable() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let source = t.path("x.c");
    std::fs::write(&source, "int main () { return 0; }\n").unwrap();
    let mut flavors = vec![("x64", &[][..])];
    if b18_i386_ok(&t) {
        flavors.push(("x32", &["-m32"][..]));
    }
    for (name, flags) in flavors {
        let exe = t.path(name);
        assert_success(&link_with(driver(&t, "gcc"), flags, &[&source], &exe));
        let headers = readelf_stdout(&["-lW"], &exe);
        let phdr = headers.lines().find(|line| line.trim_start().starts_with("PHDR")).expect(&headers);
        let fields: Vec<&str> = phdr.split_whitespace().collect();
        assert_eq!(fields[fields.len() - 2], "R", "{name}: {phdr}");
    }
}

/// PR ld/17447: zero-length FDEs at the address of a real function made
/// `.eh_frame_hdr` construction fail with "FDE ... overlaps"; the fix
/// discards zero address range FDEs.
/// Checks the links succeed and keep no zero-length FDE.
#[test]
fn pr_17447_zero_address_range_fdes_are_dropped() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "z.s",
        "\t.text\n\t.globl _start\n_start:\n\t.cfi_startproc\n\tcall f\n\thlt\n\t.cfi_endproc\n\
         \t.globl f0\nf0:\n\t.cfi_startproc\n\t.cfi_endproc\n\t.globl f1\nf1:\n\t.cfi_startproc\n\t.cfi_endproc\n\
         \t.globl f\nf:\n\t.cfi_startproc\n\tnop\n\tret\n\t.cfi_endproc\n",
    );
    for (name, extra) in [("x", &[][..]), ("x.so", &["-shared"][..])] {
        let image = t.path(name);
        let mut args = vec!["--eh-frame-hdr"];
        args.extend(extra);
        assert_success(&ld(&args, &[&object], &image));
        let frames = readelf_stdout(&["--debug-dump=frames"], &image);
        let ranges: Vec<&str> = frames
            .lines()
            .filter(|line| line.contains(" FDE "))
            .map(|line| line.split("pc=").nth(1).unwrap())
            .collect();
        // The shared library may also get the linker's FDE for its PLT.
        assert!(ranges.len() == 2 || (name == "x.so" && ranges.len() == 3), "{name}:\n{frames}");
        for range in ranges {
            let (low, high) = range.split_once("..").unwrap();
            assert_ne!(low, high, "{name}: zero-length FDE kept:\n{frames}");
        }
    }
}

/// PR ld/17467: `ld -r` kept the `.eh_frame` FDEs of every copy of a COMDAT
/// function (gcc puts them outside the group), so the final link built an
/// `.eh_frame_hdr` with overlapping FDEs that could pick the wrong copy.
/// Checks the `-r` output keeps one FDE for the function, the first copy's.
#[test]
fn pr_17467_relocatable_link_drops_fdes_of_discarded_comdat_copies() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let mut objects = Vec::new();
    for n in [1, 2] {
        let offset = 8 * n + 8;
        objects.push(gas(
            &t,
            "as",
            &[],
            &format!("c{n}.s"),
            &format!(
                "\t.section .text.f,\"axG\",@progbits,f,comdat\n\t.weak f\n\t.type f,@function\nf:\n\
                 \t.cfi_startproc\n\tnop\n\t.cfi_def_cfa_offset {offset}\n\tret\n\t.cfi_endproc\n\t.size f,.-f\n\
                 \t.text\n\t.globl g{n}\ng{n}:\n\t.cfi_startproc\n\tcall f\n\tret\n\t.cfi_endproc\n"
            ),
        ));
    }
    let merged = t.path("r.o");
    assert_success(&ld(&["-r"], &[&objects[0], &objects[1]], &merged));
    let frames = readelf_stdout(&["--debug-dump=frames"], &merged);
    assert_eq!(frames.lines().filter(|line| line.contains(" FDE ")).count(), 3, "{frames}");
    assert!(frames.contains("DW_CFA_def_cfa_offset: 16"), "{frames}");
    assert!(!frames.contains("DW_CFA_def_cfa_offset: 24"), "{frames}");
    let start = gas(&t, "as", &[], "m.s", "\t.globl _start\n_start:\n\tcall g1\n\tcall g2\n\thlt\n");
    let exe = t.path("x");
    assert_success(&ld(&["--eh-frame-hdr"], &[&start, &merged], &exe));
}

/// PR ld/17480: a MinGW DLL exporting a weak data symbol
/// (`__attribute__((dllexport, weak))`) failed with "Cannot export p:
/// symbol wrong type".
/// Checks the DLL links and exports `p`.
#[test]
fn pr_17480_pe_dll_exports_weak_data() {
    if !have(&["x86_64-w64-mingw32-gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "x86_64-w64-mingw32-gcc", &[], "t.c", "__attribute__((__dllexport__, weak)) void* p = 0;\n");
    let dll = t.path("t.dll");
    assert_success(&ld(&["-m", "i386pep", "--shared"], &[&object], &dll));
    let private = objdump(&["-p"], &dll);
    assert!(private.lines().any(|line| line.trim_end().ends_with("] p")), "{private}");
}

/// PR ld/17488: powerpc64 `--oformat binary` segfaulted (the emulation read
/// the ELF header of a non-ELF output).
/// Checks the link succeeds and the image starts with the text bytes.
#[test]
fn pr_17488_ppc64_oformat_binary() {
    if !have(&["powerpc64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = "\t.text\n\t.globl _start\n_start:\n\tnop\n\tblr\n";
    let object = gas(&t, "powerpc64-linux-gnu-as", &["-a64"], "l.s", source);
    let image = t.path("x.bin");
    let args = [
        "--build-id",
        "-static",
        "-m",
        "elf64ppc",
        "--hash-style=gnu",
        "--as-needed",
        "-z",
        "relro",
        "-q",
        "-n",
        "--oformat",
        "binary",
        "-Ttext=0x100",
    ];
    assert_success(&ld(&args, &[&object], &image));
    let bytes = std::fs::read(&image).unwrap();
    assert!(bytes.starts_with(&[0x60, 0, 0, 0, 0x4e, 0x80, 0, 0x20]), "{bytes:x?}");
}

/// PR ld/17492: `--oformat=binary` segfaulted on x86-64 (and other targets)
/// when an input had GNU-specific symbol types (STT_GNU_IFUNC,
/// STB_GNU_UNIQUE): the add-symbol hook wrote to the non-ELF output's ELF
/// data.
/// Checks such a link writes the expected flat image.
#[test]
fn pr_17492_oformat_binary_with_gnu_symbol_types() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "i.s",
        "\t.text\n\t.globl _start\n_start:\n\tret\n\t.type impl,@function\nimpl:\n\tret\n\
         \t.globl sel\n\t.type sel,@gnu_indirect_function\nsel:\n\tlea impl(%rip),%rax\n\tret\n\
         \t.data\n\t.type uniq,@gnu_unique_object\n\t.globl uniq\nuniq:\t.long 0x11223344\n",
    );
    let image = t.path("i.bin");
    assert_success(&ld(&["--oformat=binary", "-Ttext=0x1000", "-Tdata=0x1010"], &[&object], &image));
    let bytes = std::fs::read(&image).unwrap();
    assert_eq!(bytes.len(), 0x14, "{bytes:x?}");
    assert_eq!(bytes[..2], [0xc3, 0xc3], "{bytes:x?}");
    assert_eq!(bytes[0x10..], [0x44, 0x33, 0x22, 0x11], "{bytes:x?}");
}

/// PR ld/16910: with `--wrap main`, a debug-info reference to `main` from
/// another file (dwz's partial units) resolved to `__wrap_main`, so
/// DW_AT_low_pc named the wrapper.
/// Checks the `.debug_info` addresses are those of the real `main`, under
/// both personalities (ld.lld wraps there too), while debug references
/// spelled `__real_main` and `__wrap_main` keep their own targets and code
/// still calls the wrapper.
#[test]
fn pr_16910_wrap_leaves_debug_info_references_unwrapped() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let real_main = "\t.text\n\t.globl main\n\t.type main,@function\nmain:\n\txorl %eax,%eax\n\tret\n";
    let real = gas(&t, "as", &[], "1.s", real_main);
    let dwz = gas(
        &t,
        "as",
        &[],
        "dwz.s",
        "\t.section .debug_info,\"\",@progbits\n\t.quad main\n\t.quad main+2\n\t.quad __real_main\n\
         \t.quad __wrap_main\n\t.section .rodata,\"a\",@progbits\n\t.quad main\n",
    );
    let wrapper = gas(
        &t,
        "as",
        &[],
        "2.s",
        "\t.text\n\t.globl __wrap_main\n\t.type __wrap_main,@function\n__wrap_main:\n\tcall __real_main\n\tret\n\
         \t.globl _start\n_start:\n\tcall main\n\thlt\n",
    );
    for driver in ["ld", "ld.lld"] {
        let exe = t.path(&format!("x-{driver}"));
        let out =
            link_with(Command::new(bald_as(t.dir.path(), driver)), &["--wrap", "main"], &[&real, &dwz, &wrapper], &exe);
        assert_success(&out);
        let (main, wrap) = (b18_symbol(&exe, "main"), b18_symbol(&exe, "__wrap_main"));
        assert_ne!(main, wrap);
        let (_, info) = b18_section(&exe, ".debug_info");
        assert_eq!(b18_u64(&info, 0), main, "{driver}: DW_AT_low_pc names __wrap_main, not main");
        assert_eq!(b18_u64(&info, 8), main + 2, "{driver}");
        assert_eq!(b18_u64(&info, 16), main, "{driver}: __real_main");
        assert_eq!(b18_u64(&info, 24), wrap, "{driver}: __wrap_main");
        let (_, rodata) = b18_section(&exe, ".rodata");
        assert_eq!(b18_u64(&rodata, 0), wrap, "{driver}: allocated references are still wrapped");
    }
}

/// PR ld/17166: on AArch64, `:got:foo` against a local symbol (assembled as
/// a section symbol plus addend) got a GOT entry for the section start, so
/// the program read the wrong word.
/// Checks the program loads `foo` through the GOT (or the link is refused
/// cleanly, never silently wrong).
#[test]
fn pr_17166_aarch64_got_entry_for_local_symbol_keeps_addend() {
    if !have(&["aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "aarch64-linux-gnu-gcc",
        &[],
        "z.s",
        "\t.text\n\t.global main\n\t.type main, %function\nmain:\n\tadrp x2, :got:foo\n\
         \tldr x1, [x2, :got_lo12:foo]\n\tldr w0, [x1]\n\tret\n\t.data\n\t.align 8\n\t.long 0\nfoo:\t.long 42\n",
    );
    let relocs = readelf_stdout(&["-rW"], &object);
    assert!(relocs.contains(".data + 4"), "the assembler no longer uses a section symbol:\n{relocs}");
    let exe = t.path("z");
    let out = link_with(driver(&t, "aarch64-linux-gnu-gcc"), &["-static"], &[&object], &exe);
    if !out.status.success() {
        rejected(&out);
        return;
    }
    let run = qemu_run("qemu-aarch64-static", "/usr/aarch64-linux-gnu", &exe);
    assert_eq!(run.status.code(), Some(42), "the GOT entry does not hold .data+4");
}

/// PR ld/17323: ARM `ld -r` merged a text section without unwind info into
/// one with an `.ARM.exidx` entry without adding an EXIDX_CANTUNWIND entry,
/// so the final link unwound the second function with the first's entry.
/// Checks the final shared library marks the function without unwind info
/// as cantunwind.
#[test]
fn pr_17323_arm_relocatable_link_adds_cantunwind_entries() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let unwound = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "a.s",
        "\t.syntax unified\n\t.arm\n\t.text\n\t.globl f1\n\t.type f1,%function\nf1:\n\t.fnstart\n\
         \tpush {r4, lr}\n\t.save {r4, lr}\n\tpop {r4, pc}\n\t.fnend\n",
    );
    let bare = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "b.s",
        "\t.syntax unified\n\t.arm\n\t.text\n\t.globl f2\n\t.type f2,%function\nf2:\n\tbx lr\n\tnop\n",
    );
    let merged = t.path("r.o");
    assert_success(&ld(&["-m", "armelf_linux_eabi", "-r"], &[&unwound, &bare], &merged));
    let lib = t.path("x.so");
    assert_success(&ld(&["-m", "armelf_linux_eabi", "-shared"], &[&merged], &lib));
    let unwind = readelf_stdout(&["-u"], &lib);
    assert!(
        unwind.lines().any(|line| line.contains("<f2>:") && line.contains("cantunwind")),
        "f2 is not marked cantunwind:\n{unwind}"
    );
}
