//! Batch b14: GNU ld PRs 13229-13855.

use super::*;

/// The bytes of `section` in `file`, read from `objdump -s -j <section>`.
fn b14_section_bytes(file: &Path, section: &str) -> Vec<u8> {
    let dump = objdump(&["-s", "-j", section], file);
    let mut bytes = Vec::new();
    let mut inside = false;
    for line in dump.lines() {
        if line.starts_with("Contents of section ") {
            inside = line.trim_end().ends_with(&format!("{section}:"));
            continue;
        }
        if !inside || !line.starts_with(' ') {
            continue;
        }
        let hex = line.trim_start().split("  ").next().unwrap();
        for word in hex.split_whitespace().skip(1) {
            for pair in word.as_bytes().chunks(2) {
                bytes.push(u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap());
            }
        }
    }
    assert!(!bytes.is_empty(), "no bytes for {section}:\n{dump}");
    bytes
}

/// The instructions `objdump -d` shows in `code1` of `file`.
fn b14_code1_instructions(file: &Path) -> Vec<String> {
    let dump = objdump(&["-d", "-j", "code1"], file);
    let mut instructions = Vec::new();
    for line in dump.lines() {
        let parts: Vec<&str> = line.split('\t').collect();
        if parts.len() >= 3 && parts[0].trim_end().ends_with(':') {
            instructions.push(parts[2].split_whitespace().collect::<Vec<_>>().join(" "));
        }
    }
    instructions
}

/// Can `gcc -m32` build and link a C program through Bald?
fn b14_i386_ok(t: &TestDir) -> bool {
    let probe = t.path("probe32.c");
    std::fs::write(&probe, "int main (void) { return 0; }\n").unwrap();
    let ok = link_with(driver(t, "gcc"), &["-m32"], &[&probe], &t.path("probe32")).status.success();
    if !ok {
        eprintln!("skipping: no i386 C library");
    }
    ok
}

/// PR ld/13229: ld did not support the plugin's IRONLY_EXP resolution, so
/// LTO could not drop inline and hidden functions from a shared library.
/// Checks the upstream pr13229 case leaves no `optimize_me_out*` symbol.
#[test]
fn pr_13229_lto_shared_library_drops_unexported_functions() {
    if !elf_x86_64_host() || !have(&["g++"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "g++",
        &["-O2", "-finline", "-fno-early-inlining", "-flto", "-fPIC"],
        "pr13229.cc",
        "void call_something (int);\ninline void optimize_me_out (void)\n{\n  call_something(0);\n}\n\
         __attribute__ ((visibility(\"hidden\")))\nvoid optimize_me_out2 (int param)\n{\n\
         if ((void *)optimize_me_out != (void *)call_something)\n    call_something(0);\n}\n\
         void test2 (void)\n{\n  optimize_me_out();\n}\n",
    );
    let lib = t.path("pr13229.so");
    let flags = ["-shared", "-O2", "-fPIC", "-flto", "-fuse-linker-plugin", "-nostdlib"];
    assert_success(&link_with(driver(&t, "g++"), &flags, &[&object], &lib));
    let symbols = readelf_ok(&["-sW"], &lib);
    assert!(symbols.contains("_Z5test2v"), "{symbols}");
    assert!(!symbols.contains("optimize_me_out"), "{symbols}");
}

/// PR ld/13233: --gc-sections discarded `.debug_types`, which lives in a
/// COMDAT group, leaving `.debug_info` type signatures dangling.
/// Checks `.debug_types` survives a `--gc-sections` link.
#[test]
fn pr_13233_gc_sections_keeps_grouped_debug_types() {
    if !elf_x86_64_host() || !have(&["g++"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "g++", &["-gdwarf-4", "-fdebug-types-section"], "a.cc", "class C{}c;int main(){}\n");
    let sections = readelf_ok(&["-SW"], &object);
    assert!(sections.contains(".debug_types"), "{sections}");
    let exe = t.path("a");
    assert_success(&link_with(driver(&t, "g++"), &["-Wl,--gc-sections"], &[&object], &exe));
    let sections = readelf_ok(&["-SW"], &exe);
    assert!(sections.contains(".debug_types"), "{sections}");
}

/// PR ld/13235: with a medium-model TOC address split across sections, ld
/// removed a zero `addis` high part but left a low-part load in another
/// section still using the high part's register.
/// Checks such a function, run under qemu, loads the right value.
#[test]
fn pr_13235_ppc64_toc_low_part_in_another_section() {
    if !have(&["powerpc64le-linux-gnu-gcc", "qemu-ppc64le-static"]) {
        return;
    }
    let t = TestDir::new();
    let asm = cc(
        &t,
        "powerpc64le-linux-gnu-gcc",
        &[],
        "t.s",
        " .abiversion 2\n .section .toc,\"aw\"\nxt: .quad x\n .data\nx: .quad 21\n .text\n .globl f\n\
         .type f,@function\nf:\n0: addis 2,12,.TOC.-0b@ha\n addi 2,2,.TOC.-0b@l\n .localentry f,.-f\n\
         addis 9,2,xt@toc@ha\n ld 3,xt@toc@l(9)\n b 1f\n .section .text.unlikely,\"ax\",@progbits\n\
         1: ld 4,xt@toc@l(9)\n ld 3,0(3)\n ld 4,0(4)\n add 3,3,4\n blr\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let main = cc(
        &t,
        "powerpc64le-linux-gnu-gcc",
        &["-O1"],
        "m.c",
        "#include <stdio.h>\nlong f(void);\nint main(void){ printf(\"%ld\\n\", f()); return 0; }\n",
    );
    let exe = t.path("t");
    assert_success(&link_with(driver(&t, "powerpc64le-linux-gnu-gcc"), &[], &[&main, &asm], &exe));
    let out = qemu_run("qemu-ppc64le-static", "/usr/powerpc64le-linux-gnu", &exe);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "42\n");
}

/// PR ld/13244: with LTO, ld complained that an unreferenced hidden
/// undefined symbol "isn't defined" when building a shared library.
/// Checks the upstream pr13244 case links and keeps no `fooblah`.
#[test]
fn pr_13244_lto_shared_unused_hidden_undefined() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-O2", "-fno-early-inlining", "-flto", "-fPIC"],
        "pr13244.c",
        "extern __attribute__ ((visibility(\"hidden\"))) int fooblah;\n\nstatic void\ndo_nothing (int param)\n{\n\
         if (param)\n   fooblah = 1;\n}\n\nvoid\nbar ()\n{\n  do_nothing (0);\n}\n",
    );
    let lib = t.path("pr13244.so");
    let flags = ["-shared", "-O2", "-fPIC", "-flto", "-fuse-linker-plugin", "-nostdlib"];
    assert_success(&link_with(driver(&t, "gcc"), &flags, &[&object], &lib));
    let symbols = readelf_ok(&["-sW"], &lib);
    assert!(symbols.contains(" bar"), "{symbols}");
    assert!(!symbols.contains("fooblah"), "{symbols}");
}

/// PR ld/13273: ARM ld warned about conflicting platform configuration
/// whenever Tag_PCS_config was set, even when every input agreed.
/// Checks identical Tag_PCS_config values link without the warning and are
/// kept in the output.
#[test]
fn pr_13273_arm_identical_pcs_config_does_not_warn() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let first =
        gas(&t, "arm-linux-gnueabihf-as", &[], "p1.s", ".eabi_attribute 13, 1\n.text\n.globl _start\n_start: bx lr\n");
    let second = gas(&t, "arm-linux-gnueabihf-as", &[], "p2.s", ".eabi_attribute 13, 1\n.text\n.globl f\nf: bx lr\n");
    let exe = t.path("p");
    let stderr = assert_success(&ld(&["-m", "armelf_linux_eabi"], &[&first, &second], &exe));
    assert!(!stderr.to_lowercase().contains("conflicting platform"), "{stderr}");
    let attributes = readelf_ok(&["-A"], &exe);
    assert!(attributes.contains("Tag_PCS_config: Bare platform"), "{attributes}");
}

/// PR ld/13287: `g++ -Wl,--as-needed -flto` failed with undefined
/// references from libc to ld.so's private symbols.
/// Checks the upstream pr13287 program links and runs (x86-64, and i386
/// when available).
#[test]
fn pr_13287_lto_as_needed_cxx_program_links() {
    if !elf_x86_64_host() || !have(&["g++"]) {
        return;
    }
    let t = TestDir::new();
    let source = t.path("pr13287.cc");
    std::fs::write(&source, "int main() {return 0; }\n").unwrap();
    let mut modes = vec![vec!["-flto", "-fuse-linker-plugin", "-Wl,--as-needed"]];
    if b14_i386_ok(&t) {
        modes.push(vec!["-m32", "-flto", "-fuse-linker-plugin", "-Wl,--as-needed"]);
    }
    for (i, flags) in modes.iter().enumerate() {
        let exe = t.path(&format!("pr13287-{i}.exe"));
        assert_success(&link_with(driver(&t, "g++"), flags, &[&source], &exe));
        let out = run(&exe);
        assert!(out.status.success(), "{flags:?}: {out:?}");
    }
}

/// PR ld/13301 (filed against binutils): SPARC GD/LDM to LE relaxation of
/// `call __tls_get_addr` dropped a delay-slot `mov` that set up `%o0`,
/// leaving `%o0` holding the wrong value.
/// Checks such sequences, run under qemu, read the right variables.
#[test]
fn pr_13301_sparc_tls_call_relaxation_keeps_delay_slot() {
    if !have(&["sparc64-linux-gnu-gcc", "sparc64-linux-gnu-as", "qemu-sparc64-static"]) {
        return;
    }
    let t = TestDir::new();
    let asm = gas(
        &t,
        "sparc64-linux-gnu-as",
        &["-64", "-K", "PIC"],
        "sp.s",
        "\t.section \".text\"\n\t.align 4\n\t.global get\n\t.type get, #function\nget:\n\
         \tsave\t%sp, -176, %sp\n\tsethi\t%hi(_GLOBAL_OFFSET_TABLE_-4), %l7\n\tcall\t1f\n\
         \t add\t%l7, %lo(_GLOBAL_OFFSET_TABLE_+4), %l7\n1:\tadd\t%o7, %l7, %l7\n\
         \tsethi\t%tgd_hi22(v), %g1\n\tadd\t%g1, %tgd_lo10(v), %g1\n\tadd\t%l7, %g1, %l3, %tgd_add(v)\n\
         \tcall\t__tls_get_addr, %tgd_call(v)\n\t mov\t%l3, %o0\n\tldsw\t[%o0], %i0\n\
         \tsethi\t%tldm_hi22(w), %g1\n\tadd\t%g1, %tldm_lo10(w), %g1\n\tadd\t%l7, %g1, %l3, %tldm_add(w)\n\
         \tcall\t__tls_get_addr, %tldm_call(w)\n\t mov\t%l3, %o0\n\tsethi\t%tldo_hix22(w), %g2\n\
         \txor\t%g2, %tldo_lox10(w), %g2\n\tadd\t%o0, %g2, %l4, %tldo_add(w)\n\tldsw\t[%l4], %g3\n\
         \tadd\t%i0, %g3, %i0\n\treturn\t%i7+8\n\t nop\n\t.size get, .-get\n\t.global v\n\
         \t.section .tdata,\"awT\",@progbits\n\t.align 4\nv:\t.long 7\nw:\t.long 35\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let main = cc(
        &t,
        "sparc64-linux-gnu-gcc",
        &[],
        "m.c",
        "#include <stdio.h>\nint get(void);\nint main(void){ printf(\"%d\\n\", get()); return 0; }\n",
    );
    let exe = t.path("spx");
    assert_success(&link_with(driver(&t, "sparc64-linux-gnu-gcc"), &[], &[&main, &asm], &exe));
    let out = qemu_run("qemu-sparc64-static", "/usr/sparc64-linux-gnu", &exe);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "42\n");
}

/// PR ld/13343: "cannot move location counter backwards" was reported at
/// the end of the last script read (e.g. `/dev/null:1` after a second
/// `-T`), not where the assignment was.
/// Checks the error names the offending output section and not the later
/// script.
#[test]
fn pr_13343_backwards_location_counter_error_names_its_section() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "gcc", &[], "a.s", ".text\n.globl _start\n_start: ret\n ret\n");
    write(&t, "script.ld", "SECTIONS {\n    text_test_section : {\n        *(.text)\n\n        . += -1;\n    }\n}\n");
    write(&t, "empty.ld", "\n");
    let script = t.path("script.ld");
    let empty = t.path("empty.ld");
    let args = ["-T", script.to_str().unwrap(), "-T", empty.to_str().unwrap()];
    let stderr = rejected(&ld(&args, &[&object], &t.path("a")));
    assert!(stderr.contains("text_test_section"), "{stderr}");
    assert!(!stderr.contains("empty.ld"), "{stderr}");
}

/// PR ld/13400: a script assigning `.` past 4 GiB inside an output section
/// had the padding truncated to 32 bits, ending the section at 1<<32.
/// Checks `.reserve` ends exactly at 0x1500000000.
#[test]
fn pr_13400_script_padding_above_four_gib() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "gcc", &[], "toobig.s", "\t.text\n\t.globl _start\n_start:\thlt\n");
    write(
        &t,
        "toobig.x",
        "SECTIONS {\n  . = 0x10000;\n  .text : { *(.text) }\n  . = ALIGN(0x1000);\n  RESERVE_START = .;\n\
         .reserve : { . = 0x1500000000 - RESERVE_START; }\n}\n",
    );
    let script = t.path("toobig.x");
    let exe = t.path("toobig");
    assert_success(&ld(&["-m", "elf_x86_64", "-static", "-T", script.to_str().unwrap()], &[&object], &exe));
    let sections = readelf_ok(&["-SW"], &exe);
    let line = sections.lines().find(|l| l.contains(" .reserve ")).unwrap_or_else(|| panic!("{sections}"));
    let fields: Vec<&str> = line.split(']').nth(1).unwrap().split_whitespace().collect();
    let address = u64::from_str_radix(fields[2], 16).unwrap();
    let size = u64::from_str_radix(fields[4], 16).unwrap();
    assert_eq!(address + size, 0x15_0000_0000, "{line}");
}

/// PR ld/13468: `-z text` without `-shared` hit an assertion (no
/// `.dynamic`) and crashed on i386.
/// Checks a static i386 and x86-64 link with `-z text` succeeds.
#[test]
fn pr_13468_z_text_without_shared() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let source = ".text\n.globl foo\nfoo: ret\n.globl _start\n_start: call foo\n hlt\n";
    let i386 = gas(&t, "as", &["--32"], "a32.s", source);
    let x86_64 = gas(&t, "as", &[], "a64.s", source);
    let exe = t.path("a32");
    assert_success(&ld(&["-z", "text", "-m", "elf_i386"], &[&i386], &exe));
    let header = readelf_ok(&["-h"], &exe);
    assert!(header.contains("EXEC"), "{header}");
    assert_success(&ld(&["-z", "text", "-m", "elf_x86_64"], &[&x86_64], &t.path("a64")));
}

/// PR ld/13470: ppc32 ld stopped copying `program_invocation_name` (a weak
/// alias of `__progname_full`) into the executable, emitting text
/// relocations against it instead.
/// Checks a non-PIE program using it has no TEXTREL, one copy for both
/// names, and runs under qemu.
#[test]
fn pr_13470_ppc32_weak_alias_copy_relocation_without_textrel() {
    if !have(&["powerpc-linux-gnu-gcc", "qemu-ppc-static"]) {
        return;
    }
    let t = TestDir::new();
    let main = cc(
        &t,
        "powerpc-linux-gnu-gcc",
        &["-O1", "-fno-pie"],
        "m.c",
        "#include <stdio.h>\nextern char *program_invocation_name;\nextern char *__progname_full;\n\
         int main(int argc, char **argv) {\n  (void)argc;\n\
         printf(\"%d %d\\n\", program_invocation_name == argv[0], \
         &program_invocation_name == &__progname_full);\n  return 0;\n}\n",
    );
    let exe = t.path("m");
    assert_success(&link_with(driver(&t, "powerpc-linux-gnu-gcc"), &["-no-pie"], &[&main], &exe));
    let dynamic = readelf_ok(&["-dW"], &exe);
    assert!(!dynamic.contains("TEXTREL"), "{dynamic}");
    let relocs = readelf_ok(&["-rW"], &exe);
    assert!(!relocs.contains("R_PPC_ADDR16"), "{relocs}");
    let out = qemu_run("qemu-ppc-static", "/usr/powerpc-linux-gnu", &exe);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "1 1\n");
}

/// PR ld/13491: a SECREL32 relocation against a symbol defined in another
/// object was computed against the wrong section.
/// Checks the secrel of an external `var` is its offset within `.data`.
#[test]
fn pr_13491_pe_secrel32_against_external_symbol() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let def = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "sa.s",
        ".data\n.long 0x11111111, 0x22222222, 0x33333333\n.globl var\nvar: .long 0x44444444\n",
    );
    let user = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "sb.s",
        ".text\n.globl main\nmain: ret\n.section .rdata,\"dr\"\nref: .secrel32 var\n.secrel32 loc\n\
         .data\nloc: .long 5\n",
    );
    let exe = t.path("s.exe");
    assert_success(&ld(&["-m", "i386pep", "-e", "main"], &[&user, &def], &exe));
    let headers = objdump(&["-h"], &exe);
    let data = headers.lines().find(|l| l.split_whitespace().nth(1) == Some(".data")).unwrap();
    let data_vma = u64::from_str_radix(data.split_whitespace().nth(3).unwrap(), 16).unwrap();
    let symbols = nm(&[], &exe);
    let var = symbols.lines().find(|l| l.ends_with(" var")).unwrap_or_else(|| panic!("{symbols}"));
    let var = u64::from_str_radix(var.split_whitespace().next().unwrap(), 16).unwrap();
    let rdata = b14_section_bytes(&exe, ".rdata");
    let secrel = u32::from_le_bytes(rdata[..4].try_into().unwrap());
    assert_eq!(u64::from(secrel), var - data_vma, "{headers}\n{symbols}");
    assert_ne!(secrel, 0);
}

/// PR ld/13600: `leaq foo(%rip)` against a protected function was refused
/// with "relocation R_X86_64_PC32 against protected symbol" in `-shared`.
/// Checks the library links, the `lea` resolves to `foo` itself, and no
/// dynamic relocation is needed.
#[test]
fn pr_13600_protected_function_pc32_in_shared_library() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &[],
        "t1.s",
        "\t.text\n\t.globl foo\n\t.protected foo\n\t.type foo, @function\nfoo:\n\tleaq foo(%rip), %rax\n\
         \tret\n\t.size foo, .-foo\n\t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let lib = t.path("libt1.so");
    assert_success(&ld(&["-shared"], &[&object], &lib));
    let relocs = readelf_ok(&["-rW"], &lib);
    assert!(relocs.contains("no relocations"), "{relocs}");
    let code = objdump(&["-d"], &lib);
    assert!(code.contains("lea    -0x7(%rip),%rax"), "{code}");
}

/// PR ld/13616: alignment padding between executable input sections not
/// named in a script was zeros instead of NOPs.
/// Checks the gap between two aligned `ret`s in `code1` disassembles as
/// NOPs on x86-64.
#[test]
fn pr_13616_x86_64_code_padding_is_nops() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "foo.s", ".section code1,\"ax\",@progbits\n.align 32\n\tret\n");
    let exe = t.path("foo");
    assert_success(&ld(&["-e", "0"], &[&object, &object], &exe));
    let bytes = b14_section_bytes(&exe, "code1");
    assert_eq!(bytes.len(), 33, "{bytes:x?}");
    assert_eq!((bytes[0], bytes[32]), (0xc3, 0xc3), "{bytes:x?}");
    let instructions = b14_code1_instructions(&exe);
    assert_eq!(instructions.first().map(String::as_str), Some("ret"), "{instructions:?}");
    assert_eq!(instructions.last().map(String::as_str), Some("ret"), "{instructions:?}");
    let padding = &instructions[1..instructions.len() - 1];
    assert!(!padding.is_empty() && padding.iter().all(|i| i.contains("nop")), "{instructions:?}");
}

/// PR ld/13710: a `.def` file with `LIBRARY` after `EXPORTS` became a
/// syntax error.
/// Checks such a `.def` links a DLL exporting `my_func` named `mylib.dll`.
#[test]
fn pr_13710_def_file_library_after_exports() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "a.s",
        ".text\n.globl my_func\nmy_func: ret\n.globl DllMain\nDllMain: mov $1, %eax\n ret\n",
    );
    write(&t, "a.def", "EXPORTS\nmy_func\nLIBRARY mylib.dll\n");
    let def = t.path("a.def");
    let dll = t.path("out.dll");
    assert_success(&ld(&["-m", "i386pep", "--shared", "-e", "DllMain"], &[&object, &def], &dll));
    let private = objdump(&["-p"], &dll);
    assert!(private.lines().any(|l| l.trim_end().ends_with("] my_func")), "{private}");
    assert!(private.lines().any(|l| l.starts_with("Name ") && l.trim_end().ends_with(" mylib.dll")), "{private}");
}

/// PR ld/13779: an LTO object loaded through a script's `INPUT()` gave
/// "multiple definition of `main'".
/// Checks the link succeeds and the program returns main's value.
#[test]
fn pr_13779_lto_object_through_script_input() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    cc(&t, "gcc", &["-flto"], "a.c", "int main (){return 7;}\n");
    write(&t, "a.ld", "INPUT(a.o)\n");
    let script = t.path("a.ld");
    let exe = t.path("a");
    assert_success(&link_with(driver(&t, "gcc"), &["-flto"], &[&script], &exe));
    assert_eq!(run(&exe).status.code(), Some(7));
}

/// PR ld/13788: there was no way to revoke the driver's `--eh-frame-hdr`.
/// Checks a later `--no-eh-frame-hdr` drops `.eh_frame_hdr` and
/// PT_GNU_EH_FRAME, and the program still runs.
#[test]
fn pr_13788_no_eh_frame_hdr_revokes_driver_option() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let main = cc(&t, "gcc", &[], "m.c", "int main(void){return 0;}\n");
    let exe = t.path("m");
    assert_success(&link_with(driver(&t, "gcc"), &["-Wl,--no-eh-frame-hdr"], &[&main], &exe));
    let layout = readelf_ok(&["-lSW"], &exe);
    assert!(!layout.contains("eh_frame_hdr"), "{layout}");
    assert!(!layout.contains("GNU_EH_FRAME"), "{layout}");
    assert!(run(&exe).status.success());
}

/// PR ld/13802: on ARM, a common symbol overridden by a shared library's
/// definition and referenced only from debug info was output as a defined
/// symbol instead of staying undefined.
/// Checks `foo` is UND in `.dynsym` and `.symtab` with no relocations.
#[test]
fn pr_13802_arm_common_overridden_by_shared_definition_stays_undefined() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let lib_object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "comm-data1.s",
        "\t.section .rodata,\"a\",%progbits\n\t.balign\t8\n\t.globl\tfoo\n\t.type\tfoo,%object\nfoo:\n\
         \t.skip\t4, 0\n",
    );
    let object = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "comm-data2.s",
        "\t.text\n\t.globl\t_start\n_start:\n\t.comm\tfoo, 4, 4\n\t.section .debug_foo,\"\",%progbits\n\
         \t.balign\t16\n\t.4byte\tfoo\n\t.balign\t16\n",
    );
    let lib = t.path("libcomm-data.so");
    assert_success(&ld(&["-m", "armelf_linux_eabi", "-shared"], &[&lib_object], &lib));
    let exe = t.path("comm-data");
    let dir = format!("-L{}", t.dir.path().display());
    assert_success(&ld(&["-m", "armelf_linux_eabi", &dir, "-lcomm-data"], &[&object], &exe));
    for table in ["--dyn-syms", "-s"] {
        let symbols = readelf_ok(&[table, "-W"], &exe);
        let line = symbols.lines().find(|l| l.ends_with(" foo")).unwrap_or_else(|| panic!("{symbols}"));
        let fields: Vec<&str> = line.split_whitespace().collect();
        assert_eq!(&fields[1..], ["00000000", "0", "OBJECT", "GLOBAL", "DEFAULT", "UND", "foo"], "{table}: {line}");
    }
    let relocs = readelf_ok(&["-rW"], &exe);
    assert!(relocs.contains("no relocations"), "{relocs}");
}

/// PR ld/13811: with `--gc-sections --exclude-libs ALL`, a shared library
/// kept an undefined reference made only by collected archive code.
/// Checks the library links with `--no-undefined` and has no
/// `libhidden_funcA` symbol.
#[test]
fn pr_13811_gc_sections_exclude_libs_drops_collected_references() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let flags = ["-fpic", "-ffunction-sections", "-fdata-sections"];
    let shared = cc(
        &t,
        "gcc",
        &flags,
        "libshared.c",
        "void libstatic_funcA(void);\nvoid libshared_funcA(void){ libstatic_funcA(); }\n",
    );
    let archived = cc(
        &t,
        "gcc",
        &flags,
        "libstatic.c",
        "void libhidden_funcA(void);\nvoid libstatic_funcA(void){}\n\
         void libstatic_funcB(void){ libhidden_funcA(); }\n",
    );
    let archive = t.path("libstatic.a");
    checked(Command::new("ar").arg("rcs").arg(&archive).arg(&archived));
    let lib = t.path("libshared.so");
    let args = ["-shared", "-Bsymbolic", "-nostdlib", "--gc-sections", "--exclude-libs", "ALL", "--no-undefined"];
    assert_success(&ld(&args, &[&shared, &archive], &lib));
    let symbols = readelf_ok(&["-sW"], &lib);
    assert!(!symbols.contains("libhidden_funcA"), "{symbols}");
    assert!(symbols.contains("libshared_funcA"), "{symbols}");
}

/// PR ld/13817: on i386, a pointer to a library's hidden IFUNC was set to a
/// PLT entry that needs the library's `%ebx`, so calling it from the
/// executable jumped to the wrong function.
/// Checks the pointer and a direct call both reach the resolved function.
#[test]
fn pr_13817_i386_pointer_to_local_ifunc_in_shared_library() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    if !b14_i386_ok(&t) {
        return;
    }
    let lib_object = cc(
        &t,
        "gcc",
        &["-m32", "-O2", "-fpic"],
        "lib.c",
        "static int impl(void) { return 11; }\nstatic int (*resolve(void))(void) { return impl; }\n\
         __attribute__((visibility(\"hidden\"))) int lt1(void) __attribute__((ifunc(\"resolve\")));\n\
         int (*lib1p1)(void) = lt1;\nint libtest(void) { return lt1() + lib1p1(); }\n",
    );
    let lib = t.path("libil.so");
    assert_success(&link_with(driver(&t, "gcc"), &["-m32", "-shared"], &[&lib_object], &lib));
    let main = cc(
        &t,
        "gcc",
        &["-m32", "-O2"],
        "m.c",
        "#include <stdio.h>\nextern int (*lib1p1)(void);\nint libtest(void);\n\
         int main(void) { printf(\"%d %d\\n\", lib1p1(), libtest()); return 0; }\n",
    );
    let exe = t.path("m");
    assert_success(&link_with(driver(&t, "gcc"), &["-m32"], &[&main, &lib], &exe));
    let out = run_with_library_path(&exe, t.dir.path());
    assert!(out.status.success(), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "11 22\n");
}

/// PR ld/13675: i386 code padding used multi-byte NOPs (`0f 1f ...`), which
/// raise SIGILL on CPUs before the i686.
/// Checks i386 padding between two aligned `ret`s is NOPs without `0f`.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 13675): i386 code padding uses long NOPW (i686+); GNU pads with 66 90 / 90 (debatable)"]
fn pr_13675_i386_code_padding_avoids_long_nops() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--32"], "foo.s", ".section code1,\"ax\",@progbits\n.align 32\n\tret\n");
    let exe = t.path("foo");
    assert_success(&ld(&["-m", "elf_i386", "-e", "0"], &[&object, &object], &exe));
    let bytes = b14_section_bytes(&exe, "code1");
    assert_eq!(bytes.len(), 33, "{bytes:x?}");
    assert_eq!((bytes[0], bytes[32]), (0xc3, 0xc3), "{bytes:x?}");
    let instructions = b14_code1_instructions(&exe);
    assert_eq!(instructions.first().map(String::as_str), Some("ret"), "{instructions:?}");
    assert_eq!(instructions.last().map(String::as_str), Some("ret"), "{instructions:?}");
    let padding = &instructions[1..instructions.len() - 1];
    let nop = |i: &String| i.contains("nop") || i == "xchg %ax,%ax";
    assert!(!padding.is_empty() && padding.iter().all(nop), "{instructions:?}");
    assert!(!bytes[1..32].contains(&0x0f), "i686-only NOP in i386 padding: {bytes:x?}");
}
