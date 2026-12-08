//! Batch b15: GNU ld PRs 13867-14904.

use super::*;

/// One `readelf -SW` row: address, file offset and size.
struct B15Section {
    addr: u64,
    offset: u64,
    size: u64,
}

/// The section `name` of `file`, from `readelf -SW`.
fn b15_section(file: &Path, name: &str) -> Option<B15Section> {
    let listing = tool_stdout("readelf", &["-SW"], file);
    listing.lines().find_map(|line| {
        let (_, rest) = line.split_once(']')?;
        let words: Vec<&str> = rest.split_whitespace().collect();
        if words.first() != Some(&name) || words.len() < 9 {
            return None;
        }
        let hex = |word: &str| u64::from_str_radix(word, 16).unwrap();
        Some(B15Section { addr: hex(words[2]), offset: hex(words[3]), size: hex(words[4]) })
    })
}

/// [`b15_section`], which must exist.
#[track_caller]
fn b15_section_ok(file: &Path, name: &str) -> B15Section {
    b15_section(file, name).unwrap_or_else(|| panic!("no {name} in {}", file.display()))
}

/// The value of symbol `name` in `nm` output.
#[track_caller]
fn b15_nm_value(listing: &str, name: &str) -> u64 {
    let line = listing.lines().find(|l| l.split_whitespace().nth(2) == Some(name));
    let line = line.unwrap_or_else(|| panic!("no {name} in:\n{listing}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// The `(VirtAddr, MemSiz)` of the program header of type `kind`, from
/// `readelf -lW`.
fn b15_segment(listing: &str, kind: &str) -> Option<(u64, u64)> {
    let line = listing.lines().find(|l| l.split_whitespace().next() == Some(kind))?;
    let words: Vec<&str> = line.split_whitespace().collect();
    let hex = |word: &str| u64::from_str_radix(word.trim_start_matches("0x"), 16).unwrap();
    Some((hex(words[2]), hex(words[5])))
}

/// The value of dynamic tag `tag` (e.g. `(JMPREL)`) from `readelf -dW`.
#[track_caller]
fn b15_dynamic_tag(listing: &str, tag: &str) -> u64 {
    let line = listing.lines().find(|l| l.contains(tag)).unwrap_or_else(|| panic!("no {tag} in:\n{listing}"));
    let value = line.split(tag).nth(1).unwrap().split_whitespace().next().unwrap();
    match value.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16).unwrap(),
        None => value.parse().unwrap(),
    }
}

/// PR ld/13909: when the only `.eh_frame` contents were linker-made (the
/// PLT's FDE), `.eh_frame_hdr` lacked its search table and was too long.
/// Checks an i386 shared library's header counts every FDE, the PLT's
/// included, and is exactly as long as its table.
#[test]
fn pr_13909_eh_frame_hdr_table_counts_plt_fde() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--32"],
        "bar.s",
        ".text\n.globl bar\n.type bar,@function\nbar:\n.cfi_startproc\n call foo@PLT\n ret\n.cfi_endproc\n",
    );
    let lib = t.path("libbar.so");
    assert_success(&ld(&["-m", "elf_i386", "-shared", "--eh-frame-hdr"], &[&object], &lib));
    let frames = tool_stdout("readelf", &["-wf"], &lib);
    let fdes = frames.lines().filter(|l| l.contains(" FDE ")).count() as u64;
    let plt = b15_section_ok(&lib, ".plt");
    assert!(frames.contains(&format!("pc={:08x}..", plt.addr)), "no FDE for .plt at {:#x}:\n{frames}", plt.addr);
    let hdr = b15_section_ok(&lib, ".eh_frame_hdr");
    let bytes = std::fs::read(&lib).unwrap();
    let data = &bytes[hdr.offset as usize..(hdr.offset + hdr.size) as usize];
    assert_eq!((data[0], data[3]), (1, 0x3b), "version / table encoding: {data:02x?}");
    let count = u32::from_le_bytes(data[8..12].try_into().unwrap()) as u64;
    assert_eq!(count, fdes, "fde_count vs readelf -wf:\n{frames}");
    assert_eq!(hdr.size, 12 + 8 * count, "{data:02x?}");
}

/// PR ld/13990: `--gc-sections --shared` with a version script hiding
/// everything hit a BFD assertion when the only other PLT reference to a
/// forced-local function was in a collected section.
/// Checks the link succeeds, `gcdfn` is collected, and `_start` calls
/// `hidfn` directly with no PLT.
#[test]
fn pr_13990_gc_forced_local_plt_reference() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let as_arm = "arm-linux-gnueabihf-as";
    let main = gas(
        &t,
        as_arm,
        &[],
        "main.s",
        "\t.text\n\t.globl _start\n\t.type _start, %function\n_start:\n\tstr lr, [sp, #-4]!\n\tbl hidfn(PLT)\n\
         \tldmfd sp!, {pc}\n\t.size _start, . - _start\n",
    );
    let gcd = gas(
        &t,
        as_arm,
        &[],
        "gcdfn.s",
        "\t.text\n\t.globl gcdfn\n\t.type gcdfn, %function\ngcdfn:\n\tstr lr, [sp, #-4]!\n\tbl hidfn(PLT)\n\
         \tldmfd sp!, {pc}\n\t.size gcdfn, . - gcdfn\n",
    );
    let hid = gas(
        &t,
        as_arm,
        &[],
        "hidfn.s",
        "\t.text\n\t.globl hidfn\n\t.hidden hidfn\n\t.type hidfn, %function\nhidfn:\n\tldmfd sp!, {pc}\n\
         \t.size hidfn, . - hidfn\n",
    );
    write(&t, "hideall.ld", "NS { local: *; };\n");
    let script = t.path("hideall.ld");
    let lib = t.path("gc-hidden-1.so");
    let args = ["-m", "armelf_linux_eabi", "--gc-sections", "--shared", "--version-script", script.to_str().unwrap()];
    let out = ld(&args, &[&main, &gcd, &hid], &lib);
    let stderr = assert_success(&out);
    assert!(!stderr.contains("assert"), "{stderr}");
    assert!(b15_section(&lib, ".plt").is_none(), "{}", tool_stdout("readelf", &["-SW"], &lib));
    let symbols = nm(&[], &lib);
    assert!(!symbols.contains("gcdfn"), "{symbols}");
    let start = b15_nm_value(&symbols, "_start");
    let hidfn = b15_nm_value(&symbols, "hidfn");
    // `bl` at _start+4 with imm24 = (hidfn - (_start + 4) - 8) / 4.
    let text = b15_section_ok(&lib, ".text");
    let bytes = std::fs::read(&lib).unwrap();
    let at = (text.offset + start + 4 - text.addr) as usize;
    let insn = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
    let imm = ((hidfn.wrapping_sub(start + 12) / 4) & 0x00ff_ffff) as u32;
    assert_eq!(insn, 0xeb00_0000 | imm, "bl {insn:#010x}; _start {start:#x} hidfn {hidfn:#x}");
}

/// PR ld/13991: symbols imported with `--just-symbols=EXE` were reported as
/// undefined when a linker script expression used them (powerpc-rtems
/// bootloader link with `-b binary`).
/// Checks script assignments from just-symbols values get those values.
#[test]
fn pr_13991_just_symbols_usable_in_script_expressions() {
    if !have(&["powerpc-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let hello = gas(
        &t,
        "powerpc-linux-gnu-as",
        &[],
        "hello.s",
        ".text\n.globl __rtems_start\n__rtems_start:\n nop\n.globl other\nother:\n blr\n",
    );
    let exe = t.path("hello.exe");
    assert_success(&ld(&["-m", "elf32ppc", "-Ttext=0x10000", "-e", "__rtems_start"], &[&hello], &exe));
    let boot = gas(&t, "powerpc-linux-gnu-as", &[], "boot.s", ".text\n.globl start\nstart:\n nop\n");
    write(&t, "rtems.gz", "blob");
    write(
        &t,
        "boot.lds",
        "OUTPUT_FORMAT(\"elf32-powerpc\")\nSECTIONS {\n .text 0x100000 : { *(.text) }\n .data : { *(.data) }\n\
         rtems_entry = __rtems_start;\n other_entry = other + 4;\n}\n",
    );
    let script = t.path("boot.lds");
    let just = format!("--just-symbols={}", exe.display());
    let blob = t.path("rtems.gz");
    let out = t.path("hello.ralf");
    let (blob, script) = (blob.to_str().unwrap(), script.to_str().unwrap());
    let args = ["-m", "elf32ppc", just.as_str(), "-b", "binary", blob, "-T", script];
    assert_success(&ld(&args, &[&boot], &out));
    let symbols = nm(&[], &out);
    assert_eq!(b15_nm_value(&symbols, "rtems_entry"), 0x10000, "{symbols}");
    assert_eq!(b15_nm_value(&symbols, "other_entry"), 0x10008, "{symbols}");
}

/// PR ld/14105: the PLT got no `.eh_frame` FDE when the first input had no
/// `.eh_frame` of its own (`ld -shared dummy.o x.o`).
/// Checks x86-64 and i386 shared libraries get an FDE covering `.plt`.
#[test]
fn pr_14105_plt_fde_when_first_input_has_no_eh_frame() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let source = ".text\n.globl bar\n.type bar,@function\nbar:\n.cfi_startproc\n call foo@PLT\n ret\n.cfi_endproc\n\
                  .section .note.GNU-stack,\"\",@progbits\n";
    for (flag, emulation, width) in [("--64", "elf_x86_64", 16), ("--32", "elf_i386", 8)] {
        let dummy = gas(&t, "as", &[flag], &format!("dummy{width}.s"), ".section .note.GNU-stack,\"\",@progbits\n");
        let x = gas(&t, "as", &[flag], &format!("x{width}.s"), source);
        let lib = t.path(&format!("y{width}.so"));
        assert_success(&ld(&["-m", emulation, "-shared"], &[&dummy, &x], &lib));
        let plt = b15_section_ok(&lib, ".plt");
        let frames = tool_stdout("readelf", &["-wf"], &lib);
        let wanted = format!("pc={:0width$x}..", plt.addr, width = width);
        assert!(frames.contains(&wanted), "{emulation}: no FDE for .plt ({wanted}):\n{frames}");
    }
}

/// PR ld/14158: ppc64's linker-made `.eh_frame` for its stubs left a zero
/// terminator in the middle of `.eh_frame`, hiding the FDEs after it.
/// Checks a big-endian ppc64 `-shared -fexceptions` library has one zero
/// terminator, at the very end of `.eh_frame`.
#[test]
fn pr_14158_ppc64_eh_frame_terminator_only_at_end() {
    if !have(&["powerpc64-linux-gnu-gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "hello.c", "#include <stdio.h>\nint main(void) { puts(\"hi\"); return 0; }\n");
    let lib = t.path("hello.so");
    let mut command = driver(&t, "powerpc64-linux-gnu-gcc");
    command.args(["-fpic", "-fexceptions", "-shared", "hello.c", "-o"]).arg(&lib);
    output_ok(&mut command, "powerpc64-linux-gnu-gcc");
    let frames = tool_stdout("readelf", &["-wf"], &lib);
    let zeros: Vec<&str> = frames.lines().filter(|l| l.contains("ZERO terminator")).collect();
    assert_eq!(zeros.len(), 1, "{frames}");
    let offset = u64::from_str_radix(zeros[0].split_whitespace().next().unwrap(), 16).unwrap();
    assert_eq!(offset + 4, b15_section_ok(&lib, ".eh_frame").size, "{frames}");
    assert!(frames.lines().filter(|l| l.contains(" FDE ")).count() >= 2, "{frames}");
}

/// PR ld/14189: ARM `--gc-sections --exclude-libs ALL -shared` hit a BFD
/// assertion on PLT refcounts of archive functions made local.
/// Checks the link succeeds without a PLT, exporting only `t`.
#[test]
fn pr_14189_arm_gc_sections_exclude_libs_local_plt_calls() {
    if !have(&["arm-linux-gnueabihf-as", "arm-linux-gnueabihf-ar"]) {
        return;
    }
    let t = TestDir::new();
    let func = |name: &str, body: &str| {
        format!(
            "\t.section .text.{name},\"ax\",%progbits\n\t.align 2\n\t.global {name}\n\t.type {name}, %function\n\
             {name}:\n{body}\t.size {name}, .-{name}\n"
        )
    };
    let call = |callee: &str| {
        format!("\tstmfd sp!, {{fp, lr}}\n\tadd fp, sp, #4\n\tbl {callee}(PLT)\n\tldmfd sp!, {{fp, pc}}\n")
    };
    let as_arm = "arm-linux-gnueabihf-as";
    let test = gas(&t, as_arm, &["-march=armv4"], "test.s", &func("t", &call("t3")));
    let leaf = "\tstr fp, [sp, #-4]!\n\tadd fp, sp, #0\n\tadd sp, fp, #0\n\tldmfd sp!, {fp}\n\tmov pc, lr\n";
    let test1 = format!("{}{}", func("t1", leaf), func("t2", &call("t1")));
    let test1 = gas(&t, as_arm, &["-march=armv4"], "test1.s", &test1);
    let test2 = gas(&t, as_arm, &["-march=armv4"], "test2.s", &func("t3", &call("t1")));
    for (lib, object) in [("libtest1.a", &test1), ("libtest2.a", &test2)] {
        checked(Command::new("arm-linux-gnueabihf-ar").arg("rc").arg(t.path(lib)).arg(object));
    }
    let out = t.path("libtest.so");
    let dir = format!("-L{}", t.dir.path().display());
    let args = ["-m", "armelf_linux_eabi", "-X", "--gc-sections", "--exclude-libs", "ALL", "-shared"];
    let mut command = gnu();
    command.args(args).arg("-o").arg(&out).arg(&test).args([dir.as_str(), "-ltest2", "-ltest1"]);
    let stderr = assert_success(&command.output().unwrap());
    assert!(!stderr.contains("assert"), "{stderr}");
    assert!(b15_section(&out, ".plt").is_none(), "{}", tool_stdout("readelf", &["-SW"], &out));
    let dynamic = nm(&["-D", "--defined-only"], &out);
    let exported: Vec<&str> = dynamic.lines().filter_map(|l| l.split_whitespace().nth(2)).collect();
    assert_eq!(exported, ["t"], "{dynamic}");
    let symbols = nm(&[], &out);
    assert!(symbols.contains(" t1\n") && symbols.contains(" t3\n") && !symbols.contains(" t2\n"), "{symbols}");
}

/// PR ld/14207: `-z relro -z now -shared` could turn the GNU_RELRO program
/// header into a NULL one when RELRO ended inside a page.
/// Checks GNU_RELRO is present, non-empty and covers `.got`, with no NULL
/// program header.
#[test]
fn pr_14207_relro_now_keeps_gnu_relro_header() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &["--64"],
        "pr14207.s",
        "\t.section .ctors, \"aw\"\n\t.space 0x10, 1\n\t.section .dtors, \"aw\"\n\t.space 0x10, 2\n\
         \t.section .jcr, \"aw\"\n\t.space 0x8, 3\n\t.section .data.rel.ro\n\t.p2align 4\n\t.space 0x20, 3\n\
         \t.section .dynamic\n\t.space 0xb0, 2\n\t.section .got\n\t.space 0x2a8, 4\n\t.bss\n\t.zero 0x840\n",
    );
    let lib = t.path("pr14207.so");
    let args =
        ["-m", "elf_x86_64", "-shared", "-z", "relro", "-z", "now", "--hash-style=sysv", "-z", "noseparate-code"];
    assert_success(&ld(&args, &[&object], &lib));
    let headers = tool_stdout("readelf", &["-lW"], &lib);
    let table = headers.split("Section to Segment").next().unwrap();
    assert!(!table.lines().any(|l| l.split_whitespace().next() == Some("NULL")), "{headers}");
    let (start, size) = b15_segment(&headers, "GNU_RELRO").unwrap_or_else(|| panic!("{headers}"));
    assert!(size > 0, "{headers}");
    let got = b15_section_ok(&lib, ".got");
    assert!(start <= got.addr && got.addr + got.size <= start + size, "{headers}");
}

/// PR ld/14215: `DATA_SEGMENT_RELRO_END (12, .)` assumed `.got.plt` follows
/// `.got`, so without a PLT the RELRO segment swallowed the start of
/// `.data`.
/// Checks x86-64 and i386 `-z relro -shared` libraries keep `.data` out of
/// GNU_RELRO while covering `.got`.
#[test]
fn pr_14215_relro_excludes_data_without_got_plt() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    for (flag, emulation, data) in [("--64", "elf_x86_64", 24), ("--32", "elf_i386", 12)] {
        let source = format!("\t.section .got\n\t.space 0x2a8, 4\n\t.data\n\t.zero {data}\n");
        let object = gas(&t, "as", &[flag], &format!("pr14215{data}.s"), &source);
        let lib = t.path(&format!("pr14215{data}.so"));
        assert_success(&ld(&["-m", emulation, "-shared", "-z", "relro"], &[&object], &lib));
        let headers = tool_stdout("readelf", &["-lW"], &lib);
        let (start, size) = b15_segment(&headers, "GNU_RELRO").unwrap_or_else(|| panic!("{headers}"));
        let got = b15_section_ok(&lib, ".got");
        let data = b15_section_ok(&lib, ".data");
        assert!(start <= got.addr && got.addr + got.size <= start + size, "{emulation}: .got\n{headers}");
        assert!(data.addr >= start + size, "{emulation}: .data at {:#x} in RELRO\n{headers}", data.addr);
    }
}

/// PR ld/14339: with `__declspec(dllimport)` only `__imp_` of a delay-import
/// library member was referenced, and the member's stub code was dropped,
/// leaving the IAT slot pointing at garbage.
/// Checks an x86-64 PE link's delay IAT slot holds the stub's lazy entry
/// (`foo + 6`).
#[test]
fn pr_14339_pe_delay_import_slot_points_at_stub() {
    if !have(&["x86_64-w64-mingw32-as", "x86_64-w64-mingw32-dlltool"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "foo.def", "LIBRARY foo.dll\nEXPORTS\nfoo\n");
    let delay = t.path("libfoo_delay.a");
    checked(Command::new("x86_64-w64-mingw32-dlltool").arg("-d").arg(t.path("foo.def")).arg("-y").arg(&delay));
    let start = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "start.s",
        ".text\n.globl start\nstart:\n call *__imp_foo(%rip)\n ret\n\
         .globl __delayLoadHelper2\n__delayLoadHelper2:\n ret\n",
    );
    let exe = t.path("d.exe");
    assert_success(&ld(&["-m", "i386pep", "-e", "start"], &[&start, &delay], &exe));
    let symbols = nm(&[], &exe);
    let foo = b15_nm_value(&symbols, "foo");
    let slot = b15_nm_value(&symbols, "__imp_foo");
    let sections = objdump(&["-h"], &exe);
    let (vma, offset) = sections
        .lines()
        .filter_map(|l| {
            let w: Vec<&str> = l.split_whitespace().collect();
            let hex = |s: &str| u64::from_str_radix(s, 16).ok();
            if w.len() < 7 {
                return None;
            }
            Some((hex(w[3])?, hex(w[2])?, hex(w[5])?))
        })
        .find(|&(vma, size, _)| vma <= slot && slot + 8 <= vma + size)
        .map(|(vma, _, offset)| (vma, offset))
        .unwrap_or_else(|| panic!("no section holds {slot:#x}:\n{sections}"));
    let bytes = std::fs::read(&exe).unwrap();
    let at = (offset + slot - vma) as usize;
    let value = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
    assert_eq!(value, foo + 6, "slot {slot:#x}; foo {foo:#x}\n{symbols}");
}

/// PR ld/14357: PE links printed "Creating library file: ..." for every
/// `--out-implib`, even without `--verbose`.
/// Checks an x86-64 DLL link with `--out-implib` is silent and writes the
/// import library.
#[test]
fn pr_14357_out_implib_is_quiet_without_verbose() {
    if !have(&["x86_64-w64-mingw32-as", "x86_64-w64-mingw32-nm"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "pe.s",
        ".text\n.globl foo\nfoo:\n ret\n.section .drectve\n.ascii \" -export:foo\"\n",
    );
    let implib = t.path("libpe.dll.a");
    let dll = t.path("pe.dll");
    let mut command = gnu();
    command.args(["-m", "i386pep", "--shared", "-e", "0", "--out-implib"]).arg(&implib).arg(&object);
    let out = link_with(command, &[], &[], &dll);
    let stderr = assert_success(&out);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(!stderr.contains("Creating library") && !stdout.contains("Creating library"), "{stdout}{stderr}");
    let symbols = tool_stdout("x86_64-w64-mingw32-nm", &[], &implib);
    assert!(symbols.contains("__imp_foo"), "{symbols}");
}

/// PR ld/14397: an ARM dynamic link with a linker script lacking `.rel.plt`
/// hit an assertion and crashed.
/// Checks the link succeeds and DT_JMPREL/DT_PLTRELSZ describe the
/// `R_ARM_JUMP_SLOT` for `lib_func1`.
#[test]
fn pr_14397_arm_script_without_rel_plt() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let as_arm = "arm-linux-gnueabihf-as";
    let app = gas(
        &t,
        as_arm,
        &[],
        "arm-app.s",
        "\t.text\n\t.globl _start\n_start:\n\tmov ip, sp\n\tstmdb sp!, {r11, ip, lr, pc}\n\tbl app_func\n\
         \tldmia sp, {r11, sp, lr}\n\tbx lr\n\t.globl app_func\napp_func:\n\tmov ip, sp\n\
         \tstmdb sp!, {r11, ip, lr, pc}\n\tbl lib_func1\n\tldmia sp, {r11, sp, lr}\n\tbx lr\n\
         \t.globl app_func2\napp_func2:\n\tbx lr\n\t.data\n\t.long data_obj\n",
    );
    let lib = gas(
        &t,
        as_arm,
        &[],
        "arm-lib.s",
        "\t.text\n\t.globl lib_func1\n\t.type lib_func1, %function\nlib_func1:\n\tmov ip, sp\n\
         \tstmdb sp!, {r11, ip, lr, pc}\n\tbl app_func2\n\tldmia sp, {r11, sp, lr}\n\tbx lr\n\
         \t.size lib_func1, . - lib_func1\n\t.data\n\t.globl data_obj\n\t.type data_obj, %object\n\
         data_obj:\n\t.long 0\n\t.size data_obj, . - data_obj\n",
    );
    let so = t.path("arm-lib.so");
    assert_success(&ld(&["-m", "armelf_linux_eabi", "-shared"], &[&lib], &so));
    write(
        &t,
        "no-rel-plt.ld",
        "ENTRY(_start)\nSECTIONS\n{\n  . = 0x8000 + SIZEOF_HEADERS;\n  .interp : { *(.interp) }\n\
         .hash : { *(.hash) }\n  .dynsym : { *(.dynsym) }\n  .dynstr : { *(.dynstr) }\n\
         .rel.dyn : { *(.rel.dyn) *(.rel.data .rel.data.*) *(.rel.bss) }\n  .plt : { *(.plt) }\n\
         .text : { *(.text) }\n  . = ALIGN(0x1000);\n  .dynamic : { *(.dynamic) }\n\
         .got : { *(.got.plt) *(.got) }\n  .data : { *(.data) }\n  .bss : { *(.dynbss) *(.bss) }\n}\n",
    );
    let script = t.path("no-rel-plt.ld");
    let exe = t.path("arm-app");
    let out = ld(&["-m", "armelf_linux_eabi", "-T", script.to_str().unwrap()], &[&app, &so], &exe);
    no_crash(&out);
    assert_success(&out);
    let dynamic = tool_stdout("readelf", &["-dW"], &exe);
    let jmprel = b15_dynamic_tag(&dynamic, "(JMPREL)");
    assert_eq!(b15_dynamic_tag(&dynamic, "(PLTRELSZ)"), 8, "{dynamic}");
    let relocs = tool_stdout("readelf", &["-rW"], &exe);
    let block = relocs.split("Relocation section").find(|b| b.contains("R_ARM_JUMP_SLOT"));
    let block = block.unwrap_or_else(|| panic!("{relocs}"));
    assert!(block.contains("lib_func1"), "{relocs}");
    let name = block.split('\'').nth(1).unwrap();
    let section = b15_section_ok(&exe, name);
    assert!(section.addr <= jmprel && jmprel + 8 <= section.addr + section.size, "{dynamic}\n{relocs}");
    let bytes = std::fs::read(&exe).unwrap();
    let at = (section.offset + jmprel - section.addr) as usize;
    let info = u32::from_le_bytes(bytes[at + 4..at + 8].try_into().unwrap());
    assert_eq!(info & 0xff, 22, "entry at DT_JMPREL is not R_ARM_JUMP_SLOT\n{relocs}");
}

/// PR ld/14464: on ppc64 ELFv1, a script alias `y = x` placed in `.opd`
/// made calls to `y` branch to the descriptor instead of `x`'s code.
/// Checks a big-endian ppc64 program calling both `x` and its alias runs.
#[test]
fn pr_14464_ppc64_opd_script_alias_call() {
    if !have(&["powerpc64-linux-gnu-gcc", "qemu-ppc64-static"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "t_main.c",
        "#include <stdio.h>\nextern void x (void);\nextern void y (void);\nint main (void) {\n\
         setvbuf (stdout, 0, _IONBF, 0);\n  printf (\"about to call x\\n\");\n  x ();\n\
         printf (\"about to call y\\n\");\n  y ();\n  return 0;\n}\n",
    );
    write(&t, "x.c", "#include <stdio.h>\nvoid x (void) { printf (\"  in x\\n\"); }\n");
    write(&t, "y.ldscript", "SECTIONS\n{\n  .opd : { y = x ; }\n}\n");
    let exe = t.path("t_main");
    let mut command = driver(&t, "powerpc64-linux-gnu-gcc");
    command.args(["-mabi=elfv1", "t_main.c", "x.c", "y.ldscript", "-o"]).arg(&exe);
    output_ok(&mut command, "powerpc64-linux-gnu-gcc");
    let ran = qemu_run("qemu-ppc64-static", "/usr/powerpc64-linux-gnu", &exe);
    assert!(ran.status.success(), "{ran:?}");
    let stdout = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(stdout, "about to call x\n  in x\nabout to call y\n  in x\n");
}

/// PR ld/14788: a static s390x link with a local IFUNC (`.quad foo` in
/// `.data`) crashed the linker.
/// Checks the link gives an `R_390_IRELATIVE` to the resolver and `.data`
/// holds the address of an executable PLT stub, not the resolver.
#[test]
fn pr_14788_s390x_static_local_ifunc() {
    if !have(&["s390x-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "s390x-linux-gnu-as",
        &[],
        "test.s",
        ".text\n.type foo,%gnu_indirect_function\nfoo:\n\tbr %r14\n.globl _start\n_start:\n\tbr %r14\n\
         .data\n.quad foo\n",
    );
    let exe = t.path("test");
    let out = ld(&["-m", "elf64_s390"], &[&object], &exe);
    no_crash(&out);
    assert_success(&out);
    let foo = b15_nm_value(&nm(&[], &exe), "foo");
    let relocs = tool_stdout("readelf", &["-rW"], &exe);
    let line = relocs.lines().find(|l| l.contains("R_390_IRELATIVE")).unwrap_or_else(|| panic!("{relocs}"));
    let addend = u64::from_str_radix(line.split_whitespace().last().unwrap(), 16).unwrap();
    assert_eq!(addend, foo, "{relocs}");
    let data = b15_section_ok(&exe, ".data");
    let bytes = std::fs::read(&exe).unwrap();
    let at = data.offset as usize;
    let pointer = u64::from_be_bytes(bytes[at..at + 8].try_into().unwrap());
    assert_ne!(pointer, foo, ".data points at the resolver");
    let listing = tool_stdout("readelf", &["-SW"], &exe);
    let in_exec = listing.lines().filter_map(|l| l.split_once(']')).any(|(_, rest)| {
        let w: Vec<&str> = rest.split_whitespace().collect();
        let hex = |s: &str| u64::from_str_radix(s, 16).unwrap_or(0);
        w.len() >= 10 && w[6].contains('X') && hex(w[2]) <= pointer && pointer < hex(w[2]) + hex(w[4])
    });
    assert!(in_exec, "{pointer:#x} is not in executable code:\n{listing}");
}

/// PR ld/14814: after `ld -r a.o c.o`, linking the result with `b.o` gave
/// "relocation truncated to fit: R_ARM_CALL" instead of adding veneers for
/// the out-of-range `bl`s.
/// Checks the final ARM program runs and both calls return.
#[test]
fn pr_14814_arm_farcall_veneers_after_relocatable_link() {
    if !have(&["arm-linux-gnueabihf-as", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let as_arm = "arm-linux-gnueabihf-as";
    let a = gas(
        &t,
        as_arm,
        &[],
        "a.s",
        " .global _start\n .text\n .type _start,%function\n_start:\n bl bar_b\n bl bar_c\n mov r7, #1\n svc #0\n",
    );
    let b = gas(&t, as_arm, &[], "b.s", ".global bar_b\n.type bar_b,%function\nbar_b:\n mov r0, #3\n bx lr\n");
    let c = gas(
        &t,
        as_arm,
        &[],
        "c.s",
        " .global bar_c\n .space 0x02000008\n.type bar_c,%function\nbar_c:\n add r0, r0, #4\n bx lr\n",
    );
    let ac = t.path("ac.o");
    assert_success(&ld(&["-m", "armelf_linux_eabi", "-r"], &[&a, &c], &ac));
    let exe = t.path("acb");
    assert_success(&ld(&["-m", "armelf_linux_eabi"], &[&ac, &b], &exe));
    let ran = Command::new("qemu-arm-static").arg(&exe).output().unwrap();
    assert_eq!(ran.status.code(), Some(7), "{ran:?}");
}

/// PR ld/14851: on MinGW, calls to weak aliases of static functions were
/// mis-relocated (both went to the first alias), and overriding them with
/// strong definitions crashed.
/// Checks x86-64 PE calls reach the weak defaults alone, and the strong
/// definitions when linked in either order.
#[test]
fn pr_14851_pe_weak_alias_calls() {
    if !have(&["x86_64-w64-mingw32-gcc", "x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let gcc = "x86_64-w64-mingw32-gcc";
    let g1 = cc(&t, gcc, &["-O0"], "g1.c", "int f(void) { return 82; }\nint g(void) { return 83; }\n");
    let g2 = cc(
        &t,
        gcc,
        &["-O0"],
        "g2.c",
        "static int weak_f(void) { return 42; }\nstatic int weak_g(void) { return 43; }\n\
         int f(void) __attribute__((__weak__, __alias__(\"weak_f\")));\n\
         int g(void) __attribute__((__weak__, __alias__(\"weak_g\")));\n\
         int run(void) { return f() * 100 + g(); }\n",
    );
    let start = gas(&t, "x86_64-w64-mingw32-as", &[], "st.s", ".text\n.globl start\nstart:\n call run\n ret\n");
    let cases: [(&str, &[&Path], [&str; 2]); 3] = [
        ("weak", &[&start, &g2], [".weak.f.run", ".weak.g.run"]),
        ("strong-first", &[&start, &g1, &g2], ["f", "g"]),
        ("strong-last", &[&start, &g2, &g1], ["f", "g"]),
    ];
    for (name, inputs, wanted) in cases {
        let exe = t.path(&format!("{name}.exe"));
        assert_success(&ld(&["-m", "i386pep", "-e", "start"], inputs, &exe));
        let symbols = nm(&[], &exe);
        let disassembly = objdump(&["-d"], &exe);
        let run = disassembly.split("<run>:").nth(1).unwrap_or_else(|| panic!("{disassembly}"));
        let targets: Vec<u64> = run
            .lines()
            .take_while(|l| !l.contains("ret"))
            .filter(|l| l.contains("call"))
            .map(|l| {
                let operand = l.split("call").nth(1).unwrap().split_whitespace().next().unwrap();
                u64::from_str_radix(operand, 16).unwrap()
            })
            .collect();
        let expected: Vec<u64> = wanted.iter().map(|sym| b15_nm_value(&symbols, sym)).collect();
        assert_eq!(targets, expected, "{name}: {wanted:?}\n{symbols}\n{run}");
    }
}

/// PR ld/14904: a linker plugin that failed to load was reported only as
/// "error loading plugin", without the `dlopen` reason (an undefined
/// symbol) or the missing `onload`.
/// Checks both failures are clean errors that say why.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 14904): LTO plugin dlopen failure message omits dlerror reason (undefined symbol: ...)"]
fn pr_14904_plugin_load_errors_say_why() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "gcc", &["-flto"], "main.c", "int main(void) { return 0; }\n");
    let plugins = [
        ("undefined.c", "extern int plugin_missing_symbol(void);\nint bar(void) { return plugin_missing_symbol(); }\n"),
        ("noonload.c", "int unrelated(void) { return 0; }\n"),
    ];
    for (source, text) in plugins {
        write(&t, source, text);
        let plugin = t.path(source).with_extension("so");
        checked(Command::new("gcc").args(["-shared", "-fPIC"]).arg(t.path(source)).arg("-o").arg(&plugin));
        let out = t.path("a.out");
        let stderr = rejected(&ld(&["-plugin", plugin.to_str().unwrap(), "-e", "main"], &[&object], &out));
        assert!(stderr.contains(plugin.file_name().unwrap().to_str().unwrap()), "{stderr}");
        if source == "undefined.c" {
            assert!(stderr.contains("undefined symbol") && stderr.contains("plugin_missing_symbol"), "{stderr}");
        } else {
            assert!(stderr.contains("onload"), "{stderr}");
        }
    }
}
