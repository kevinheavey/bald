#![cfg(target_os = "linux")]
use crate::support::{hex, program_headers};
use bald_test_support_base::bald_as;
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{available, readelf_stdout, sym_addr};
use bald_test_support_drivers::{CheckedCommand, uncached};
use std::path::{Path, PathBuf};
use std::process::Command;

/// Link `objects` with `script` using bald under `personality` (`ld` or
/// `ld.lld`), returning the output path.
fn link(t: &TestDir, personality: &str, script: &str, objects: &[&Path], args: &[&str]) -> PathBuf {
    let linker = bald_as(t.dir.path(), personality);
    let script_path = t.write("script.ld", script);
    let image = t.path("image");
    let _ = std::fs::remove_file(&image);
    uncached(&linker).args(args).arg("-T").arg(&script_path).args(objects).output_file(&image).checked_as(personality);
    image
}

/// `(type, address, size)` of output section `name`.
fn section(image: &Path, name: &str) -> (String, u64, u64) {
    let table = readelf_stdout(&["-SW"], image);
    let row = table
        .lines()
        .filter_map(|line| line.split_once(']').map(|(_, rest)| rest))
        .find(|rest| rest.split_whitespace().next() == Some(name))
        .unwrap_or_else(|| panic!("no {name}:\n{table}"));
    let fields: Vec<&str> = row.split_whitespace().collect();
    let hex = |text: &str| u64::from_str_radix(text, 16).unwrap();
    (fields[1].to_string(), hex(fields[2]), hex(fields[4]))
}

/// `(vaddr, paddr, filesz, memsz)` of every program header of type `kind`.
fn phdrs(image: &Path, kind: &str) -> Vec<(u64, u64, u64, u64)> {
    program_headers(&readelf_stdout(&["-lW"], image), kind)
        .map(|f| (hex(f[2]), hex(f[3]), hex(f[4]), hex(f[5])))
        .collect()
}

const NOTE: &str = ".section .note.ABI-tag,\"a\",@note\n.balign 4\n.long 4,16,1\n.asciz \"GNU\"\n.long 0,3,2,0\n";

/// GNU ld places orphans as `ldelf_place_orphan` does: with a script that names
/// only `.text`/`.data`/`.bss`, an orphan `.rodata` goes right after `.text`,
/// ahead of an orphan `SHT_NOTE` section that an earlier input file (crt1.o's
/// `.note.ABI-tag`, here a separate object linked first) already put there: GNU
/// ld 2.44 lays out `.text .rodata .note.ABI-tag .data` on x86-64, i386,
/// AArch64 and RISC-V.
#[test]
fn gnu_orphan_rodata_goes_ahead_of_an_earlier_orphan_note() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let note = t.object("note.s", NOTE);
    let main = t.object(
        "main.s",
        ".text\n.globl _start\n_start: lea msg(%rip), %rdi\n mov $60, %eax\n syscall\n\
         .section .rodata,\"a\"\nmsg: .asciz \"hi\"\n.data\n.long 3\n",
    );
    let script = "SECTIONS { . = 0x10000; .text : { *(.text) } .data : { *(.data) } .bss : { *(.bss) } }\n";
    let image = link(&t, "ld", script, &[&note, &main], &[]);
    let sections = readelf_stdout(&["-SW"], &image);
    // GNU ld 2.44: .text 0x10000, .rodata 0x1000e, .note.ABI-tag 0x10014.
    assert_eq!(section(&image, ".rodata").1, 0x1000e, "{sections}");
    assert_eq!(section(&image, ".note.ABI-tag").1, 0x10014, "{sections}");
    assert_eq!(sym_addr(&image, "msg"), 0x1000e);
}

/// GNU ld gives a script output section the ELF type of its first input
/// (F1119's rule), and `.eh_frame` is no exception: an `SHT_X86_64_UNWIND`
/// `.eh_frame` input (what clang emits on x86-64) yields an `SHT_X86_64_UNWIND`
/// output `.eh_frame`, whether a description (`.eh_frame : { *(.eh_frame) }`)
/// or orphan placement puts it there. (LLD writes PROGBITS, as bald does under
/// ld.lld.)
#[test]
fn gnu_script_eh_frame_keeps_its_unwind_section_type() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object("unwind.s", ".text\n.globl _start\n_start: ret\n.section .eh_frame,\"a\",@unwind\n.long 0\n");
    for script in [
        "SECTIONS { . = 0x10000; .text : { *(.text) } .eh_frame : { *(.eh_frame) } .data : { *(.data) } }\n",
        "SECTIONS { . = 0x10000; .text : { *(.text) } .data : { *(.data) } .bss : { *(.bss) } }\n",
    ] {
        let image = link(&t, "ld", script, &[&object], &[]);
        assert_eq!(section(&image, ".eh_frame").0, "X86_64_UNWIND", "{script}");
    }
}

/// LLD's `isRelroSection` puts an output section in PT_GNU_RELRO when it
/// holds the synthetic GOT (`sec == in.got->getParent()`), whatever the
/// script names it: with `.mygot : { *(.got) }` (or a `.relro : {
/// *(.data.rel.ro) *(.got) }` that gathers it) LLD 23 starts PT_GNU_RELRO
/// at that section, in `-pie` and `-shared` output alike. Run as `ld.lld`,
/// bald decides RELRO by output-section name only, so the renamed GOT stays
/// writable after relocation: ld.so never write-protects the GOT, the very
/// table RELRO exists to protect.
#[test]
fn lld_relro_covers_a_renamed_got() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object(
        "got.s",
        ".text\n.globl _start\n_start: movq ext@GOTPCREL(%rip), %rax\n ret\n\
         .data\n.globl ext\next: .quad 1\n.section .data.rel.ro,\"aw\"\n.quad ext\n",
    );
    let script = "SECTIONS { . = 0x10000 + SIZEOF_HEADERS; .text : { *(.text) } . = ALIGN(0x1000);\n\
                  .mygot : { *(.got) } .dynamic : { *(.dynamic) } . = ALIGN(0x1000); .data : { *(.data) } }\n";
    for kind in ["-pie", "-shared"] {
        let image = link(&t, "ld.lld", script, &[&object], &[kind, "--no-relax"]);
        let (_, got, size) = section(&image, ".mygot");
        assert_ne!(size, 0);
        let relro = phdrs(&image, "GNU_RELRO");
        assert!(
            relro.iter().any(|&(start, _, _, memsz)| start <= got && got < start + memsz),
            "{kind}: PT_GNU_RELRO must cover .mygot at {got:#x}:\n{}",
            readelf_stdout(&["-lSW"], &image)
        );
    }
}

/// LLD's `createPhdrs` walks every output section it keeps, empty ones
/// included, and opens a new PT_LOAD at each change of flags before
/// `removeEmptyPTLoad` drops the LOADs that hold no bytes. So an empty
/// description with other permissions (`.mydata : { x = .; }`, flags `A`)
/// between `.text` at 0x10000 and `.far` at 0x110000 ends `.text`'s LOAD,
/// and `.far` gets a LOAD of its own: LLD 23 writes two `R E` LOADs and a
/// 9 KiB file. Run as `ld.lld`, bald ignores the empty section when it
/// groups segments and writes one `R E` LOAD that spans the 1 MiB gap
/// (filesz 0x100001), padding the file with a megabyte of zeros; with
/// `.far` 256 MiB away the output is 256 MiB.
#[test]
fn lld_empty_section_with_other_flags_ends_the_load() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object =
        t.object("far.s", ".text\n.globl _start\n_start: call far\n ret\n.section .far,\"ax\"\n.globl far\nfar: ret\n");
    for gap in [".mydata : { x = .; }", ".data : { *(.data) }"] {
        let script = format!("SECTIONS {{ .text 0x10000 : {{ *(.text) }} {gap} .far 0x110000 : {{ *(.far) }} }}\n");
        let image = link(&t, "ld.lld", &script, &[&object], &[]);
        let loads = phdrs(&image, "LOAD");
        assert!(
            loads.iter().any(|&(vaddr, _, _, _)| vaddr == 0x110000)
                && loads.iter().all(|&(_, _, filesz, _)| filesz < 0x1000),
            "{gap}: .far needs its own LOAD:\n{}",
            readelf_stdout(&["-lW"], &image)
        );
    }
}

/// GNU ld's `ldelf_place_orphan` seeds its `hold[]` anchors by name and copies
/// the hold flags into a named statement that has none, so any empty hold-named
/// description becomes the anchor GNU's NOBITS orphan search picks. With
/// `.interp : { *(.interp) }` (or an empty `.text : { *(.nothing) }`) after the
/// code, GNU ld 2.44 puts the orphan `.bss` at 0x400001 and `.data` at 0x400009
/// (x86-64; AArch64 likewise).
#[test]
fn gnu_empty_hold_named_statement_anchors_orphan_bss() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object("bss.s", ".text\n.globl _start\n_start: ret\n.data\n.quad 1\n.bss\n.zero 8\n");
    for empty in [".interp : { *(.interp) }", ".text : { *(.nothing) }"] {
        let script = format!("SECTIONS {{ . = 0x400000; .text2 : {{ *(.text) }} {empty} .x : {{ *(.x) }} }}\n");
        let image = link(&t, "ld", &script, &[&object], &[]);
        let sections = readelf_stdout(&["-SW"], &image);
        assert_eq!(section(&image, ".bss").1, 0x400001, "{empty}:\n{sections}");
        assert_eq!(section(&image, ".data").1, 0x400009, "{empty}:\n{sections}");
    }
}

/// LLD keeps the LMA offset an `AT(...)` sets (`state->lmaOffset`) until a
/// later `AT`, `AT>` or region change replaces it; an empty output section does
/// not reset it. So after `.data 0x2000 : AT(0x4000)`, a `.data2` following an
/// empty `.gap` (`{ gap = .; }`, `{ *(.gap) }` or one with no inputs) still
/// loads at 0x4008 in LLD 23 (`LOADADDR(.data2)` = 0x4008, p_paddr 0x4008), as
/// with no `.gap` at all and as in GNU ld. Run as `ld.lld`, bald clears its
/// load tracking at every empty section, so `.data2` loads at its VMA 0x2008: a
/// ROM image built from p_paddr lacks it and a startup copy loop reading
/// `LOADADDR(.data2)` copies the wrong bytes.
#[test]
fn lld_empty_section_keeps_the_at_load_offset() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let source = ".text\n.globl _start\n_start: ret\n.data\n.quad 1\n.section .gap,\"aw\"\n\
                  .section .data2,\"aw\"\n.quad 2\n";
    let object = t.object("lma.s", source);
    for gap in [".gap : { gap = .; }", ".gap : { *(.gap) }", ".gap : { *(.nothing) }"] {
        let script = format!(
            "SECTIONS {{ .text 0x1000 : {{ *(.text) }} .data 0x2000 : AT(0x4000) {{ *(.data) }} {gap}\n\
             .data2 : {{ *(.data2) }} lma2 = LOADADDR(.data2); }}\n"
        );
        let image = link(&t, "ld.lld", &script, &[&object], &[]);
        assert_eq!(sym_addr(&image, "lma2"), 0x4008, "{gap}");
        assert!(
            phdrs(&image, "LOAD").iter().all(|&(vaddr, paddr, _, _)| vaddr < 0x2000 || paddr >= 0x4000),
            "{gap}: every data LOAD loads from ROM:\n{}",
            readelf_stdout(&["-lW"], &image)
        );
    }
    bald_test_support_host_tools::skip_unless!(
        available("aarch64-linux-gnu-as"),
        "skipping: the AArch64 case: no aarch64-linux-gnu-as"
    );
    let object = t.path("lma-a64.o");
    let source_path = t.write("lma-a64.s", source);
    Command::new("aarch64-linux-gnu-as").arg("-o").arg(&object).arg(&source_path).checked_output();
    let script = "SECTIONS { .text 0x1000 : { *(.text) } .data 0x2000 : AT(0x4000) { *(.data) } .gap : { gap = .; }\n\
                  .data2 : { *(.data2) } lma2 = LOADADDR(.data2); }\n";
    let image = link(&t, "ld.lld", script, &[&object], &[]);
    assert_eq!(sym_addr(&image, "lma2"), 0x4008);
}

/// Run as `ld.lld`, bald sizes the program-header table from the LOADs it
/// predicts the way lld counts them (by section flags). The table is now sized
/// for every header the image gets.
#[test]
fn lld_script_with_more_loads_than_predicted_sizes_the_header_table() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let source = ".section .text,\"ax\",@progbits\n.fill 16,1,0x90\n.section .data,\"aw\",@progbits\n.quad 1\n\
                  .section .bss,\"aw\",@nobits\n.zero 85\n";
    let object = t.object("split.s", source);
    let script = "SECTIONS { . = 0x1000; .text : { *(.text) } .bss 0x300 : { *(.bss) } }\n";
    let image = link(&t, "ld.lld", script, &[&object], &["-e", "0"]);
    let loads = phdrs(&image, "LOAD");
    let table = phdrs(&image, "PHDR");
    let headers = readelf_stdout(&["-lW"], &image);
    let count: u64 = readelf_stdout(&["-hW"], &image)
        .lines()
        .find_map(|line| line.trim().strip_prefix("Number of program headers:"))
        .and_then(|value| value.trim().parse().ok())
        .expect("e_phnum");
    assert_eq!(table.len(), 1, "{headers}");
    let (_, _, filesz, _) = table[0];
    assert_eq!(filesz, count * 56, "PT_PHDR spans the whole table:\n{headers}");
    let (header_vaddr, _, header_filesz, _) = loads[0];
    assert!(header_vaddr == 0 && header_filesz >= 64 + filesz, "the first LOAD maps the table:\n{headers}");
    assert!(loads.iter().any(|&(vaddr, _, _, memsz)| vaddr == 0x300 && memsz == 85), "{headers}");
}

/// `(name, value, section index)` of `.symtab` symbols named in `names`.
fn symtab_entries(image: &Path, names: &[&str]) -> Vec<(String, u64, String)> {
    let mut found: Vec<(String, u64, String)> = readelf_stdout(&["-sW"], image)
        .lines()
        .map(str::split_whitespace)
        .map(Iterator::collect::<Vec<_>>)
        .filter(|fields| fields.len() >= 8 && names.contains(&fields[7]))
        .map(|fields| (fields[7].to_string(), u64::from_str_radix(fields[1], 16).unwrap(), fields[6].to_string()))
        .collect();
    found.sort();
    found
}

/// GNU ld keeps a symbol assigned from `.` outside every output section
/// absolute while it evaluates the script (`update_definedness` records the
/// section `ldexp_finalize_syms` moves it into only for the symbol table), so
/// inside a later output section, where absolute symbols read as numbers, `s =
/// s1;` is `.foo + s1`: GNU ld 2.42 gives `s` and `MAX(s1, .)` 0x400108, the
/// section address added twice (PR 32867). Bald reads such a location symbol
/// there as the address it is, as ld.lld 18 does: `s` is 0x200008 and `e` is
/// `.` (0x200108), both absolute (ld.lld puts `s` in `.foo`), with `s1`
/// itself in `.data`.
#[test]
fn gnu_top_level_dot_symbol_reads_as_an_address_inside_a_later_section() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object("dotsym.s", ".data\n.quad 1\n.section .foo,\"aw\"\n.quad 2\n");
    let script = "SECTIONS { . = 0x200000; .data : { *(.data) } s1 = .; . = ALIGN(0x100);\n\
                  .foo : { *(.foo) s = s1; e = MAX(s1, .); } after = s1 + 4; }\n";
    let image = link(&t, "ld", script, &[&object], &["-e", "0"]);
    let (data, foo) = (section(&image, ".data"), section(&image, ".foo"));
    assert_eq!((data.1, foo.1), (0x200000, 0x200100));
    let entries = symtab_entries(&image, &["after", "e", "s", "s1"]);
    let values: Vec<(&str, u64)> = entries.iter().map(|(name, value, _)| (name.as_str(), *value)).collect();
    assert_eq!(values, [("after", 0x20000c), ("e", 0x200108), ("s", 0x200008), ("s1", 0x200008)]);
    let sections: Vec<&str> = entries.iter().map(|(_, _, ndx)| ndx.as_str()).collect();
    assert_eq!(sections, ["ABS", "ABS", "ABS", "1"], "{entries:?}");
}

/// Zephyr's `_image_ram_size = _image_ram_end - _image_ram_start;` inside the
/// last RAM section, with the start set between sections: a symbol assigned
/// such a difference is the length itself, not the length past its section's
/// start. Without a location in it (`c`, `d`), GNU ld (2.42, 2.44) does add
/// that start.
#[test]
fn gnu_length_from_a_top_level_dot_symbol_is_a_length_inside_a_section() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object("length.s", ".data\n.quad 1\n.bss\n.zero 16\n");
    let script = "SECTIONS { . = 0x200000; start = .; .data : { inner = .; *(.data) }\n\
                  .bss : { *(.bss) end = .; a = end - start; b = . - start + 4; c = end - inner; d = end - ADDR(.data); }\n\
                  .last (NOLOAD) : { e = end - start; } }\n";
    let image = link(&t, "ld", script, &[&object], &["-e", "0"]);
    let bss = section(&image, ".bss").1;
    let length = bss + 16 - 0x200000;
    for (name, value) in [("a", length), ("b", length + 4), ("c", bss + length), ("d", bss + length), ("e", length)] {
        assert_eq!(sym_addr(&image, name), value, "{name}");
    }
}

/// GNU ld PR 32867: `. = s1;` inside a later output section is the address
/// `s1` (`s1 = .;` between sections), below that section's start, so `.`
/// would move backwards: an error in Bald, as in ld.lld 18 ("unable to move
/// location counter backward"). GNU ld 2.42 reads `s1` as an offset there
/// and ends `.foo` at 0x400108.
#[test]
fn gnu_dot_set_to_an_earlier_location_symbol_moves_backwards() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object("dotback.s", ".data\n.quad 1\n.section .foo,\"aw\"\n.quad 2\n");
    let script = t.path("back.ld");
    let text =
        "SECTIONS { . = 0x200000; .data : { *(.data) } s1 = .; . = ALIGN(0x100);\n.foo : { *(.foo) . = s1; } }\n";
    std::fs::write(&script, text).unwrap();
    for personality in ["ld", "ld.lld"] {
        let out = uncached(bald_as(t.dir.path(), personality))
            .args(["-e", "0", "-T"])
            .arg(&script)
            .input_output(&object, t.path("back"))
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{personality}: {stderr}");
        assert!(stderr.contains("moved backwards"), "{personality}: {stderr}");
    }
}

/// An output section left empty but for symbol assignments is removed, and GNU
/// ld starts the next output section where the removed one began even when its
/// `: ALIGN(n)` moved `.` for those assignments (a top-level statement in
/// between sees the moved `.`), as bald already did for an addressed one. GNU
/// ld 2.42: `a` = 0x8008, `.tail` at 0x8001; with `after = .;` in between,
/// `after` = `.tail` = 0x8008.
#[test]
fn gnu_removed_aligned_empty_section_does_not_move_the_next_section() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object("emptyalign.s", ".text\n.globl _start\n_start: ret\n.section .tl,\"aw\"\n.byte 2\n");
    for (between, tail) in [("", 0x8001), ("after = .;", 0x8008)] {
        let script = format!(
            "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .empty : ALIGN(8) {{ a = .; }} {between}\n\
             .tail : {{ t = ABSOLUTE(.); *(.tl) }} /DISCARD/ : {{ *(.data .bss) }} }}\n"
        );
        let image = link(&t, "ld", &script, &[&object], &[]);
        assert_eq!(sym_addr(&image, "a"), 0x8008, "{between}");
        assert_eq!(sym_addr(&image, "t"), tail, "{between}");
        assert_eq!(section(&image, ".tail").1, tail, "{between}");
    }
}

/// A guarded read (`DEFINED(s3) ? s5 : (s5 - s3)`) of a symbol a `PROVIDE`
/// defines made archive-extraction planning loop forever: each pass dropped the
/// read before crediting the provider and restored it after, so the fixed point
/// always saw a change. GNU ld 2.42 reports the undefined `s4` in the address
/// expression at once.
#[test]
fn gnu_guarded_read_of_a_provided_symbol_settles() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object("guarded.s", ".section .text.a,\"ax\"\n.globl _start\n_start: ret\n");
    let script = t.write(
        "script.ld",
        "SECTIONS {\n.text : ALIGN(0x1000) { *(.text.a) s2 = DEFINED(nosuch) ? (s1) : MAX(ALIGN(0x1000), ALIGN(2)); }\n\
         PROVIDE(s3 = s2);\n\
         .bss (s4 << 1) : { PROVIDE_HIDDEN(s6 = MIN(s5, DEFINED(s3) ? s5 : (s5 - s3))); *(.bss.z) s7 = s6; }\n}\n",
    );
    let linker = t.path("ld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &linker).unwrap();
    let mut child = uncached(&linker)
        .arg("-T")
        .arg(&script)
        .input_output(&object, t.path("image"))
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let status = bald_test_support_drivers::wait_child(&mut child, std::time::Duration::from_secs(60));
    let status = status.expect("bald hangs planning the script's symbol reads");
    let mut stderr = String::new();
    std::io::Read::read_to_string(child.stderr.as_mut().unwrap(), &mut stderr).unwrap();
    assert!(!status.success() && stderr.contains("`s4`"), "GNU ld reports the undefined s4: {stderr}");
}

/// Static symbol records must retain the versioned spelling until version
/// script localization finishes. LLD keeps this default-version alias local.
#[test]
fn lld_static_default_version_is_localized_before_its_name_is_trimmed() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object(
        "version.s",
        ".text\n.globl _start\n_start: ret\n.globl real\n.type real,@function\nreal: ret\n\
         .symver real,foo@@V2\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let version_script = t.write("versions.map", "V1 {global: foo;}; V2 {local: foo;};");
    let linker = t.path("ld.lld");
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &linker).unwrap();
    let image = t.path("image");
    uncached(linker)
        .arg("--no-fork")
        .arg("--version-script")
        .arg(version_script)
        .input_output(object, &image)
        .checked_as("static LLD version localization");
    let symbols = readelf_stdout(&["-sW"], &image);
    let aliases: Vec<Vec<&str>> = symbols
        .lines()
        .map(|line| line.split_whitespace().collect::<Vec<_>>())
        .filter(|fields| matches!(fields.last(), Some(&"foo" | &"foo@@V2")))
        .collect();
    assert_eq!(aliases.len(), 1, "{symbols}");
    assert_eq!(aliases[0][4], "LOCAL", "{symbols}");
}

/// RISC-V and LoongArch links of any size, and others with 262,144 globals,
/// trimmed `@@VERSION` before the version script saw the name.
#[test]
fn lld_version_scripts_classify_versioned_names_before_trimming_in_every_link() {
    let source = |mark: &str| {
        format!(
            ".text\n.globl _start\n_start: nop\n.globl real\n.type real,{mark}function\nreal: nop\n.symver real,foo@@V2\n"
        )
    };
    let check = |linker: &Path, dir: &Path, objects: &[&Path]| {
        for (script, binding) in [
            ("V1 {global: foo;}; V2 {local: foo;};", "LOCAL"),
            ("V1 {global: foo;}; V2 {local: fo*;};", "GLOBAL"),
            ("V2 {local: fo*;};", "GLOBAL"),
        ] {
            let version_script = dir.join("versions.map");
            std::fs::write(&version_script, script).unwrap();
            let image = dir.join("image");
            let mut link = uncached(linker);
            link.arg("--no-fork").arg("--version-script").arg(&version_script).args(objects).arg("-o").arg(&image);
            let output = link.output().unwrap();
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
            let symbols = readelf_stdout(&["-sW"], &image);
            let foo = symbols.lines().find(|line| line.ends_with(" foo")).unwrap();
            assert_eq!(foo.split_whitespace().nth(4), Some(binding), "{script}: {foo}");
        }
    };
    if let Some(mut t) = TestDir::x86_64() {
        let linker = t.path("ld.lld");
        bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &linker).unwrap();
        let object = t.object("version.s", &source("@"));
        let globals: String = (0..262_144).map(|index| format!(".globl g{index}\n.set g{index},{index}\n")).collect();
        let globals = t.object("globals.s", &globals);
        check(&linker, t.dir.path(), &[&object]);
        check(&linker, t.dir.path(), &[&object, &globals]);
    }
    for assembler in ["riscv64-linux-gnu-as", "loongarch64-linux-gnu-as"] {
        if !available(assembler) {
            continue;
        }
        let t = TestDir::new();
        let linker = t.path("ld.lld");
        bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &linker).unwrap();
        let (source, object) = (t.write("version.s", source("%")), t.path("version.o"));
        assert!(Command::new(assembler).arg(source).arg("-o").arg(&object).status().unwrap().success());
        check(&linker, t.dir.path(), &[&object]);
    }
}

/// `.data`'s load address lies below `.text`'s in the same LOAD and does not
/// hold there, as in LLD. The empty `.bss` after it has the address behind the
/// one `.data` asked for, which must not become the LOAD's `p_paddr`.
#[test]
fn lld_empty_section_does_not_lower_its_segments_load_address() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object("low.s", ".text\n.globl _start\n_start: ret\n.balign 4\n.data\n.zero 0x20\n.bss\n");
    let script = "PHDRS { all PT_LOAD; } SECTIONS { . = 0x100000; .text : AT(0x3000000) { *(.text) } :all\n\
        .data : AT(0x200000) { *(.data) } :all .bss : { *(.bss) } :all }\n";
    let image = link(&t, "ld.lld", script, &[&object], &[]);
    assert_eq!(phdrs(&image, "LOAD"), [(0x100000, 0x3000000, 0x24, 0x24)]);
}

/// ld.lld looks for an INSERT's anchor only to move output sections there.
#[test]
fn lld_insert_of_assignments_needs_no_anchor() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.object("a.s", ".text\n.globl _start\n_start: ret\n.data\n.long 1\n");
    let insert = "SECTIONS { value = 5; ASSERT(value == 5, \"value\") } INSERT AFTER .absent;";
    let image = link(&t, "ld.lld", insert, &[&object], &[]);
    assert_eq!(sym_addr(&image, "value"), 5);
    let whole = t.write("whole.ld", "SECTIONS { .text : { *(.text) } .data : { *(.data) } }");
    let image = link(&t, "ld.lld", insert, &[&object], &["-T", whole.to_str().unwrap()]);
    assert_eq!(sym_addr(&image, "value"), 5);
}
