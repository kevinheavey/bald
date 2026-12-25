#![cfg(target_os = "linux")]
use crate::support::tool;
use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, llvm_mc_file, scratch_dir};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn assemble_with(dir: &Path, triple: &str, extra: &[&str], name: &str, source: &str) -> PathBuf {
    llvm_mc_file(dir, triple, extra, name, format!("{source}\n.section .note.GNU-stack,\"\",%progbits\n"))
}

fn assemble(dir: &Path, name: &str, source: &str) -> PathBuf {
    assemble_with(dir, "x86_64-linux-gnu", &[], name, source)
}

fn link(dir: &Path, args: &[&str]) -> Output {
    Command::new(bald_as(dir, "ld.lld")).current_dir(dir).env("BALD_CACHE", "0").args(args).output().unwrap()
}

fn linked(dir: &Path, args: &[&str]) {
    let out = link(dir, args);
    assert!(out.status.success(), "bald as ld.lld {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

/// Allocated section names in address order, with their addresses.
fn alloc_sections(image: &Path) -> Vec<(String, u64)> {
    let text = tool("llvm-readelf", &["-S", "-W"], image);
    let mut sections: Vec<(String, u64)> = text
        .lines()
        .filter_map(|line| {
            let rest = line.trim_start().strip_prefix('[')?;
            let rest = rest.split_once(']')?.1;
            let fields: Vec<&str> = rest.split_whitespace().collect();
            let address = u64::from_str_radix(fields.get(2)?, 16).ok()?;
            (address != 0).then(|| (fields[0].to_string(), address))
        })
        .collect();
    sections.sort_by_key(|(_, address)| *address);
    sections
}

fn section_names(image: &Path) -> Vec<String> {
    tool("llvm-readelf", &["-S", "-W"], image)
        .lines()
        .filter_map(|line| {
            let rest = line.trim_start().strip_prefix('[')?;
            let name = rest.split_once(']')?.1.split_whitespace().next()?;
            Some(name.to_string())
        })
        .collect()
}

/// LLD 23 adds `.note.package` only to final links: `ld.lld -r
/// --package-metadata='{}'` writes an object without it (it keeps
/// `.note.gnu.build-id` under `--build-id`). GNU ld 2.42 does keep it in
/// `-r`, so this is ld.lld-mode only.
#[test]
fn lld_relocatable_link_writes_no_package_note() {
    let dir = scratch_dir();
    assemble(&dir, "t", ".globl _start\n_start: ret\n");
    linked(&dir, &["-r", "t.o", "--package-metadata={}", "-o", "r.o"]);
    let names = section_names(&dir.join("r.o"));
    assert!(!names.iter().any(|name| name == ".note.package"), "sections {names:?}");
}

/// LLD's `--reproduce` writes each file once: `TarWriter::append`
/// skips a path it has already stored (`if (!files.insert(fullPath).second)
/// return;`). A file reached by two spellings (`-L. -lz` finds `./libz.a`,
/// and `libz.a` is also named directly) is one tar member.
#[test]
fn lld_reproduce_stores_a_file_once() {
    let dir = scratch_dir();
    assemble(&dir, "t", ".globl _start\n_start: ret\n");
    assemble(&dir, "m", ".globl m\nm: ret\n");
    Command::new("ar").current_dir(&dir).args(["rc", "libz.a", "m.o"]).checked_output();
    linked(&dir, &["t.o", "-L.", "-lz", "libz.a", "--reproduce=r.tar", "-o", "t"]);
    let list = Command::new("tar").current_dir(&dir).args(["tf", "r.tar"]).output().unwrap();
    let list = String::from_utf8(list.stdout).unwrap();
    let copies = list.lines().filter(|line| line.ends_with("/libz.a")).count();
    assert_eq!(copies, 1, "tar members:\n{list}");
}

/// LLD 23 copies an object's local symbols as they are and never
/// synthesizes an `STT_FILE`; an input without one (assembler output with no
/// `.file`) contributes its locals with no file symbol, and a hidden global
/// demoted to local joins its file's group. Synthesizing a `FILE` named
/// after the object (and an empty-named one before demoted symbols) is GNU
/// ld's rule (its `elf_link_input_bfd` / `elf_link_output_extsym`).
#[test]
fn lld_symtab_has_no_synthesized_file_symbols() {
    let dir = scratch_dir();
    assemble(&dir, "t", ".globl _start\n_start: call loc\n ret\nloc: ret\n.globl h\n.hidden h\nh: ret\n");
    linked(&dir, &["t.o", "-o", "t"]);
    let symbols = tool("llvm-readelf", &["-s", "-W"], &dir.join("t"));
    let files: Vec<&str> = symbols.lines().filter(|line| line.contains(" FILE ")).collect();
    assert!(files.is_empty(), "FILE symbols in the output:\n{symbols}");
}

/// LLD 23 sorts dynamic relocations and writes `DT_RELACOUNT`
/// only under `-z combreloc` (the default): its `RelocationSection` sorts
/// when `ctx.arg.zCombreloc`, and `DT_RELACOUNT` is added only `if
/// (ctx.arg.zCombreloc && numRelativeRelocs)`. With `-z nocombreloc` the
/// table keeps its order and has no count.
#[test]
fn lld_nocombreloc_writes_no_relacount() {
    let dir = scratch_dir();
    assemble(&dir, "t", ".globl _start, g1\n_start: ret\ng1: ret\n.data\n.quad g1\n.quad .data\n");
    linked(&dir, &["-shared", "-z", "nocombreloc", "t.o", "-o", "t.so"]);
    let dynamic = tool("llvm-readelf", &["-d", "-W"], &dir.join("t.so"));
    assert!(!dynamic.contains("RELACOUNT"), "dynamic section:\n{dynamic}");
    linked(&dir, &["-shared", "t.o", "-o", "c.so"]);
    let dynamic = tool("llvm-readelf", &["-d", "-W"], &dir.join("c.so"));
    assert!(dynamic.contains("RELACOUNT"), "default -z combreloc keeps RELACOUNT:\n{dynamic}");
}

/// LLD 23 (x86-64) ranks `.ltext` (SHF_X86_64_LARGE code) first, before
/// `.lrodata` and every small section (`getSectionRank`: large sections are
/// kept away from the small-model window), so `.rodata`, `.text`, `.data` and
/// `.bss` stay together and small-model code reaches its data with 32-bit
/// PC-relative relocations however large `.ltext` grows.
#[test]
fn lld_large_text_is_placed_before_small_sections() {
    let dir = scratch_dir();
    assemble(
        &dir,
        "t",
        ".globl _start\n_start: ret\n.section .ltext,\"axl\",@progbits\nret\n.section .rodata,\"a\"\n.quad 1\n\
         .data\n.quad 2\n.bss\n.zero 8\n",
    );
    for flags in [&[][..], &["-z", "noseparate-code"][..], &["-pie"][..]] {
        let mut args = vec!["t.o", "-o", "t"];
        args.extend_from_slice(flags);
        linked(&dir, &args);
        let sections = alloc_sections(&dir.join("t"));
        let at = |name: &str| sections.iter().find(|(n, _)| n == name).map(|(_, a)| *a).unwrap();
        let ltext = at(".ltext");
        for small in [".text", ".rodata", ".data", ".bss"] {
            assert!(ltext < at(small), "{flags:?}: .ltext not before {small}: {sections:?}");
        }
    }
}

/// LLD 23 implements `-z lrodata-after-bss`: `.lrodata` moves from ahead of
/// `.rodata` to after `.lbss` (`.bss .lbss .lrodata .ldata`), keeping large
/// read-only data out of the read-only/text window of a non-PIE whose
/// `.lrodata` exceeds 2 GiB.
#[test]
fn lld_lrodata_after_bss_moves_lrodata_after_lbss() {
    let dir = scratch_dir();
    assemble(
        &dir,
        "t",
        ".globl _start\n_start: ret\n.section .lrodata,\"al\"\n.quad 1\n.section .lbss,\"awl\",@nobits\n.zero 16\n\
         .bss\n.zero 8\n",
    );
    linked(&dir, &["-z", "lrodata-after-bss", "t.o", "-o", "t"]);
    let sections = alloc_sections(&dir.join("t"));
    let at = |name: &str| sections.iter().find(|(n, _)| n == name).map(|(_, a)| *a).unwrap();
    assert!(at(".lrodata") > at(".lbss"), "sections {sections:?}");
}

/// LLD's `--unique` gives every orphan input section its own
/// output section, mergeable ones included, so two `.rodata.str1.1` inputs
/// holding the same string become two `.rodata` output sections of 2 bytes
/// each (nothing is deduplicated between them).
#[test]
fn lld_unique_keeps_mergeable_inputs_apart() {
    let dir = scratch_dir();
    assemble(
        &dir,
        "t",
        ".globl _start\n_start: ret\n.section .rodata.str1.1,\"aMS\",@progbits,1,unique,1\n.asciz \"a\"\n\
         .section .rodata.str1.1,\"aMS\",@progbits,1,unique,2\n.asciz \"a\"\n",
    );
    linked(&dir, &["--unique", "t.o", "-o", "t"]);
    let names = section_names(&dir.join("t"));
    let count = names.iter().filter(|name| name.as_str() == ".rodata").count();
    assert_eq!(count, 2, "sections {names:?}");
}

/// The loader reads one array of constructors and one of destructors. LLD's `--unique` splits them as well and names the
/// first piece alone, and Bald named none, so that no constructor ran.
#[test]
fn lld_unique_keeps_the_startup_arrays_whole() {
    let dir = scratch_dir();
    let source = |f: &str| {
        format!(
            ".globl {f}\n{f}: ret\n.section .init_array,\"aw\"\n.quad {f}\n.section .init_array.5,\"aw\"\n.quad {f}\n\
             .section .fini_array,\"aw\"\n.quad {f}\n"
        )
    };
    assemble(&dir, "a", &source("a"));
    assemble(&dir, "b", &source("b"));
    for kind in ["-shared", "-pie"] {
        linked(&dir, &["--unique", kind, "a.o", "b.o", "-o", "t"]);
        let names = section_names(&dir.join("t"));
        for name in [".init_array", ".fini_array"] {
            assert_eq!(names.iter().filter(|other| *other == name).count(), 1, "{kind} {names:?}");
        }
        let tags = tool("llvm-readelf", &["-d"], &dir.join("t"));
        let size = |tag: &str| tags.lines().find(|line| line.contains(tag)).map(str::to_owned).unwrap_or_default();
        assert!(size("(INIT_ARRAYSZ)").contains("32 (bytes)"), "{kind} {tags}");
        assert!(size("(FINI_ARRAYSZ)").contains("16 (bytes)"), "{kind} {tags}");
    }
    // An ARM program has one index of its unwind tables, in LLD's output too.
    let function =
        |f: &str| format!(".section .text.{f},\"ax\"\n.globl {f}\n{f}: .fnstart\nbx lr\n.cantunwind\n.fnend\n");
    assemble_with(&dir, "armv7-linux-gnueabihf", &[], "arm", &(function("_start") + &function("other")));
    linked(&dir, &["--unique", "arm.o", "-o", "t"]);
    let names = section_names(&dir.join("t"));
    assert_eq!(names.iter().filter(|name| *name == ".ARM.exidx").count(), 1, "{names:?}");
}

/// What a script leaves out of its startup array joins it, unless the array may have no room before a section at a fixed
/// address, or it holds thread-local data. Bald refused both, and LLD does not.
#[test]
fn lld_unique_splits_startup_arrays_that_cannot_be_whole() {
    let dir = scratch_dir();
    let entry = ".globl _start\n_start: ret\n";
    let arrays = ".section .first,\"aw\"\n.quad 1\n.section .init_array,\"aw\"\n.quad 2\n";
    assemble(&dir, "a", &format!("{entry}{arrays}"));
    let text = ".text 0x10000 : { *(.text) }";
    for (next, expected) in [
        (".next 0x20008 : { QUAD(3) }", 2),
        (". = 0x20008; .next : { QUAD(3) }", 2),
        (".next : AT(0x20008) { QUAD(3) }", 2),
        (".next : { QUAD(3) }", 1),
        (". = ALIGN(16); .next : { QUAD(3) }", 1),
        (". = DATA_SEGMENT_ALIGN(0x1000, 0x1000); .next : { QUAD(3) }", 1),
        // Symbols and other sections can hold an address that stays or one that moves with the array.
        ("base = 0x20008; . = base; .next : { QUAD(3) }", 2),
        (".next end : { QUAD(3) }", 2),
        (".next ADDR(.text) + 0x10008 : { QUAD(3) }", 2),
        (". = ADDR(.init_array) + 8; .next : { QUAD(3) }", 2),
        (". = SIZEOF(.text) + 0x20007; .next : { QUAD(3) }", 2),
        ("behind = .; base = behind; .next base : { QUAD(3) }", 1),
        (".next ADDR(.init_array) + SIZEOF(.init_array) : { QUAD(3) }", 1),
        (".next : { QUAD(3) } .last ADDR(.next) + 8 : { QUAD(4) }", 1),
    ] {
        let script = format!("SECTIONS {{ {text} .init_array 0x20000 : {{ *(.first) end = .; }} {next} }}");
        std::fs::write(dir.join("s.ld"), script).unwrap();
        linked(&dir, &["--unique", "-T", "s.ld", "a.o", "-o", "t"]);
        let names = section_names(&dir.join("t"));
        assert_eq!(names.iter().filter(|name| *name == ".init_array").count(), expected, "{next} {names:?}");
    }
    let array = |flags: &str| format!(".section .init_array,\"{flags}\",%init_array\n.quad 1\n");
    assemble(&dir, "plain", &format!("{entry}{}", array("aw")));
    assemble(&dir, "local", &array("awT"));
    linked(&dir, &["--unique", "plain.o", "local.o", "-o", "t"]);
    assemble(&dir, "tls", ".section .tdata,\"awT\"\n.quad 1\n");
    std::fs::write(dir.join("s.ld"), "SECTIONS { .init_array : { *(.tdata) } }").unwrap();
    linked(&dir, &["--unique", "-T", "s.ld", "plain.o", "tls.o", "-o", "t"]);
}

/// LLD 23 (LoongArch) rewrites an adjacent `pcalau12i` +
/// `ld.d` pair (`R_LARCH_GOT_PC_HI20` + `R_LARCH_GOT_PC_LO12`) against a
/// non-preemptible, non-IFUNC symbol to `pcalau12i` + `addi.d` (PC-relative
/// address, no GOT load) whether or not the pair carries `R_LARCH_RELAX`
/// and also under `--no-relax`; only shrinking to `pcaddi` needs RELAX
/// markers and relaxation.
#[test]
fn lld_loongarch_got_pair_becomes_pc_relative_without_relaxation() {
    let dir = scratch_dir();
    let source = ".globl _start\n_start: pcalau12i $a0, %got_pc_hi20(f)\n ld.d $a0, $a0, %got_pc_lo12(f)\n\
                  la.got $a1, f\n ret\n.globl f\nf: ret\n";
    assemble_with(&dir, "loongarch64-linux-gnu", &["-mattr=-relax"], "n", source);
    assemble_with(&dir, "loongarch64-linux-gnu", &["-mattr=+relax"], "r", source);
    for (input, flags) in [("n.o", &[][..]), ("r.o", &["--no-relax"][..])] {
        let mut args = vec![input, "-o", "t"];
        args.extend_from_slice(flags);
        linked(&dir, &args);
        let text = tool("llvm-objdump", &["-d", "--no-show-raw-insn"], &dir.join("t"));
        assert!(!text.contains("ld.d"), "{input} {flags:?}: GOT load kept:\n{text}");
    }
}

/// Symbol names in address order.
fn symbols_by_address(image: &Path) -> Vec<String> {
    let text = tool("nm", &["-n"], image);
    text.lines().filter_map(|line| line.split_whitespace().nth(2).map(str::to_string)).collect()
}

/// LLD 23 applies `--shuffle-sections` to the input-section list
/// first (`shuffleSections` permutes `ctx.inputSections`, `-1` reverses the
/// matches), and only then sorts each output section by the
/// `--symbol-ordering-file` / `--call-graph-ordering-file` priorities
/// (`sortSection`, a stable sort), so the ordered sections still come first,
/// in file order, and only the rest is disturbed.
#[test]
fn lld_shuffle_sections_keeps_ordering_file_priorities() {
    let dir = scratch_dir();
    let mut source = String::from(".globl _start\n.section .text._start,\"ax\"\n_start: ret\n");
    for i in 0..6 {
        source.push_str(&format!(".section .text.f{i},\"ax\"\n.globl f{i}\nf{i}: ret\n"));
    }
    assemble(&dir, "t", &source);
    std::fs::write(dir.join("o"), "f5\nf2\n").unwrap();
    std::fs::write(dir.join("cg"), "f1 f3 10\n").unwrap();
    for (flags, first) in
        [(&["--symbol-ordering-file=o"][..], ["f5", "f2"]), (&["--call-graph-ordering-file=cg"][..], ["f1", "f3"])]
    {
        let mut args = vec!["t.o", "--shuffle-sections=.text*=-1", "-o", "t"];
        args.extend_from_slice(flags);
        linked(&dir, &args);
        let order = symbols_by_address(&dir.join("t"));
        assert_eq!(order[..2], first, "{flags:?}: order {order:?}");
    }
}

/// LLD 23 prints its `--print-gc-sections`, `--print-icf-sections`
/// and `-y`/`--trace-symbol` lines with `message()`, without a tool-name
/// prefix, and names sections as `file:(section)`:
/// `removing unused section t.o:(.text.dead)`, `selected section
/// t.o:(.text.a)`, `t.o: definition of _start`. The `ld: ` prefix and the
/// `'.text.dead' in file 't.o'` quoting are GNU ld's (`_bfd_error_handler`).
#[test]
fn lld_report_lines_use_lld_format() {
    let dir = scratch_dir();
    assemble(
        &dir,
        "t",
        ".globl _start\n_start: call a\n call b\n ret\n.section .text.dead,\"ax\"\nret\n\
         .section .text.a,\"ax\"\n.globl a\na: mov $1, %eax\n ret\n.section .text.b,\"ax\"\n.globl b\nb: mov $1, %eax\n ret\n",
    );
    let out = link(&dir, &["t.o", "--gc-sections", "--print-gc-sections", "-o", "t"]);
    let text = String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    assert!(text.lines().any(|line| line == "removing unused section t.o:(.text.dead)"), "gc report:\n{text}");
    let out = link(&dir, &["t.o", "--icf=all", "--print-icf-sections", "-o", "t"]);
    let text = String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    assert!(text.lines().any(|line| line == "selected section t.o:(.text.a)"), "icf report:\n{text}");
    let out = link(&dir, &["t.o", "-y", "_start", "-o", "t"]);
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.lines().any(|line| line == "t.o: definition of _start"), "-y trace:\n{text}");
}

/// LLD 23's `-y`/`--trace-symbol` reports every event on a
/// traced symbol as it happens: an archive symbol entered as lazy prints
/// `lib.a(m.o): lazy definition of bar` even when a later reference
/// extracts the member (then `reference to bar` and `definition of bar`
/// follow), and a `-u foo` placeholder prints `<internal>: reference to
/// foo`.
#[test]
fn lld_trace_symbol_reports_lazy_and_command_line_references() {
    let dir = scratch_dir();
    assemble(&dir, "t", ".globl _start\n_start: ret\n");
    assemble(&dir, "f", ".globl foo\nfoo: call bar\n ret\n");
    assemble(&dir, "m", ".globl bar\nbar: ret\n");
    Command::new("ar").current_dir(&dir).args(["rc", "lib.a", "m.o", "f.o"]).checked_output();
    let out = link(&dir, &["t.o", "lib.a", "-u", "foo", "-y", "bar", "-o", "t"]);
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(text.contains("lib.a(m.o): lazy definition of bar"), "-y bar:\n{text}");
    let out = link(&dir, &["t.o", "lib.a", "-u", "foo", "-y", "foo", "-o", "t"]);
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(text.contains("<internal>: reference to foo"), "-y foo:\n{text}");
}

/// LLD 23 enters a member's definitions in symbol order and extracts it at
/// the first one already demanded, so a traced definition before that one
/// is still reported lazy first: `-u qux -y baz` on a member defining `baz`
/// then `qux` prints `lazy definition of baz`, then `definition of baz`.
#[test]
fn lld_trace_symbol_reports_lazy_definitions_before_the_extracting_one() {
    let dir = scratch_dir();
    assemble(&dir, "t", ".globl _start\n_start: ret\n");
    assemble(&dir, "b", ".globl baz\nbaz: ret\n.globl qux\nqux: ret\n");
    Command::new("ar").current_dir(&dir).args(["rc", "lib.a", "b.o"]).checked_output();
    let out = link(&dir, &["t.o", "lib.a", "-u", "qux", "-y", "baz", "-y", "qux", "-o", "t"]);
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(
        lines,
        [
            "<internal>: reference to qux",
            "lib.a(b.o): lazy definition of baz",
            "lib.a(b.o): definition of baz",
            "lib.a(b.o): definition of qux",
        ],
        "-u qux -y baz -y qux:\n{text}"
    );
    let out = link(&dir, &["t.o", "lib.a", "-u", "baz", "-y", "qux", "-o", "t"]);
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    assert_eq!(text.lines().collect::<Vec<_>>(), ["lib.a(b.o): definition of qux"], "-u baz -y qux:\n{text}");
}

/// LLD 23 applies `--shuffle-sections` with a `SECTIONS` script
/// too: each input-section description takes its matches in the shuffled
/// (`-1`: reversed) order, so `.text : { *(.text._start) *(.text.f*) }`
/// with `--shuffle-sections='*=-1'` places `_start f5 f4 f3 f2 f1 f0`.
#[test]
fn lld_shuffle_sections_applies_under_a_script() {
    let dir = scratch_dir();
    let mut source = String::from(".globl _start\n.section .text._start,\"ax\"\n_start: ret\n");
    for i in 0..6 {
        source.push_str(&format!(".section .text.f{i},\"ax\"\n.globl f{i}\nf{i}: ret\n"));
    }
    assemble(&dir, "t", &source);
    std::fs::write(dir.join("s.t"), "SECTIONS { .text : { *(.text._start) *(.text.f*) } }\n").unwrap();
    linked(&dir, &["-T", "s.t", "--shuffle-sections=*=-1", "t.o", "-o", "t"]);
    let order = symbols_by_address(&dir.join("t"));
    assert_eq!(order, ["_start", "f5", "f4", "f3", "f2", "f1", "f0"], "order {order:?}");
}

/// LLD 23 never shuffles `.init` and `.fini`, also when a script places
/// them: each is one function that crti.o starts and crtn.o ends.
#[test]
fn lld_shuffle_sections_keeps_init_and_fini_whole_under_a_script() {
    let dir = scratch_dir();
    for i in 0..3 {
        assemble(
            &dir,
            &format!("t{i}"),
            &format!(".section .init,\"ax\"\n.globl i{i}\ni{i}: nop\n.section .fini,\"ax\"\n.globl f{i}\nf{i}: nop\n"),
        );
    }
    std::fs::write(dir.join("s.t"), "SECTIONS { .init : { KEEP(*(.init)) } .fini : { KEEP(*(.fini)) } }\n").unwrap();
    for shuffle in ["*=-1", ".fini=-1", "*=7"] {
        let shuffle = format!("--shuffle-sections={shuffle}");
        linked(&dir, &["-T", "s.t", "-e", "i0", &shuffle, "t0.o", "t1.o", "t2.o", "-o", "t"]);
        let order = symbols_by_address(&dir.join("t"));
        assert_eq!(order, ["i0", "i1", "i2", "f0", "f1", "f2"], "{shuffle}");
    }
}

/// LLD 23 keeps its usual order when an input brings a NOBITS
/// RELRO section (`.bss.rel.ro`): `.rodata`, `.text`, then the RELRO run
/// `.data.rel.ro .bss.rel.ro .relro_padding`, then `.data`; the ELF and
/// program headers stay in the first, read-only LOAD.
#[test]
fn lld_nobits_relro_input_keeps_relro_after_text() {
    let dir = scratch_dir();
    assemble(
        &dir,
        "t",
        ".globl _start\n_start: ret\n.section .rodata,\"a\"\n.quad 4\n.section .data.rel.ro,\"aw\"\n.quad 6\n\
         .section .bss.rel.ro,\"aw\",@nobits\n.zero 8\n.data\n.quad 1\n",
    );
    for flags in [&[][..], &["-pie"][..]] {
        let mut args = vec!["t.o", "-o", "t"];
        args.extend_from_slice(flags);
        linked(&dir, &args);
        let sections = alloc_sections(&dir.join("t"));
        let at = |name: &str| sections.iter().find(|(n, _)| n == name).map(|(_, a)| *a).unwrap();
        assert!(at(".text") < at(".data.rel.ro"), "{flags:?}: RELRO before code: {sections:?}");
        let headers = tool("llvm-readelf", &["-l", "-W"], &dir.join("t"));
        let first = headers.lines().find(|line| line.trim_start().starts_with("LOAD")).unwrap();
        assert!(!first.contains("RW"), "{flags:?}: first LOAD is writable: {first}");
    }
    assemble(&dir, "w", ".globl _start\n_start: ret\n.section .wx,\"awx\"\n.quad 6\n.data\n.quad 1\n");
    linked(&dir, &["w.o", "-o", "w"]);
    let sections = alloc_sections(&dir.join("w"));
    let at = |name: &str| sections.iter().find(|(n, _)| n == name).map(|(_, a)| *a).unwrap();
    assert!(at(".text") < at(".wx"), "writable code before .text: {sections:?}");
}

/// LLD 23 folds identical sections only within one output
/// section. Under `-z keep-text-section-prefix`, `.text.hot.a`, `.text.b`
/// and `.text.unlikely.c` go to `.text.hot`, `.text` and `.text.unlikely`,
/// so `--icf=all` keeps all three (without the option they share `.text`
/// and fold).
#[test]
fn lld_icf_keeps_text_prefix_outputs_apart() {
    let dir = scratch_dir();
    assemble(
        &dir,
        "t",
        ".globl _start\n_start: ret\n.section .text.hot.a,\"ax\"\n.globl a\na: mov $1, %eax\n ret\n\
         .section .text.b,\"ax\"\n.globl b\nb: mov $1, %eax\n ret\n\
         .section .text.unlikely.c,\"ax\"\n.globl c\nc: mov $1, %eax\n ret\n",
    );
    linked(&dir, &["--icf=all", "-z", "keep-text-section-prefix", "t.o", "-o", "t"]);
    let names = section_names(&dir.join("t"));
    for output in [".text.hot", ".text", ".text.unlikely"] {
        assert!(names.iter().any(|name| name == output), "no {output}: {names:?}");
    }
    let symbols = symbols_by_address(&dir.join("t"));
    for name in ["a", "b", "c"] {
        assert!(symbols.iter().any(|symbol| symbol == name), "{name} was folded away: {symbols:?}");
    }
}

/// LLD 23 (LoongArch) rewrites an executable's
/// `pcalau12i`+`ld.d` initial-exec pair (`R_LARCH_TLS_IE_PC_HI20` /
/// `_LO12`) against a local-exec-able thread-local to `lu12i.w`/`ori` (or
/// `nop`+`ori`) in every case, `--no-relax` included: the TLS rewrite is
/// not a relaxation LLD lets `--no-relax` turn off.
#[test]
fn lld_loongarch_tls_ie_becomes_le_under_no_relax() {
    let dir = scratch_dir();
    let source =
        ".globl _start\n_start:\n la.tls.ie $a0, tv\n ret\n.section .tbss,\"awT\",@nobits\n.globl tv\ntv: .zero 8\n";
    assemble_with(&dir, "loongarch64-linux-gnu", &["-mattr=+relax"], "t", source);
    linked(&dir, &["--no-relax", "t.o", "-o", "t"]);
    let text = tool("llvm-objdump", &["-d", "--no-show-raw-insn"], &dir.join("t"));
    assert!(!text.contains("ld.d"), "IE GOT load kept under --no-relax:\n{text}");
}

/// Keeping hot/cold outputs must still fold clones within each output,
/// and disabling the option must preserve ordinary cross-prefix folding.
#[test]
fn lld_icf_text_prefixes_fold_only_within_their_output() {
    let dir = scratch_dir();
    let groups =
        [".text", ".text.hot", ".text.unknown", ".text.unlikely", ".text.startup", ".text.exit", ".text.split"];
    let mut source = String::from(".globl _start\n_start: ret\n");
    for (group, prefix) in groups.iter().enumerate() {
        for clone in 0..2 {
            source.push_str(&format!(
                ".section {prefix}.g{group}c{clone},\"ax\"\n.globl g{group}c{clone}\ng{group}c{clone}: mov $42, %eax\nret\n"
            ));
        }
    }
    assemble(&dir, "t", &source);
    for (keep, expected) in [(false, 1), (true, groups.len())] {
        let mut args = vec!["--icf=all", "t.o", "-o", "t"];
        if keep {
            args.extend_from_slice(&["-z", "keep-text-section-prefix"]);
        }
        linked(&dir, &args);
        // Folded clones keep their names at the kept copy's address
        // (Mold #1762), so count the distinct addresses.
        let text = tool("nm", &["-n"], &dir.join("t"));
        let clones: Vec<(&str, &str)> = text
            .lines()
            .filter_map(|line| {
                let mut fields = line.split_whitespace();
                let address = fields.next()?;
                let name = fields.nth(1)?;
                name.starts_with('g').then_some((address, name))
            })
            .collect();
        let mut addresses: Vec<&str> = clones.iter().map(|&(address, _)| address).collect();
        addresses.dedup();
        assert_eq!(addresses.len(), expected, "keep={keep}: {clones:?}");
        let address = |name: String| clones.iter().find(|&&(_, n)| n == name).map(|&(a, _)| a);
        for group in 0..groups.len() {
            assert_eq!(address(format!("g{group}c0")), address(format!("g{group}c1")), "{clones:?}");
            assert!(address(format!("g{group}c0")).is_some(), "{clones:?}");
        }
    }
}

#[test]
fn lld_loongarch_ie_rewrite_preserves_shared_library_accesses() {
    let dir = scratch_dir();
    let source = ".globl _start\n_start: la.tls.ie $a0, tv\nret\n\
                  .section .tbss,\"awT\",@nobits\n.globl tv\ntv: .zero 8\n";
    for markers in ["+relax", "-relax"] {
        assemble_with(&dir, "loongarch64-linux-gnu", &[&format!("-mattr={markers}")], "t", source);
        for mode in ["-pie", "-no-pie", "-shared"] {
            linked(&dir, &[mode, "--no-relax", "t.o", "-o", "t"]);
            let text = tool("llvm-objdump", &["-d", "--no-show-raw-insn"], &dir.join("t"));
            assert_eq!(text.contains("ld.d"), mode == "-shared", "{markers} {mode}:\n{text}");
        }
    }
}

/// `-Ttext` at LLD's default image base. LLD 23 maps `.text` over the program
/// headers it put there, and static glibc, which finds its TLS block through
/// them, crashes. Bald keeps the headers on a page of their own below it.
#[test]
fn text_at_the_image_base_leaves_the_program_headers_mapped() {
    let target = bald_test_support_drivers::gcc::X86_64;
    if !target.usable() {
        return;
    }
    let dir = &scratch_dir();
    std::fs::write(
        dir.join("t.c"),
        "#include <stdio.h>\n__thread int t = 7;\nint main(void) { printf(\"%d\\n\", t); return 0; }\n",
    )
    .unwrap();
    let bin = bald_test_support_drivers::gcc::bald_bin(dir, &["ld.lld"]);
    for text in ["0x200000", "0x200100", "0x201000"] {
        let option = format!("-Wl,-Ttext={text}");
        target.link(dir, &bin, &["-fuse-ld=lld", "-static", "-no-pie", &option, "t.c", "-o", "t"]);
        assert_eq!(target.run(dir, "t"), "7\n", "{text}");
    }
}
