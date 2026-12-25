#![cfg(target_os = "linux")]
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::{command_in, uncached_in, write_fixture};
use bald_test_support_host_tools::skip_unless;
use bald_test_support_lld::{Flavor, reference_lld_path};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant};

/// The tests time links and write large inputs, so they run one at a time:
/// whether one is running, and the wait for its end.
static SERIAL: (bald_par::Mutex<bool>, bald_par::Condvar) = (bald_par::Mutex::new(false), bald_par::Condvar::new());

/// A test's turn to run, given back when dropped (also when a test fails).
struct Turn;

impl Turn {
    fn take() -> Self {
        SERIAL.1.wait_while(&SERIAL.0, |busy| *busy, |busy| *busy = true);
        Turn
    }
}

impl Drop for Turn {
    fn drop(&mut self) {
        SERIAL.0.with(|busy| *busy = false);
        SERIAL.1.notify_one();
    }
}

/// A scratch directory, removed when dropped (also when a test fails), and
/// the test's turn to run.
struct Scratch {
    dir: PathBuf,
    _turn: Turn,
}

impl std::ops::Deref for Scratch {
    type Target = Path;
    fn deref(&self) -> &Path {
        &self.dir
    }
}

impl AsRef<Path> for Scratch {
    fn as_ref(&self) -> &Path {
        &self.dir
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn scratch(name: &str) -> Scratch {
    let turn = Turn::take();
    let dir = std::env::temp_dir().join(format!("bald-audit34-scale-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    Scratch { dir, _turn: turn }
}

fn run(dir: &Path, program: &str, args: &[&str]) -> Output {
    command_in(program, dir).args(args).output().unwrap()
}

fn ok(out: &Output, what: &str) {
    assert!(out.status.success(), "{what}: {}", String::from_utf8_lossy(&out.stderr));
}

/// Assemble `source` with llvm-mc for `triple`.
fn assemble(dir: &Path, triple: &str, name: &str, source: &str) -> PathBuf {
    let src = write_fixture(dir.join(format!("{name}.s")), source);
    let obj = dir.join(format!("{name}.o"));
    let out = Command::new("llvm-mc")
        .args(["-filetype=obj", &format!("-triple={triple}"), "-o"])
        .arg(&obj)
        .arg(&src)
        .output()
        .unwrap();
    ok(&out, "llvm-mc");
    obj
}

/// `count` functions, each in its own `.text.fN` section and pointed to from
/// its own `.data.dN` section, plus `_start`.
fn many_sections_source(count: usize) -> String {
    let mut s = String::from(".globl _start\n.section .text._start,\"ax\",@progbits\n_start:\n call f0\n ret\n");
    for i in 0..count {
        let next = (i + 1) % count;
        write!(
            s,
            ".section .text.f{i},\"ax\",@progbits\n.globl f{i}\n.type f{i},@function\nf{i}:\n call f{next}\n ret\n\
             .section .data.d{i},\"aw\",@progbits\n.globl d{i}\nd{i}: .quad f{i}\n"
        )
        .unwrap();
    }
    s
}

fn fastest(dir: &Path, personality: &str, envs: &[(&str, &str)], args: &[&str], tag: &str) -> Duration {
    let mut best = Duration::MAX;
    for round in 0..3 {
        let out_name = format!("{tag}-{round}.out");
        let start = Instant::now();
        let out = command_in(bald_as(dir, personality), dir)
            .envs(envs.iter().copied())
            .args(args)
            .args(["-o", &out_name])
            .output()
            .unwrap();
        let elapsed = start.elapsed();
        ok(&out, &format!("bald as {personality} {args:?}"));
        best = best.min(elapsed);
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.file_name().is_some_and(|name| name.to_string_lossy().starts_with(&out_name)) {
                let _ = std::fs::remove_file(path);
            }
        }
    }
    best
}

/// GNU ld 2.42 links an object whose 2N `.text.fN`/`.data.dN` sections each
/// become their own output section (`--unique=*`) in time linear in N (40,000
/// functions: 0.8 s; 160,000: 4.3 s).
#[test]
fn a34_scale_01_unique_output_sections_code_fill_is_linear() {
    skip_unless!(available("as"), "skipping: GNU as is missing");
    let dir = scratch("unique");
    for (count, name) in [(5_000, "small"), (40_000, "large")] {
        std::fs::write(dir.join(format!("{name}.s")), many_sections_source(count)).unwrap();
        ok(&run(&dir, "as", &[&format!("{name}.s"), "-o", &format!("{name}.o")]), "as");
    }
    let small = fastest(&dir, "ld", &[], &["--unique=*", "small.o"], "small");
    let large = fastest(&dir, "ld", &[], &["--unique=*", "large.o"], "large");
    let ratio = large.as_secs_f64() / small.as_secs_f64();
    assert!(
        ratio < 12.0,
        "8x the output sections took {ratio:.1}x as long ({small:?} -> {large:?}); a linear link stays near 8x"
    );
}

/// A `SECTIONS` script naming N output sections (`.text.fN : { *(.text.fN) }`)
/// links in time linear in N under GNU ld 2.42 (10,000: 0.25 s, 40,000: 0.61
/// s).
#[test]
fn a34_scale_02_script_output_section_lookup_is_linear() {
    skip_unless!(available("as"), "skipping: GNU as is missing");
    let dir = scratch("script");
    for (count, name) in [(2_500, "small"), (10_000, "large")] {
        std::fs::write(dir.join(format!("{name}.s")), many_sections_source(count)).unwrap();
        ok(&run(&dir, "as", &[&format!("{name}.s"), "-o", &format!("{name}.o")]), "as");
        let mut script = String::from("SECTIONS {\n . = 0x400000;\n .text._start : { *(.text._start) }\n");
        for i in 0..count {
            writeln!(script, " .text.f{i} : {{ *(.text.f{i}) }}").unwrap();
        }
        script.push_str(" .data : { *(.data*) }\n}\n");
        std::fs::write(dir.join(format!("{name}.t")), script).unwrap();
    }
    for personality in ["ld", "ld.lld"] {
        let env = [("BALD_CACHE", "0")];
        let small = fastest(&dir, personality, &env, &["-T", "small.t", "small.o"], "small");
        let large = fastest(&dir, personality, &env, &["-T", "large.t", "large.o"], "large");
        let ratio = large.as_secs_f64() / small.as_secs_f64();
        assert!(
            ratio < 8.0,
            "{personality}: 4x the script output sections took {ratio:.1}x as long ({small:?} -> {large:?}); \
             a linear link stays near 4x"
        );
    }
}

/// Link with `small` and with eight times as many definitions, which `write` puts in a file for `option`.
fn definitions_link_in_linear_time(name: &str, option: &str, small: usize, write: fn(usize) -> String) {
    skip_unless!(available("as"), "skipping: GNU as is missing");
    let dir = scratch(name);
    std::fs::write(dir.join("a.s"), ".globl _start\n_start: ret\n").unwrap();
    ok(&run(&dir, "as", &["a.s", "-o", "a.o"]), "as");
    let [small, large] = [("small", small), ("large", small * 8)].map(|(file, count)| {
        std::fs::write(dir.join(file), write(count)).unwrap();
        fastest(&dir, "ld", &[("BALD_CACHE", "0")], &["a.o", &format!("{option}{file}")], file)
    });
    let ratio = large.as_secs_f64() / small.as_secs_f64();
    assert!(ratio < 24.0, "8x the definitions took {ratio:.1}x as long ({small:?} -> {large:?})");
}

/// GNU ld 2.44 links 20,000 aliases in 0.2 s. Bald took 5.5 s.
#[test]
fn many_defsym_aliases_link_in_linear_time() {
    definitions_link_in_linear_time("aliases", "@", 5_000, |count| {
        (0..count).map(|i| format!("--defsym=a{i}=_start\n")).collect()
    });
}

/// Bald compared each expression's names with every alias.
#[test]
fn many_defsym_aliases_and_expressions_link_in_linear_time() {
    definitions_link_in_linear_time("mixed", "@", 10_000, |count| {
        (0..count).map(|i| format!("--defsym=a{i}=_start{}\n", if i % 2 == 0 { "" } else { "+1" })).collect()
    });
}

/// For each assignment that reads a name which the script assigns later, Bald went through all assignments.
#[test]
fn many_reads_of_a_later_assignment_link_in_linear_time() {
    definitions_link_in_linear_time("later", "-T", 20_000, |count| {
        let assignments: String = (0..count).map(|i| format!("a{i} = later + {i};\n")).collect();
        assignments + "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; later = .; .text : { *(.text) } }\n"
    });
}

/// Bald looked through the script for an output section for each undefined name that it reads.
#[test]
fn many_reads_of_undefined_names_link_in_linear_time() {
    definitions_link_in_linear_time("undefined", "-T", 10_000, |count| {
        let provided: String = (0..count).map(|i| format!("PROVIDE(a{i} = DEFINED(b{i}) ? b{i} : 7);\n")).collect();
        provided + "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text) } }\n"
    });
}

/// A stand-in SDK whose libSystem stub exports `dyld_stub_binder`.
fn macho_sdk(dir: &Path) -> PathBuf {
    let root = dir.join("sdk");
    let lib = root.join("usr/lib");
    std::fs::create_dir_all(&lib).unwrap();
    let targets = "[ arm64-macos, x86_64-macos ]";
    std::fs::write(
        lib.join("libSystem.tbd"),
        format!(
            "--- !tapi-tbd\ntbd-version: 4\ntargets: {targets}\ninstall-name: '/usr/lib/libSystem.B.dylib'\n\
             current-version: 1\nexports:\n  - targets: {targets}\n    symbols: [ dyld_stub_binder ]\n...\n"
        ),
    )
    .unwrap();
    root
}

/// Preserve input order for unranked Mach-O output sections so a symbol
/// whose ordinal fits in a byte remains representable. Two valid objects
/// contribute 128 data sections each: the combined output has 257 sections,
/// but `_v` in `__d99` belongs to section 101 and `_last` in `__d253` to
/// section 255. Sorting section names would move `_v` to section 257. Splitting the inputs keeps each object's own
/// section ordinals within the Mach-O byte limit accepted by LLVM 22.
/// A second case defines a symbol in the last output section and must fail
/// instead of truncating its section ordinal back to a different section.
#[test]
fn a34_scale_03_macho_section_order_keeps_symbols_below_256() {
    skip_unless!(available("llvm-mc"), "skipping: llvm-mc is missing");
    let dir = scratch("macho256");
    let root = macho_sdk(&dir);
    let bald = bald_as(&dir, "ld64.lld");
    let reference = reference_lld_path(Flavor::Ld64Lld);
    for overflow in [false, true] {
        for part in 0..2 {
            let mut source = if part == 0 { String::from(".globl _main\n.text\n_main: ret\n") } else { String::new() };
            for i in part * 128..(part + 1) * 128 {
                writeln!(source, ".section __DATA,__d{i}").unwrap();
                if i == 99 {
                    source.push_str(".globl _v\n_v:\n");
                }
                if i == 253 {
                    source.push_str(".globl _last\n_last:\n");
                }
                if overflow && i == 255 {
                    source.push_str(".globl _overflow\n_overflow:\n");
                }
                source.push_str(" .quad _main\n");
            }
            assemble(&dir, "x86_64-apple-macos11", &format!("part{part}"), &source);
        }
        // LLD 23 wraps the unrepresentable ordinal in the negative case;
        // only use it as the oracle for the representable symbol.
        let linkers = if overflow { vec![("bald", &bald)] } else { vec![("bald", &bald), ("reference", &reference)] };
        for (name, linker) in linkers {
            let out = uncached_in(linker, &dir)
                .args(["-arch", "x86_64", "-platform_version", "macos", "11.0", "11.0", "-syslibroot"])
                .arg(&root)
                .args(["-lSystem", "part0.o", "part1.o", "-o", name])
                .output()
                .unwrap();
            if overflow {
                assert!(!out.status.success(), "a symbol in section 257 must not wrap its ordinal");
                assert!(String::from_utf8_lossy(&out.stderr).contains("section number exceeds u8"), "{out:?}");
            } else {
                ok(&out, &format!("{name} (257 sections, symbol in the 101st)"));
                let nm = run(&dir, "llvm-nm", &["-m", name]);
                ok(&nm, "llvm-nm");
                let listing = String::from_utf8_lossy(&nm.stdout);
                assert!(listing.lines().any(|line| line.ends_with("(__DATA,__d99) external _v")), "{listing}");
                assert!(listing.lines().any(|line| line.ends_with("(__DATA,__d253) external _last")), "{listing}");
            }
        }
    }
}

/// riscv32: `_start` at 0xfffff000 jumps (`jal`, `R_RISCV_JAL`) to `lo` at
/// 0x1000. The displacement is 0x2000 only modulo 2^32; GNU ld 2.44
/// (`relocation truncated to fit: R_RISCV_JAL`) and LLD 23 (`relocation
/// R_RISCV_JAL out of range: -4294959104 is not in [-1048576, 1048575]`) both
/// reject the link.
#[test]
fn a34_scale_04_riscv32_jal_across_the_address_space_top_is_out_of_range() {
    skip_unless!(available("llvm-mc"), "skipping: llvm-mc is missing");
    let dir = scratch("rv32wrap");
    assemble(
        &dir,
        "riscv32",
        "wrap",
        ".section .text.lo,\"ax\"\n.globl lo\nlo: ret\n.section .text.hi,\"ax\"\n.globl _start\n_start: jal lo\n ret\n",
    );
    std::fs::write(dir.join("wrap.t"), "SECTIONS { .lo 0x1000 : { *(.text.lo) } .hi 0xfffff000 : { *(.text.hi) } }\n")
        .unwrap();
    for (personality, args) in [
        ("ld", &["-m", "elf32lriscv", "--no-relax", "-T", "wrap.t", "wrap.o", "-o", "gnu.out"][..]),
        ("ld.lld", &["--no-relax", "-T", "wrap.t", "wrap.o", "-o", "lld.out"][..]),
    ] {
        let out = uncached_in(bald_as(&dir, personality), &dir).args(args).output().unwrap();
        assert!(
            !out.status.success(),
            "bald as {personality} accepted a riscv32 jal whose displacement only fits modulo 2^32"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("range"), "{personality}: {stderr}");
    }
}

/// A relocatable object whose section contents and section header table lie
/// past file offset 4 GiB (file size 4,294,968,144 bytes; ELF64 offsets are
/// 64-bit). GNU ld 2.42 and LLD 23 link it (`lea dv(%rip)` resolves to
/// `.data`).
#[test]
fn a34_scale_05_elf_object_larger_than_4_gib_links() {
    skip_unless!(available("as"), "skipping: GNU as is missing");
    let dir = scratch("huge");
    std::fs::write(
        dir.join("small.s"),
        ".globl _start\n.text\n_start: lea dv(%rip), %rax\n ret\n.data\n.globl dv\ndv: .quad _start\n",
    )
    .unwrap();
    ok(&run(&dir, "as", &["small.s", "-o", "small.o"]), "as");
    let object = std::fs::read(dir.join("small.o")).unwrap();
    move_past_4_gib(&object, &dir.join("huge.o"));
    for personality in ["ld", "ld.lld"] {
        let out = uncached_in(bald_as(&dir, personality), &dir)
            .args(["huge.o", "-o", &format!("{personality}.out")])
            .output()
            .unwrap();
        ok(&out, &format!("bald as {personality} (object larger than 4 GiB)"));
    }
}

/// Rewrite an ELF64 relocatable object so every section's contents and the
/// section header table sit 4 GiB further into the file, leaving a hole.
fn move_past_4_gib(object: &[u8], to: &Path) {
    use std::io::{Seek, SeekFrom, Write};
    const BASE: u64 = 1 << 32;
    let u16_at = |at: usize| u16::from_le_bytes(object[at..at + 2].try_into().unwrap());
    let u32_at = |at: usize| u32::from_le_bytes(object[at..at + 4].try_into().unwrap());
    let u64_at = |at: usize| u64::from_le_bytes(object[at..at + 8].try_into().unwrap());
    let shoff = u64_at(0x28) as usize;
    let shnum = usize::from(u16_at(0x3c));
    let mut file = std::fs::File::create(to).unwrap();
    let mut header = object[..64].to_vec();
    header[0x28..0x30].copy_from_slice(&(BASE + shoff as u64).to_le_bytes());
    file.write_all(&header).unwrap();
    let mut table = Vec::new();
    for i in 0..shnum {
        let at = shoff + 64 * i;
        let mut shdr = object[at..at + 64].to_vec();
        let (kind, offset, size) = (u32_at(at + 4), u64_at(at + 24), u64_at(at + 32));
        if i != 0 && kind != 8 {
            file.seek(SeekFrom::Start(BASE + offset)).unwrap();
            file.write_all(&object[offset as usize..(offset + size) as usize]).unwrap();
            shdr[24..32].copy_from_slice(&(BASE + offset).to_le_bytes());
        }
        table.extend_from_slice(&shdr);
    }
    file.seek(SeekFrom::Start(BASE + shoff as u64)).unwrap();
    file.write_all(&table).unwrap();
}

/// `-shared --unique=*` over 33,000 functions gives more than 65,279 output
/// sections, so exported symbols such as `d32999` live in sections whose index
/// needs `SHN_XINDEX`. `.dynsym` has no extended-index table, so GNU ld 2.42
/// refuses the link ("too many sections: 120011 (>= 65280)", "nonrepresentable
/// section on output"). LLD 23 writes the same malformed `.dynsym` from an
/// equivalent script, so only the GNU decision is asserted: refuse, or give
/// `.dynsym` its table.
#[test]
fn a34_scale_06_gnu_shared_output_with_xindex_dynamic_symbols() {
    skip_unless!(available("as") && available("readelf"), "skipping: GNU as/readelf are missing");
    let dir = scratch("dynxindex");
    std::fs::write(dir.join("many.s"), many_sections_source(33_000)).unwrap();
    ok(&run(&dir, "as", &["many.s", "-o", "many.o"]), "as");
    let out = uncached_in(bald_as(&dir, "ld.bfd"), &dir)
        .args(["-shared", "--unique=*", "many.o", "-o", "many.so"])
        .output()
        .unwrap();
    if !out.status.success() {
        return;
    }
    let sections = run(&dir, "readelf", &["-SW", "many.so"]);
    ok(&sections, "readelf -S");
    let sections = String::from_utf8_lossy(&sections.stdout);
    let index_of =
        |line: &str| line.split(']').next().and_then(|head| head.split('[').nth(1)).map(str::trim).map(str::to_owned);
    let dynsym = sections.lines().find(|line| line.contains(" .dynsym ")).and_then(index_of).expect(".dynsym");
    let dynsym_has_table = sections.lines().filter(|line| line.contains("SYMTAB SECTION INDICES")).any(|line| {
        let fields: Vec<&str> = line.split(']').nth(1).unwrap_or_default().split_whitespace().collect();
        // Name, type (three words), address, offset, size, entsize, link, ...
        fields.get(8) == Some(&dynsym.as_str())
    });
    let symbols = run(&dir, "readelf", &["--dyn-syms", "-W", "many.so"]);
    ok(&symbols, "readelf --dyn-syms");
    let escaped = String::from_utf8_lossy(&symbols.stdout).lines().filter(|line| line.contains("RSV[0xffff]")).count();
    assert!(
        escaped == 0 || dynsym_has_table,
        "{escaped} .dynsym entries carry SHN_XINDEX but no SHT_SYMTAB_SHNDX section is linked to .dynsym \
         (GNU ld 2.42 refuses this link)"
    );
}

/// An object with 8 MiB of sections scans its relocations in parts, on
/// several threads. Of several bad relocations the first one is reported,
/// not the one whose part ended first.
#[test]
fn a_large_object_reports_its_first_bad_relocation_every_time() {
    skip_unless!(available("llvm-mc"), "skipping: llvm-mc is missing");
    let dir = scratch("split-scan-error");
    let mut source = String::from(".globl _start\n.text\n_start: ret\n");
    for section in 0..16 {
        writeln!(source, ".section .d{section},\"aw\",@progbits").unwrap();
        // The first part has the most work before its bad relocation.
        if section == 0 {
            source.push_str(".rept 100000\n.quad _start\n.endr\n");
        }
        write!(source, ".long g{section}\n.zero 1500000\n.globl g{section}\ng{section}: .quad 0\n").unwrap();
    }
    let object = assemble(&dir, "x86_64-linux-gnu", "a", &source);
    for run in 0..24 {
        let output = uncached_in(bald_as(&dir, "ld.bfd"), &dir)
            .args(["-pie", "--threads=4", "-o", "out"])
            .arg(&object)
            .output()
            .unwrap();
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && error.contains("against `g0`"), "run {run}: {error}");
    }
}

/// Bald refused strings and constants merged into a section with 4 GiB of
/// other contents ("merged output section .rodata is larger than 4 GiB"),
/// which GNU ld and LLD link, as in a program that embeds a large model.
#[test]
fn strings_merge_into_a_section_larger_than_4_gib() {
    skip_unless!(available("llvm-mc"), "skipping: llvm-mc is missing");
    let dir = scratch("huge-rodata");
    let object = assemble(
        &dir,
        "x86_64-linux-gnu",
        "a",
        ".text\n.globl _start\n_start: ret\n\
         .section .rodata.big,\"a\",@nobits\n.globl big\nbig: .skip 0x100000100\n\
         .section .rodata.str1.1,\"aMS\",@progbits,1\n.globl text\ntext: .string \"hello\"\n\
         .section .rodata.cst8,\"aM\",@progbits,8\n.globl number\nnumber: .quad 1\n\
         .section .data.x,\"aw\"\n.globl after\nafter: .quad text, number\n",
    );
    let address = |map: &str, symbol: &str| {
        let line = map.lines().find(|line| line.split_whitespace().last() == Some(symbol)).expect(symbol);
        u64::from_str_radix(line.split_whitespace().next().unwrap().trim_start_matches("0x"), 16).unwrap()
    };
    for personality in ["ld.bfd", "ld.lld"] {
        // The image itself would have 4 GiB of zeros.
        let out = uncached_in(bald_as(&dir, personality), &dir)
            .arg(&object)
            .args(["-o", "/dev/null", "-Map=map"])
            .output()
            .unwrap();
        ok(&out, &format!("bald as {personality} (4 GiB of .rodata)"));
        let map = std::fs::read_to_string(dir.join("map")).unwrap();
        assert!(address(&map, "after") > address(&map, "big") + 0x100000100, "{personality}: {map}");
    }
}

/// The same behind 4 GiB of one script section, from its inputs or from an
/// assignment to `.`: Bald stopped with "internal error: merged block offset
/// overflows".
#[test]
fn strings_follow_4_gib_in_a_script_section() {
    skip_unless!(available("llvm-mc"), "skipping: llvm-mc is missing");
    let dir = scratch("huge-script-rodata");
    let object = assemble(
        &dir,
        "x86_64-linux-gnu",
        "a",
        ".text\n.globl _start\n_start: ret\n\
         .section .rodata.big,\"a\",@nobits\n.globl big\nbig: .skip 0x100000100\n\
         .section .rodata.str1.1,\"aMS\",@progbits,1\n.string \"hello\"\n.globl text\ntext: .string \"lo\"\n\
         .section .rodata.cst8,\"aM\",@progbits,8\n.globl number\nnumber: .quad 1\n\
         .section .data.x,\"aw\"\n.globl after\nafter: .quad text, number\n",
    );
    // The assertion ends the link once every address is known, before 4 GiB
    // of output would be stored.
    let last = "*(.rodata.str*) *(.rodata.cst8)";
    let forms = [
        "*(.rodata.big) *(.rodata.*)",
        ". += 0x100000100;",
        ". = 0x140000000;",
        // Only the layout knows these.
        ". = . + far;",
        ". = . + SIZEOF(.gap) * 5;",
        ". = ALIGN(0x200000000);",
        ". = 0xfffffffc;",
    ];
    for body in forms {
        let rest = if body.starts_with('*') { "" } else { last };
        let script = format!(
            "SECTIONS {{ .text 0x400000 : {{ *(.text) }} .gap 0x1000000000 (NOLOAD) : {{ . += 0x40000000; }}\n\
             far = 0x140000000; .rodata 0x500000 : {{ {body} {rest} }}\n\
             .data : {{ *(.data.x) }} /DISCARD/ : {{ *(.rodata.big) }}\n\
             ASSERT(after < 0x100000000, \"laid out\") }}\n"
        );
        std::fs::write(dir.join("t.ld"), script).unwrap();
        for personality in ["ld.bfd", "ld.lld"] {
            let out = uncached_in(bald_as(&dir, personality), &dir)
                .args(["-T", "t.ld", "-o", "out"])
                .arg(&object)
                .output()
                .unwrap();
            let errors = String::from_utf8_lossy(&out.stderr);
            assert!(errors.contains("laid out"), "{personality}, {body}: {errors}");
        }
    }
}

/// A compressed debug section can stand for more than 4 GiB: 132 KB of zstd
/// blocks that repeat one byte are enough. `-S` drops it without decoding.
#[test]
fn compressed_debug_sections_can_expand_past_4_gib() {
    skip_unless!(available("llvm-mc"), "skipping: llvm-mc is missing");
    let dir = scratch("huge-compressed-debug");
    let start = assemble(&dir, "x86_64-linux-gnu", "start", ".globl _start\n_start: ret\n");
    for (name, size, blocks, linked) in [("full", 32_770_u64 << 17, 32_770_usize, true), ("bogus", 1 << 40, 1, false)] {
        // A 24-byte ELF header for ELFCOMPRESS_ZSTD, a frame header, and
        // blocks of 128 KiB each, the last one marked.
        let object = assemble(
            &dir,
            "x86_64-linux-gnu",
            name,
            &format!(
                ".section .debug_info,\"\",@progbits\n.long 2, 0\n.quad {size}, 1\n\
                 .byte 0x28,0xb5,0x2f,0xfd,0,0x38\n.rept {}\n.byte 2,0,0x10,0\n.endr\n.byte 3,0,0x10,0\n",
                blocks - 1
            ),
        );
        let mut bytes = std::fs::read(&object).unwrap();
        let headers = u64::from_le_bytes(bytes[40..48].try_into().unwrap()) as usize;
        let payload = blocks as u64 * 4 + 30;
        let header = (headers..bytes.len()).step_by(64).find(|&at| bytes[at + 32..at + 40] == payload.to_le_bytes());
        bytes[header.unwrap() + 9] |= 8; // SHF_COMPRESSED
        std::fs::write(&object, bytes).unwrap();
        for personality in ["ld.bfd", "ld.lld"] {
            let out = uncached_in(bald_as(&dir, personality), &dir)
                .arg("-S")
                .args([&start, &object])
                .args(["-o", "/dev/null"])
                .output()
                .unwrap();
            assert_eq!(out.status.success(), linked, "{personality} {name}: {}", String::from_utf8_lossy(&out.stderr));
        }
    }
}
