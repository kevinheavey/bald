#![cfg(target_os = "linux")]
use bald_test_support_drivers::{CheckedCommand, ScratchDir, command_in, llvm_mc_relative, scratch_dir, uncached_in};
use bald_test_support_host_tools::skip_unless;
use bald_test_support_incremental::crel::rela_to_crel;
use std::process::Command;

use bald_test_support_base::elf_tools::available;

struct Case {
    dir: ScratchDir,
}

impl Case {
    fn new() -> Self {
        let dir = scratch_dir();
        for name in ["ld", "ld.lld", "ld.bfd"] {
            bald_test_support_base::bald_as(&dir, name);
        }
        Self { dir }
    }

    /// Assemble `source` with `llvm-mc -triple triple` into `name.o`.
    fn assemble(&self, triple: &str, name: &str, source: &str) {
        llvm_mc_relative(&self.dir, triple, &[], name, source);
    }

    fn link(&self, linker: &str, args: &[&str]) {
        uncached_in(self.dir.join(linker), &self.dir).arg("--no-fork").args(args).checked_output();
    }

    /// `llvm-readelf` output for `file` with `flag`.
    fn readelf(&self, flag: &str, file: &str) -> String {
        let out = Command::new("llvm-readelf").args([flag, file]).current_dir(&self.dir).checked_output();
        String::from_utf8(out.stdout).unwrap()
    }

    /// `(type, name)` of each `.symtab` entry of `file`, in table order.
    fn symbols(&self, file: &str) -> Vec<(String, String)> {
        self.readelf("-s", file)
            .lines()
            .filter(|line| line.trim_start().split(':').next().is_some_and(|n| n.parse::<u32>().is_ok()))
            .map(|line| {
                let fields: Vec<&str> = line.split_whitespace().collect();
                (fields[3].to_string(), fields.get(7).copied().unwrap_or("").to_string())
            })
            .collect()
    }

    fn section_bytes(&self, file: &str, name: &str) -> (usize, Vec<u8>) {
        let headers = self.readelf("-SW", file);
        let line = headers.lines().find(|line| line.split_whitespace().any(|s| s == name)).unwrap();
        let mut fields = line.split_whitespace().skip_while(|s| *s != name);
        let start = usize::from_str_radix(fields.nth(3).unwrap(), 16).unwrap();
        let len = usize::from_str_radix(fields.next().unwrap(), 16).unwrap();
        let data = std::fs::read(self.dir.join(file)).unwrap();
        (start, data[start..start + len].to_vec())
    }

    /// `sh_size` of the section `name` in `file`.
    fn section_size(&self, file: &str, name: &str) -> u64 {
        let text = self.readelf("-SW", file);
        let row = text
            .lines()
            .find(|line| line.split_whitespace().any(|field| field == name))
            .unwrap_or_else(|| panic!("no {name}:\n{text}"));
        let fields: Vec<&str> = row.split_whitespace().skip_while(|field| *field != name).collect();
        u64::from_str_radix(fields[4], 16).unwrap()
    }
}

/// Without it, the locals of such an input are attributed to whichever
/// `STT_FILE` precedes them, i.e. to the previous input's source file.
#[test]
fn gnu_partial_link_names_inputs_without_a_file_symbol() {
    skip_unless!(available("llvm-mc") && available("llvm-readelf"), "skipping: llvm-mc or llvm-readelf unavailable");
    let case = Case::new();
    case.assemble("x86_64", "c", ".file \"c.c\"\n.text\n.globl c\nc: ret\nlc: ret\n");
    case.assemble("x86_64", "a", ".text\n.globl a\na: ret\nla: ret\n");
    case.link("ld", &["-r", "c.o", "a.o", "-o", "r.o"]);
    let locals: Vec<(String, String)> = case
        .symbols("r.o")
        .into_iter()
        .filter(|(kind, name)| !name.is_empty() && kind != "SECTION" && name != "a" && name != "c")
        .collect();
    let expected: Vec<(String, String)> = [("FILE", "c.c"), ("NOTYPE", "lc"), ("FILE", "a.o"), ("NOTYPE", "la")]
        .iter()
        .map(|(kind, name)| (kind.to_string(), name.to_string()))
        .collect();
    assert_eq!(locals, expected);
}

/// LLD 23 merges `SHF_MERGE` input sections in relocatable links as in final
/// links (`shouldMerge` skips merging for `-O0` only when not `-r`), so two
/// objects' `.rodata.str1.1` holding `"dup"` and `"dup","up"` give a 7-byte
/// `dup\0up\0` section in `ld.lld -r` output, also at `-O0` (the same for
/// `.debug_str`/`.debug_line_str`).
#[test]
fn lld_partial_link_merges_mergeable_strings() {
    skip_unless!(available("llvm-mc") && available("llvm-readelf"), "skipping: llvm-mc or llvm-readelf unavailable");
    let case = Case::new();
    let section = ".section .rodata.str1.1,\"aMS\",@progbits,1\n";
    case.assemble("x86_64", "m1", &format!("{section}.asciz \"dup\"\n"));
    case.assemble("x86_64", "m2", &format!("{section}.asciz \"dup\"\n.asciz \"up\"\n"));
    case.link("ld.lld", &["-r", "m1.o", "m2.o", "-o", "r.o"]);
    assert_eq!(case.section_size("r.o", ".rodata.str1.1"), 7);
}

/// GNU ld 2.44 (powerpc64, ELFv1) `-r` writes the input symbol table: an object
/// whose `.opd` descriptor `f` has no `.f` code-entry symbol gets no `.f` in
/// the partial object (LLD 23 has no ELFv1 support). A later
/// `powerpc64-linux-gnu-ld -shared r.o e.o`, where `e.o` defines `f` and `.f`
/// itself, then merges the hidden visibility into `.f`, and GNU's ppc64 backend
/// hides `f` with it: neither appears in `.dynsym` (with GNU's own `-r` output,
/// or the original object, both are exported).
#[test]
fn ppc64_elfv1_partial_link_adds_no_synthetic_dot_symbols() {
    skip_unless!(available("llvm-mc") && available("llvm-readelf"), "skipping: llvm-mc or llvm-readelf unavailable");
    let case = Case::new();
    case.assemble(
        "powerpc64",
        "w",
        ".section .opd,\"aw\"\n.p2align 3\n.weak f\n.type f,@function\nf: .quad .Lf, .TOC.@tocbase, 0\n\
         .text\n.Lf: blr\n",
    );
    for linker in ["ld", "ld.lld"] {
        case.link(linker, &["-r", "w.o", "-o", "r.o"]);
        let names: Vec<String> = case.symbols("r.o").into_iter().map(|(_, name)| name).collect();
        assert!(!names.iter().any(|name| name == ".f"), "{linker}: {names:?}");
        assert!(names.iter().any(|name| name == "f"), "{linker}: {names:?}");
    }
}

/// A ppc64 ELFv1 `.opd` descriptor of a function in a losing COMDAT copy
/// refers to discarded code. GNU ld 2.44 `-r` drops such descriptors without
/// complaint (`ppc64_elf_action_discarded`). GNU-mode Bald refused the partial
/// link of two GCC C++ objects with "defined in a discarded section": a call
/// to a static function, a branch against `.opd`'s section symbol, kept
/// `.opd` whole. A branch now lets `.opd` split, so the descriptor leaves with
/// its group; a `.opd` that still cannot split has the descriptor's
/// relocation neutralized, as Bald's final links do.
#[test]
fn ppc64_elfv1_partial_link_drops_discarded_comdat_descriptors() {
    skip_unless!(available("llvm-mc") && available("llvm-readelf"), "skipping: llvm-mc or llvm-readelf unavailable");
    let case = Case::new();
    let object = ".section .text.f,\"axG\",@progbits,f,comdat\n.Lf: blr\n\
                  .section .opd,\"aw\"\n.p2align 3\n.weak f\n.type f,@function\n\
                  f: .quad .Lf, .TOC.@tocbase, 0\nsfn: .quad .Ls, .TOC.@tocbase, 0\n.text\n.Ls: blr\n";
    // (reference to the static `sfn`, `.opd` bytes, neutralized relocations)
    for (reference, bytes, neutralized) in [(".text\nbl sfn\nnop\n", 72, 0), (".data\n.long sfn - .\n", 96, 1)] {
        for name in ["a", "b"] {
            case.assemble("powerpc64", name, &format!("{object}{reference}"));
        }
        case.link("ld.bfd", &["-r", "a.o", "b.o", "-o", "r.o"]);
        let sections = case.readelf("-SW", "r.o");
        let opd: u64 = sections
            .lines()
            .filter_map(|line| line.split_once(']'))
            .map(|(_, rest)| rest.split_whitespace().collect::<Vec<_>>())
            .filter(|fields| fields[0] == ".opd")
            .map(|fields| u64::from_str_radix(fields[4], 16).unwrap())
            .sum();
        let relocations = case.readelf("-rW", "r.o");
        let none = relocations.lines().filter(|line| line.contains("R_PPC64_NONE")).count();
        assert_eq!((opd, none), (bytes, neutralized), "{reference}{sections}{relocations}");
    }
}

/// LLD 23 (`LinkerDriver::inferMachineType`) cannot pick a target when the only
/// inputs are `-b binary` blobs and no `-m` is given, and fails "target
/// emulation unknown: -m or at least one .o file required", for `-r` and final
/// links alike.
#[test]
fn lld_binary_only_partial_link_without_emulation_is_refused() {
    let case = Case::new();
    std::fs::write(case.dir.join("blob.bin"), b"\x01\x02\x03\x04\x05").unwrap();
    for args in [&["-r", "-b", "binary", "blob.bin", "-o", "r.o"][..], &["-b", "binary", "blob.bin", "-o", "x"]] {
        let out = uncached_in(case.dir.join("ld.lld"), &case.dir).arg("--no-fork").args(args).output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "ld.lld {args:?}: {stderr}");
        assert!(stderr.contains("target emulation unknown"), "ld.lld {args:?}: {stderr}");
    }
    // With an emulation the same partial link is fine.
    case.link("ld.lld", &["-m", "elf_x86_64", "-r", "-b", "binary", "blob.bin", "-o", "r.o"]);
}

/// LLD 23's `inferMachineType` also reads lazy archive members: `ld.lld -o x
/// lib.a`, which extracts nothing, links for the members' machine (mold's
/// no-object-file test) instead of failing "target emulation unknown".
#[test]
fn lld_archive_only_link_takes_the_members_target() {
    skip_unless!(available("llvm-mc") && available("llvm-readelf") && available("ar"), "skipping: tools unavailable");
    let case = Case::new();
    for (triple, machine) in [("x86_64", "X86-64"), ("aarch64", "AArch64"), ("riscv64", "RISC-V")] {
        case.assemble(triple, triple, ".globl unused\nunused:\n");
        let archive = format!("{triple}.a");
        Command::new("ar").args(["rc", &archive, &format!("{triple}.o")]).current_dir(&case.dir).checked_output();
        let output = format!("{triple}.out");
        case.link("ld.lld", &["-o", &output, &archive]);
        let header = case.readelf("-h", &output);
        assert!(header.lines().any(|line| line.contains("Machine:") && line.contains(machine)), "{triple}: {header}");
    }
}

#[test]
fn partial_links_share_section_names_with_their_relocation_tables() {
    skip_unless!(available("llvm-mc") && available("llvm-readelf"), "skipping: llvm-mc or llvm-readelf unavailable");
    let case = Case::new();
    for (triple, emulation, prefix) in [("i386", "elf_i386", ".rel"), ("x86_64", "elf_x86_64", ".rela")] {
        case.assemble(triple, "plain", ".text\n.globl _start\n_start: ret\n.section .refs,\"aw\"\n.long _start\n");
        case.assemble(
            triple,
            "group",
            ".section .grouped,\"aG\",@progbits,key,comdat\n.long _start\n.section .note.GNU-stack,\"\"\n",
        );
        for linker in ["ld.bfd", "ld.lld"] {
            case.link(linker, &["-m", emulation, "-r", "plain.o", "-o", "first.o"]);
            case.link(linker, &["-m", emulation, "-r", "first.o", "group.o", "-o", "second.o"]);
            for (file, grouped) in [("first.o", false), ("second.o", true)] {
                let headers = case.readelf("-SW", file);
                let (_, names) = case.section_bytes(file, ".shstrtab");
                let has_string = |s: &str| names.split(|&b| b == 0).any(|n| n == s.as_bytes());
                assert_eq!(has_string(".group"), grouped, "{headers}");
                assert_eq!(has_string(".note.GNU-stack"), grouped || linker == "ld.lld", "{headers}");
                for name in [".refs", ".grouped"].into_iter().take(1 + usize::from(grouped)) {
                    let relocation = format!("{prefix}{name}");
                    assert!(headers.split_whitespace().any(|s| s == name), "{headers}");
                    assert!(headers.split_whitespace().any(|s| s == relocation), "{headers}");
                    assert!(has_string(&relocation) && !has_string(name), "{headers}");
                }
            }
        }
    }
}

/// LLD 23 copies the relocations of a `-r` link in the encoding of the input
/// relocation section: CREL inputs (`.crel.text`, `SHT_CREL`) give `.crel.*`
/// output tables (an output section whose relocations all come from RELA inputs
/// keeps `.rela.*`).
#[test]
fn lld_partial_link_keeps_crel_relocation_tables() {
    skip_unless!(available("llvm-mc") && available("llvm-readelf"), "skipping: llvm-mc or llvm-readelf unavailable");
    let case = Case::new();
    case.assemble("x86_64", "c", ".text\n.globl _start\n_start: call f\n call g\n.data\n.quad _start\n");
    rela_to_crel(&case.dir.join("c.o"));
    case.link("ld.lld", &["-r", "c.o", "-o", "r.o"]);
    let out = Command::new("readelf").args(["-SW", "r.o"]).current_dir(&case.dir).output().unwrap();
    let headers = String::from_utf8(out.stdout).unwrap();
    assert!(!headers.contains(" RELA "), "{headers}");
    assert!(headers.contains(".crel.text"), "{headers}");

    // An ordinary contribution in another section keeps RELA even when
    // neighbouring sections have nonempty CREL encodings.
    case.assemble("x86_64", "ordinary", ".section .other,\"aw\"\n.quad f\n");
    case.link("ld.lld", &["-r", "c.o", "ordinary.o", "-o", "mixed.o"]);
    let headers = case.readelf("-SW", "mixed.o");
    assert!(headers.contains(".crel.text"), "{headers}");
    let (_, names) = case.section_bytes("mixed.o", ".shstrtab");
    assert!(!names.split(|&b| b == 0).any(|s| s == b".text" || s == b".other"));
    assert!(
        headers.lines().any(|line| {
            let mut fields = line.split_whitespace().skip_while(|&field| field != ".rela.other");
            fields.nth(1) == Some("RELA")
        }),
        "{headers}"
    );
}

/// GNU ld 2.42 and LLD 23 fill the gap a script `. = ALIGN(N)` (or `. += N`)
/// opens after the last input of an executable output section with the target's
/// code fill in `-r` output as in final links: x86-64 GNU writes multi-byte
/// NOPs (`66 2e 0f 1f 84 00 00 00 00 00 0f 1f 40 00`), LLD writes `0xcc` traps.
#[test]
fn partial_link_fills_trailing_script_gaps_in_code_sections() {
    skip_unless!(available("llvm-mc") && available("llvm-objcopy"), "skipping: llvm-mc or llvm-objcopy unavailable");
    let case = Case::new();
    case.assemble("x86_64", "c", ".text\nnop\nret\n");
    std::fs::write(case.dir.join("v.ld"), "SECTIONS { .text : { *(.text) . = ALIGN(16); } }\n").unwrap();
    let gnu: &[u8] = &[0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0, 0x0f, 0x1f, 0x40, 0];
    for (linker, fill) in [("ld", gnu.to_vec()), ("ld.lld", vec![0xcc; 14])] {
        case.link(linker, &["-r", "-T", "v.ld", "c.o", "-o", "x.o"]);
        command_in("llvm-objcopy", &case.dir)
            .args(["-O", "binary", "--only-section=.text", "x.o", "text.bin"])
            .checked_output();
        let text = std::fs::read(case.dir.join("text.bin")).unwrap();
        assert_eq!(text.len(), 16, "{linker}");
        assert_eq!(&text[..2], &[0x90, 0xc3], "{linker}");
        assert_eq!(&text[2..], &fill[..], "{linker}: {text:02x?}");
    }
}

/// GNU ld 2.42 gives a section it compresses with `--compress-debug-sections`
/// the compression header's alignment (`sh_addralign` 8 for ELF64, 4 for ELF32)
/// and an aligned file offset, in `-r` output exactly as in final links.
#[test]
fn gnu_partial_link_aligns_compressed_debug_sections() {
    skip_unless!(available("llvm-mc") && available("llvm-readelf"), "skipping: llvm-mc or llvm-readelf unavailable");
    let case = Case::new();
    case.assemble(
        "x86_64",
        "d",
        ".text\nret\n.section .debug_info,\"\",@progbits\n.fill 256,1,7\n\
         .section .debug_line,\"\",@progbits\n.fill 300,1,3\n",
    );
    case.link("ld", &["-r", "--compress-debug-sections=zlib", "d.o", "-o", "x.o"]);
    let headers = case.readelf("-SW", "x.o");
    for name in [".debug_info", ".debug_line"] {
        let row = headers.lines().find(|line| line.contains(name)).unwrap_or_else(|| panic!("{headers}"));
        let fields: Vec<&str> = row.split_whitespace().skip_while(|field| *field != name).collect();
        assert!(fields.contains(&"C"), "{name} not compressed: {row}");
        let offset = u64::from_str_radix(fields[3], 16).unwrap();
        let align: u64 = fields.last().unwrap().parse().unwrap();
        assert_eq!((align, offset % 8), (8, 0), "{name}: {row}");
    }
}

#[test]
fn compressed_partial_link_preserves_shard_boundaries_and_an_aligned_raw_section() {
    skip_unless!(available("llvm-mc") && available("llvm-readelf"), "skipping: llvm-mc or llvm-readelf unavailable");
    let case = Case::new();
    case.assemble(
        "x86_64",
        "d",
        r#".section .debug_bulk,"",@progbits
           .fill 262143,1,7
           .fill 262149,1,3
           .section .debug_tiny,"",@progbits
           .p2align 12
           .byte 9,8,7"#,
    );
    let expected = case.section_bytes("d.o", ".debug_bulk").1;
    for linker in ["ld", "ld.lld"] {
        for flag in ["--compress-debug-sections=zlib", "--compress-debug-sections=zstd"] {
            case.link(linker, &["-r", flag, "d.o", "-o", "packed.o"]);
            let (bulk, data) = case.section_bytes("packed.o", ".debug_bulk");
            assert!(data.len() < expected.len());
            let (at, tiny) = case.section_bytes("packed.o", ".debug_tiny");
            let align = if linker == "ld" { 8 } else { 4096 };
            assert_eq!(at, (bulk + data.len()).next_multiple_of(align), "{linker} {flag}");
            let headers = case.readelf("-SW", "packed.o");
            let row = headers.lines().find(|line| line.contains(".debug_tiny")).unwrap();
            assert_eq!(row.split_whitespace().last(), Some("4096"), "{row}");
            assert_eq!(tiny, [9, 8, 7]);
            case.link(linker, &["-r", "--compress-debug-sections=none", "packed.o", "-o", "raw.o"]);
            assert!(case.section_bytes("raw.o", ".debug_bulk").1 == expected, "{linker} {flag}");
        }
    }
}

#[test]
fn compressed_partial_links_write_relocations_at_their_final_offsets() {
    skip_unless!(available("llvm-mc") && available("llvm-readelf"), "skipping: llvm-mc or llvm-readelf unavailable");
    let case = Case::new();
    case.assemble(
        "x86_64",
        "data",
        r#".text
           .globl target
           target: ret
           .data
           .rept 65537
           .quad target+7
           .endr
           .section .debug_tiny,"",@progbits
           .byte 1"#,
    );
    case.assemble(
        "x86_64",
        "debug",
        r#".section .debug_bulk,"",@progbits
           .rept 65539
           .quad target-4
           .endr"#,
    );
    for linker in ["ld", "ld.lld"] {
        // With only a tiny debug section the encoder discards its stream.
        // The large table must still be written at the original offset.
        case.link(linker, &["-r", "--compress-debug-sections=none", "data.o", "-o", "plain.o"]);
        case.link(linker, &["-r", "--compress-debug-sections=zlib", "data.o", "-o", "packed.o"]);
        assert!(std::fs::read(case.dir.join("plain.o")).unwrap() == std::fs::read(case.dir.join("packed.o")).unwrap());
        case.link(linker, &["-r", "--compress-debug-sections=none", "data.o", "debug.o", "-o", "plain.o"]);
        for flag in ["--compress-debug-sections=zlib", "--compress-debug-sections=zstd"] {
            case.link(linker, &["-r", flag, "data.o", "debug.o", "-o", "packed.o"]);
            for (name, count) in [(".rela.data", 65537), (".rela.debug_bulk", 65539)] {
                let (original, expected) = case.section_bytes("plain.o", name);
                let (at, actual) = case.section_bytes("packed.o", name);
                assert!(at < original);
                assert_eq!(actual.len(), count * 24);
                assert!(actual == expected, "{linker} {flag} {name}");
            }
        }
        // Partial links hash the uncompressed image, including both tables
        // at their original offsets. Reuse packed.o to exercise stale bytes.
        let note = |flag, file| {
            case.link(linker, &["-r", "--build-id=sha1", flag, "data.o", "debug.o", "-o", file]);
            case.section_bytes(file, ".note.gnu.build-id").1
        };
        let plain = note("--compress-debug-sections=none", "plain.o");
        assert!(plain[16..].iter().any(|&byte| byte != 0));
        assert_eq!(note("--compress-debug-sections=zlib", "packed.o"), plain);
        assert_eq!(note("--compress-debug-sections=zstd", "packed.o"), plain);
    }
}

#[test]
fn gnu_partial_links_keep_address_alignment_without_padding_the_file() {
    skip_unless!(available("llvm-mc") && available("llvm-readelf"), "skipping: llvm-mc or llvm-readelf unavailable");
    let case = Case::new();
    let section = |file: &str, name: &str| {
        let headers = case.readelf("-SW", file);
        let row = headers.lines().find(|line| line.split_whitespace().any(|s| s == name)).unwrap();
        let fields: Vec<_> = row.split_whitespace().skip_while(|s| *s != name).collect();
        let address = u64::from_str_radix(fields[2], 16).unwrap();
        let offset = usize::from_str_radix(fields[3], 16).unwrap();
        assert_eq!(*fields.last().unwrap(), "65536", "{row}");
        (address, offset)
    };
    for (triple, emulation, word) in
        [("x86_64", "elf_x86_64", 8), ("i386", "elf_i386", 4), ("x86_64-unknown-linux-gnux32", "elf32_x86_64", 4)]
    {
        case.assemble(
            triple,
            "aligned",
            r#".text
               .globl _start
               _start: ret
               .section .first,"aw",@progbits
               .p2align 16
               .byte 91
               .section .second,"aw",@progbits
               .p2align 16
               .long _start
               .section .debug_large,"",@progbits
               .fill 8192,1,7"#,
        );
        for linker in ["ld.bfd", "ld.lld"] {
            for flag in ["--compress-debug-sections=none", "--compress-debug-sections=zlib"] {
                case.link(linker, &["-m", emulation, "-r", flag, "aligned.o", "-o", "partial.o"]);
                let (_, first) = section("partial.o", ".first");
                let (_, second) = section("partial.o", ".second");
                let bytes = std::fs::read(case.dir.join("partial.o")).unwrap();
                assert_eq!(bytes[first], 91);
                if linker == "ld.bfd" {
                    assert_eq!(first % word, 0);
                    assert_eq!(second, first + word, "{triple} {flag}");
                    assert!(bytes.len() < 16384);
                } else {
                    assert_eq!((first % 65536, second % 65536), (0, 0));
                }
                case.link(linker, &["-m", emulation, "-static", "partial.o", "-o", "final"]);
                let (a, first) = section("final", ".first");
                let (b, second) = section("final", ".second");
                assert!(a != b && (a | b) % 65536 == 0);
                let bytes = std::fs::read(case.dir.join("final")).unwrap();
                assert_eq!(bytes[first], 91);
                let entry = u32::from_le_bytes(bytes[24..28].try_into().unwrap());
                assert_ne!(entry, 0);
                assert_eq!(&bytes[second..second + 4], entry.to_le_bytes());
            }
        }
    }
}

#[test]
fn parallel_partial_relocations_keep_input_order_and_comdat_targets() {
    skip_unless!(available("llvm-mc"), "skipping: llvm-mc unavailable");
    let case = Case::new();
    // The first input wins the group. GNU redirects discarded section
    // references to it, while LLD writes tombstones. Each .text also
    // contributes a different offset to the merged section symbol.
    case.assemble(
        "x86_64",
        "group",
        r#".text
           .long 0
           .section .text.pick,"axG",@progbits,pick,comdat
           .globl pick
           pick: .long 0
           .section .debug_info,"",@progbits
           .rept 4097
           .quad .text.pick + 3
           .quad .text + 1
           .endr
           .section .debug_ranges,"",@progbits
           .quad .text.pick"#,
    );
    for linker in ["ld", "ld.lld"] {
        let link = |workers: &str| {
            uncached_in(case.dir.join(linker), &case.dir)
                .args(["--no-fork", "-r", workers, "-o", "result.o"])
                .args(["group.o"; 8])
                .checked_output();
            std::fs::read(case.dir.join("result.o")).unwrap()
        };
        assert!(link("--threads=1") == link("--threads=4"), "{linker}");
    }
}

#[test]
fn parallel_partial_relocations_report_the_first_input_error() {
    skip_unless!(available("llvm-mc"), "skipping: llvm-mc unavailable");
    let case = Case::new();
    // Both final .reloc directives name the end of their section. The
    // first input has a much longer valid prefix before its bad record.
    for (name, count) in [("first", 65536), ("last", 1)] {
        case.assemble(
            "x86_64",
            name,
            &format!(
                ".text\n.long 0\n.section .debug_{name},\"\",@progbits\n\
                 .rept {count}\n.quad .text\n.endr\n.reloc ., R_X86_64_64, .text\n"
            ),
        );
    }
    for linker in ["ld", "ld.lld"] {
        for workers in ["--threads=1", "--threads=4"] {
            let result = uncached_in(case.dir.join(linker), &case.dir)
                .args(["--no-fork", "-r", workers, "first.o", "last.o", "-o", "result.o"])
                .output()
                .unwrap();
            let error = String::from_utf8_lossy(&result.stderr);
            assert!(!result.status.success());
            assert!(error.contains("outside section .debug_first"), "{linker} {workers}: {error}");
        }
    }
}

/// GNU ld 2.42's built-in `-r` script (`ld --verbose -r`, the same on every ELF
/// emulation) has two statements that rename inputs: `.text 0 : { *(.text
/// .stub) ... }` and `.gnu_extab 0 : ONLY_IF_RO { *(.gnu_extab*) }`, so `.stub`
/// joins `.text` and `.gnu_extab.foo` joins `.gnu_extab` in the partial object
/// (other suffixed names such as `.debug_line.foo` stay separate under `-r`).
#[test]
fn gnu_partial_link_renames_stub_and_gnu_extab_inputs() {
    skip_unless!(available("llvm-mc") && available("llvm-readelf"), "skipping: llvm-mc or llvm-readelf unavailable");
    let case = Case::new();
    case.assemble(
        "x86_64",
        "a",
        ".text\nret\n.section .stub,\"ax\",@progbits\nnop\n.section .gnu_extab,\"a\",@progbits\n.byte 1\n\
         .section .gnu_extab.foo,\"a\",@progbits\n.byte 2\n",
    );
    case.link("ld", &["-r", "a.o", "-o", "r.o"]);
    let headers = case.readelf("-SW", "r.o");
    assert!(!headers.contains(".stub") && !headers.contains(".gnu_extab.foo"), "{headers}");
    assert_eq!(case.section_size("r.o", ".text"), 2, "{headers}");
    assert_eq!(case.section_size("r.o", ".gnu_extab"), 2, "{headers}");
}

#[test]
fn lld_partial_merge_preserves_named_and_section_references() {
    skip_unless!(available("llvm-mc") && available("llvm-readelf"), "skipping: llvm-mc or llvm-readelf unavailable");
    let case = Case::new();
    case.assemble("x86_64", "m1", ".section .rodata.str1.1,\"aMS\",@progbits,1\n.asciz \"dup\"\n");
    case.assemble(
        "x86_64",
        "m2",
        concat!(
            ".section .rodata.str1.1,\"aMS\",@progbits,1\n.Lanonymous: .asciz \"dup\"\n",
            ".globl named_string\nnamed_string: .asciz \"up\"\n",
            ".data\npointer1: .quad .rodata.str1.1 + 4\npointer2: .quad named_string\n",
            ".text\n.globl _start\n_start: mov pointer1(%rip), %rax\ncmpb $117, (%rax)\njne 1f\n",
            "mov pointer2(%rip), %rax\ncmpb $117, (%rax)\njne 1f\n",
            "lea named_string(%rip), %rax\ncmpb $117, (%rax)\njne 1f\n",
            "lea .Lanonymous(%rip), %rax\ncmpb $100, (%rax)\njne 1f\nmov $42, %edi\njmp 2f\n",
            "1: mov $1, %edi\n2: mov $60, %eax\nsyscall\n",
        ),
    );
    for optimization in ["-O0", "-O2"] {
        case.link("ld.lld", &["-r", optimization, "m1.o", "m2.o", "-o", "r.o"]);
        assert_eq!(case.section_size("r.o", ".rodata.str1.1"), 7);
        case.link("ld.lld", &["r.o", "-o", "final"]);
        let status = Command::new(case.dir.join("final")).status().unwrap();
        assert_eq!(status.code(), Some(42));
    }
}
