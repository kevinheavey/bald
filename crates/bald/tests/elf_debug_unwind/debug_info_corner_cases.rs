#![cfg(target_os = "linux")]
use bald_test_support_drivers::{CheckedCommand, ScratchDir, scratch_dir, uncached_in};
use std::process::Command;

use bald_test_support_base::bald_bfd_executable;

struct Case {
    dir: ScratchDir,
}

impl Case {
    fn new(source: &str, as_args: &[&str]) -> Self {
        let dir = scratch_dir();
        std::fs::write(dir.join("a.s"), source).unwrap();
        Command::new("as").args(as_args).args(["a.s", "-o", "a.o"]).current_dir(&dir).checked_output();
        bald_test_support_base::stage_bfd_linker(bald_bfd_executable(), dir.join("ld")).unwrap();
        Self { dir }
    }

    fn link(&self, args: &[&str]) {
        uncached_in(self.dir.join("ld"), &self.dir)
            .arg("--no-fork")
            .arg("a.o")
            .args(args)
            .args(["-o", "out"])
            .checked_output();
    }

    /// (name, file offset, sh_addralign) of every SHF_COMPRESSED section.
    fn compressed_sections(&self) -> Vec<(String, u64, u64)> {
        let out = Command::new("readelf").args(["-SW", "out"]).current_dir(&self.dir).output().unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        text.lines()
            .filter_map(|line| {
                let line = line.trim_start().strip_prefix('[')?;
                let (_, rest) = line.split_once(']')?;
                let fields: Vec<&str> = rest.split_whitespace().collect();
                // Name Type Address Off Size ES [Flg] Lk Inf Al
                if fields.len() < 10 || !fields[6].contains('C') {
                    return None;
                }
                let offset = u64::from_str_radix(fields[3], 16).unwrap();
                let align = fields[fields.len() - 1].parse().unwrap();
                Some((fields[0].to_owned(), offset, align))
            })
            .collect()
    }
}

/// BFD's `bfd_compress_section_contents` (bfd/compress.c) gives every section it
/// compresses the compression header's alignment, 8 for ELFCLASS64 and 4 for
/// ELFCLASS32 (`sh_addralign`), and places it at a file offset with that
/// alignment; `ch_addralign` keeps the uncompressed alignment. GNU ld 2.42
/// `--compress-debug-sections=zlib` (also `-r`): `.debug_info ... C 0 0 8` at
/// offset 0x10a0.
#[test]
fn gnu_compressed_debug_sections_take_the_compression_header_alignment() {
    for (as_args, emulation, align) in [(&[][..], "elf_x86_64", 8), (&["--32"][..], "elf_i386", 4)] {
        let case = Case::new(
            ".text\n.globl _start\n_start: ret\n.section .debug_aaa,\"\",@progbits\n.byte 1,2,3\n\
             .section .debug_info,\"\",@progbits\n.fill 300,1,7\n",
            as_args,
        );
        case.link(&["-m", emulation, "--compress-debug-sections=zlib"]);
        let sections = case.compressed_sections();
        assert!(sections.iter().any(|(name, _, _)| name == ".debug_info"), "{emulation}: {sections:?}");
        for (name, offset, section_align) in &sections {
            assert_eq!(*section_align, align, "{emulation}: {name} sh_addralign");
            assert_eq!(offset % align, 0, "{emulation}: {name} file offset {offset:#x}");
        }
    }
}

/// Cross the parallel assembly threshold with two relocated contributions
/// and an alignment gap. The compressed section must decode to the same
/// bytes the ordinary writer lays out.
#[test]
fn parallel_debug_compression_preserves_relocations_and_padding() {
    if !bald_test_support_base::elf_tools::available("llvm-objcopy") {
        eprintln!("skipping: llvm-objcopy is missing");
        return;
    }
    let case = Case::new(
        ".text\n.globl _start\n_start: ret\n.section .debug_aaa,\"\",@progbits\n.quad _start\n.fill 131073,1,7\n",
        &[],
    );
    std::fs::write(
        case.dir.join("b.s"),
        ".section .debug_aaa,\"\",@progbits\n.p2align 6\n.quad _start+1\n.fill 131072,1,3\n",
    )
    .unwrap();
    Command::new("as").args(["b.s", "-o", "b.o"]).current_dir(&case.dir).checked_output();
    let dump = |file: &str| {
        Command::new("llvm-objcopy")
            .args(["--dump-section", ".debug_aaa=bytes", file, "copy"])
            .current_dir(&case.dir)
            .checked_output();
        std::fs::read(case.dir.join("bytes")).unwrap()
    };
    case.link(&["b.o", "--threads=1"]);
    let raw = dump("out");
    assert!(raw.len() > 256 * 1024);
    case.link(&["b.o", "--threads=4", "--compress-debug-sections=zlib"]);
    assert!(case.compressed_sections().iter().any(|(name, _, _)| name == ".debug_aaa"));
    Command::new("llvm-objcopy")
        .args(["--decompress-debug-sections", "out", "decoded"])
        .current_dir(&case.dir)
        .checked_output();
    let decoded = dump("decoded");
    assert_eq!(decoded.len(), raw.len());
    assert!(decoded == raw);
}
