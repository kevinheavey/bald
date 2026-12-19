#![cfg(not(windows))]

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::{TestDir, run};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_elf::elf_script::system_ld;
use bald_test_support_lld::{Flavor, reference_lld_path};
use std::path::{Path, PathBuf};
use std::process::Command;

/// Exits with the 32-bit value at `x` (7), read PC-relatively, so it runs
/// as a PIE with no dynamic relocations.
const PROGRAM: &str = ".text\n.globl _start\n_start: lea x(%rip), %rax\nmov (%rax), %edi\n\
     mov $60, %eax\nsyscall\n.section .rodata,\"a\"\n.quad 1\n.data\n.p2align 2\nx: .long 7\n";

/// One program header as readelf prints it.
#[derive(Debug)]
struct Phdr {
    kind: String,
    offset: u64,
    vaddr: u64,
    filesz: u64,
    /// `R`, `RE`, `RWE` and so on: readelf's flags without the blanks.
    flags: String,
    align: u64,
}

fn hex(field: &str) -> u64 {
    u64::from_str_radix(field.trim_start_matches("0x"), 16).unwrap()
}

fn phdrs(image: &Path) -> Vec<Phdr> {
    let listing = readelf_stdout(&["-lW"], image);
    listing
        .lines()
        .skip_while(|line| !line.starts_with("Program Headers:"))
        .skip(2)
        .take_while(|line| !line.trim().is_empty())
        .filter(|line| !line.trim_start().starts_with('['))
        .map(|line| {
            let f: Vec<&str> = line.split_whitespace().collect();
            Phdr {
                kind: f[0].to_owned(),
                offset: hex(f[1]),
                vaddr: hex(f[2]),
                filesz: hex(f[4]),
                flags: f[6..f.len() - 1].concat(),
                align: hex(f[f.len() - 1]),
            }
        })
        .collect()
}

fn kinds(image: &Path) -> Vec<String> {
    phdrs(image).into_iter().map(|p| p.kind).collect()
}

fn loads(image: &Path) -> Vec<(String, u64)> {
    (phdrs(image).into_iter()).filter(|p| p.kind == "LOAD").map(|p| (p.flags, p.align)).collect()
}

#[derive(Clone, Copy, Debug)]
enum Linker {
    /// bald run as ld.
    Bald,
    /// bald run as ld.lld.
    BaldLld,
    GnuLd,
    Lld,
}

fn linkers(have_gnu: bool) -> impl Iterator<Item = Linker> {
    [Linker::Bald, Linker::BaldLld, Linker::GnuLd, Linker::Lld]
        .into_iter()
        .filter(move |linker| have_gnu || !matches!(linker, Linker::GnuLd))
}

fn link(t: &TestDir, linker: Linker, args: &[&str], object: &Path, name: &str) -> PathBuf {
    let program: PathBuf = match linker {
        Linker::Bald => bald_test_support_base::bald_bfd_executable(),
        Linker::BaldLld => bald_as(t.dir.path(), "ld.lld"),
        Linker::GnuLd => system_ld().expect("GNU ld").into(),
        Linker::Lld => reference_lld_path(Flavor::LdLld),
    };
    let path = t.path(name);
    let out = Command::new(program).args(args).arg(object).arg("-o").arg(&path).output().unwrap();
    assert!(out.status.success(), "{linker:?} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    path
}

/// A dynamic image whose script leaves no room for the headers below its
/// first section, and that has no interpreter (a PIE under
/// `--no-dynamic-linker`, a shared library), gets no PT_PHDR from GNU ld or
/// lld, and no entry in its place. With an interpreter the headers get a
/// LOAD of their own below the first section, as in GNU ld (lld maps them
/// nowhere and keeps PT_INTERP without PT_PHDR, an image glibc's loader
/// cannot start), so PT_PHDR and PT_INTERP stay.
#[test]
fn script_without_room_for_headers_writes_no_null_program_header() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.object("p.s", PROGRAM);
    let script = t.write(
        "s.ld",
        "SECTIONS { . = 0x20000; .rodata : { *(.rodata) } .text ALIGN(0x1000) : { *(.text) }\n\
         .dynamic ALIGN(0x1000) : { *(.dynamic) } .data ALIGN(0x1000) : { *(.data) } }\n",
    );
    let script = script.to_str().unwrap();
    let have_gnu = system_ld().is_some();
    for (args, runs) in [(&["-pie", "--no-dynamic-linker"][..], true), (&["-shared"][..], false)] {
        let args: Vec<&str> = args.iter().copied().chain(["-T", script]).collect();
        for linker in linkers(have_gnu) {
            let image = link(&t, linker, &args, &obj, "out");
            let kinds = kinds(&image);
            assert!(!kinds.iter().any(|k| k == "NULL" || k == "PHDR"), "{linker:?} {args:?}: {kinds:?}");
            if runs && matches!(linker, Linker::Bald | Linker::BaldLld) {
                assert_eq!(run(&image).status.code(), Some(7), "{linker:?} {args:?}");
            }
        }
        // Run as ld, the table is GNU ld's (whose LOADs it shares here).
        if have_gnu {
            let ours = link(&t, Linker::Bald, &args, &obj, "ours");
            let theirs = link(&t, Linker::GnuLd, &args, &obj, "theirs");
            let keep = |k: &String| k != "GNU_STACK";
            let ours: Vec<String> = kinds(&ours).into_iter().filter(keep).collect();
            let theirs: Vec<String> = kinds(&theirs).into_iter().filter(keep).collect();
            assert_eq!(ours, theirs, "{args:?}");
        }
    }
    let loader = "/lib64/ld-linux-x86-64.so.2";
    let args = ["-pie", "--dynamic-linker", loader, "-T", script];
    for linker in linkers(have_gnu) {
        let image = link(&t, linker, &args, &obj, "interp");
        let headers = phdrs(&image);
        if matches!(linker, Linker::BaldLld | Linker::Lld) {
            assert_eq!(headers[0].kind, "INTERP", "{linker:?}: {headers:?}");
            assert!(!headers.iter().any(|p| p.kind == "PHDR" || p.kind == "NULL"));
            assert!(headers.iter().filter(|p| p.kind == "LOAD").all(|p| p.offset != 0));
            continue;
        }
        assert_eq!(
            headers[..2].iter().map(|p| p.kind.as_str()).collect::<Vec<_>>(),
            ["PHDR", "INTERP"],
            "{linker:?}: {headers:?}"
        );
        // The LOAD of the headers starts the file, below the first section at 0x20000.
        let load = headers.iter().find(|p| p.kind == "LOAD").unwrap();
        assert!(
            load.offset == 0 && load.vaddr < 0x20000 && load.filesz >= headers[0].filesz + 0x40,
            "{linker:?}: {headers:?}"
        );
        if Path::new(loader).exists() && !matches!(linker, Linker::GnuLd) {
            assert_eq!(run(&image).status.code(), Some(7), "{linker:?}");
        }
    }
    let image = link(&t, Linker::Lld, &args, &obj, "lld-interp");
    let lld = kinds(&image);
    assert!(lld.contains(&"INTERP".to_owned()) && !lld.contains(&"PHDR".to_owned()), "{lld:?}");
}

/// `-N` and `-n` turn off demand paging for script layouts too: GNU ld
/// (`_bfd_elf_map_sections_to_segments` without D_PAGED) ends a segment only
/// for a load-address break, a skipped page or loaded bytes after NOBITS ones,
/// so code, read-only data and data a page apart make one RWE LOAD; lld ends
/// one only where permissions change, and under `-N` every section is RWX, so
/// one RWE LOAD there and R E, R, RW under `-n`. GNU ld's `-N` also makes code
/// writable. p_align is the widest section's alignment, as in both. GNU-mode
/// Bald also preserves Linux page congruence so these fixed-VMA images execute.
/// LLD mode packs nonpaging images as LLD does; such scripts need not be
/// loadable by Linux's ELF loader. A separate SIZEOF_HEADERS control below
/// gives every linker a runnable -N image without requiring LLD mode to use
/// GNU's file-offset policy.
#[test]
fn script_layouts_follow_omagic_and_nmagic_segments() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.object("p.s", PROGRAM);
    let spread = t.write(
        "spread.ld",
        "SECTIONS { .text 0x400000 : { *(.text) } .rodata 0x401000 : { *(.rodata) }\n\
         .data 0x402000 : { *(.data) } }\n",
    );
    // A page skipped after the code ends GNU ld's segment; lld's -N LOAD
    // spans the gap.
    let gap = t.write(
        "gap.ld",
        "SECTIONS { .text 0x400000 : { *(.text) } .rodata 0x403000 : { *(.rodata) }\n\
         .data 0x404000 : { *(.data) } }\n",
    );
    let have_gnu = system_ld().is_some();
    type Loads<'a> = &'a [(&'a str, u64)];
    let cases: [(&Path, &str, Loads<'_>, Loads<'_>); 4] = [
        (&spread, "-N", &[("RWE", 4)], &[("RWE", 4)]),
        (&spread, "-n", &[("RWE", 4)], &[("RE", 1), ("R", 1), ("RW", 4)]),
        // GNU ld's -N makes code writable.
        (&gap, "-N", &[("RWE", 1), ("RW", 4)], &[("RWE", 4)]),
        (&gap, "-n", &[("RE", 1), ("RW", 4)], &[("RE", 1), ("R", 1), ("RW", 4)]),
    ];
    let owned = |list: Loads<'_>| -> Vec<(String, u64)> {
        (list.iter()).map(|&(flags, align)| (flags.to_owned(), align)).collect()
    };
    for (script, flag, gnu, lld) in cases {
        let args = [flag, "-T", script.to_str().unwrap()];
        for (linker, expected, reference) in [(Linker::Bald, gnu, Linker::GnuLd), (Linker::BaldLld, lld, Linker::Lld)] {
            let ours = link(&t, linker, &args, &obj, "ours");
            assert_eq!(loads(&ours), owned(expected), "{linker:?} {args:?}");
            for p in phdrs(&ours).iter().filter(|p| p.kind == "LOAD") {
                assert_eq!(p.offset % p.align.max(1), p.vaddr % p.align.max(1), "{linker:?} {args:?}");
                if matches!(linker, Linker::Bald) {
                    assert_eq!(p.offset % 0x1000, p.vaddr % 0x1000, "{linker:?} {args:?}");
                }
            }
            if matches!(linker, Linker::Bald) {
                assert_eq!(run(&ours).status.code(), Some(7), "{linker:?} {args:?}");
            }
            if matches!(reference, Linker::GnuLd) && !have_gnu {
                continue;
            }
            let theirs = link(&t, reference, &args, &obj, "theirs");
            assert_eq!(loads(&theirs), owned(expected), "{reference:?} {args:?}");
        }
    }
    // Under -N one LOAD spans the script's virtual gaps. Matching the first
    // VMA to its header-sized file offset makes the whole image page-congruent
    // without adding page padding, for GNU, LLD23 and both Bald personalities.
    let runnable = t.write(
        "runnable.ld",
        "SECTIONS { .text (0x400000 + SIZEOF_HEADERS) : { *(.text) }\n\
         .rodata 0x401000 : { *(.rodata) } .data 0x402000 : { *(.data) } }\n",
    );
    for linker in linkers(have_gnu) {
        let image = link(&t, linker, &["-N", "-T", runnable.to_str().unwrap()], &obj, "runnable");
        assert_eq!(loads(&image), owned(&[("RWE", 4)]), "{linker:?}");
        for p in phdrs(&image).iter().filter(|p| p.kind == "LOAD") {
            assert_eq!(p.offset % 0x1000, p.vaddr % 0x1000, "{linker:?}");
        }
        assert_eq!(run(&image).status.code(), Some(7), "{linker:?}");
    }
}

/// A declared segment holding the program-header table (`PHDRS`) takes the
/// table's alignment, the word, and one holding the ELF header
/// (`FILEHDR`) at least 1: lld aligns a segment to its widest member, the
/// headers included, and GNU ld gives both the word. Run as ld.lld, bald
/// wrote 0 for both.
#[test]
fn declared_header_segments_take_the_headers_alignment() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.object("p.s", PROGRAM);
    let script = t.write(
        "phdrs.ld",
        "PHDRS { hdr PT_PHDR PHDRS; ehdr PT_NOTE FILEHDR; interp PT_INTERP;\n\
         text PT_LOAD FILEHDR PHDRS; data PT_LOAD; dyn PT_DYNAMIC; }\n\
         SECTIONS { . = SIZEOF_HEADERS; .interp : { *(.interp) } :text :interp\n\
         .text : { *(.text) } :text .rodata : { *(.rodata) } :text\n\
         . = ALIGN(0x1000); .data : { *(.data) } :data .dynamic : { *(.dynamic) } :data :dyn }\n",
    );
    let loader = "/lib64/ld-linux-x86-64.so.2";
    let args = ["-pie", "--dynamic-linker", loader, "-T", script.to_str().unwrap()];
    let aligns = |image: &Path| -> Vec<(String, u64)> {
        (phdrs(image).into_iter())
            .filter(|p| matches!(p.kind.as_str(), "PHDR" | "NOTE"))
            .map(|p| (p.kind, p.align))
            .collect()
    };
    let mut cases = vec![(Linker::BaldLld, Linker::Lld, 1)];
    if system_ld().is_some() {
        cases.push((Linker::Bald, Linker::GnuLd, 8));
    }
    for (ours, reference, filehdr) in cases {
        let expected = vec![("PHDR".to_owned(), 8), ("NOTE".to_owned(), filehdr)];
        let theirs = link(&t, reference, &args, &obj, "theirs");
        assert_eq!(aligns(&theirs), expected, "{reference:?}");
        let image = link(&t, ours, &args, &obj, "ours");
        assert_eq!(aligns(&image), expected, "{ours:?}");
        if Path::new(loader).exists() {
            assert_eq!(run(&image).status.code(), Some(7), "{ours:?}");
        }
    }
}

/// The loader-visible parts of a dynamic table: its entries other than
/// DT_NULL, in order of tag, as readelf prints them.
fn dynamic_entries(image: &Path) -> Vec<String> {
    let mut entries: Vec<String> = (readelf_stdout(&["-dW"], image).lines())
        .filter(|line| line.trim_start().starts_with("0x") && !line.contains("(NULL)"))
        .map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect();
    entries.sort();
    entries
}

/// Each relocation the dynamic table names (not `-q`'s), as readelf prints it.
fn dynamic_relocations(image: &Path) -> Vec<String> {
    (readelf_stdout(&["-rWD"], image).lines())
        .filter(|line| line.split_whitespace().nth(2).is_some_and(|kind| kind.starts_with("R_")))
        .map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect()
}

fn elf_type(image: &Path) -> String {
    let header = readelf_stdout(&["-hW"], image);
    let line = header.lines().find(|line| line.trim_start().starts_with("Type:")).unwrap();
    line.split_whitespace().nth(1).unwrap().to_owned()
}

/// GNU ld lays a PIE out unpaged under `-n` or `-N` with the non-PIE
/// `-n`/`-N` script: a fixed-address ET_EXEC (its lowest LOAD is not at 0)
/// that keeps DF_1_PIE and its relative relocations. It refuses only the
/// images whose PT_PHDR no LOAD covers. Such a PIE gets one wherever it has
/// an interpreter, and without PHDRS an unpaged layout maps no headers. So
/// edk2's firmware links (PHDRS without PT_PHDR, `.interp` discarded) and
/// `--no-dynamic-linker` PIEs link, and a plain `ld -pie -n x.o` fails, also
/// in bald, which leaves GNU ld's default interpreter out of a PIE but not
/// its refusal.
#[test]
fn unpaged_pies_link_where_gnu_ld_links_them() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.object("p.s", &format!("{PROGRAM}.p2align 3\np: .quad x\n"));
    // As edk2's GccBase.lds lays firmware out, without the output sections
    // GNU ld and bald fill differently (.eh_frame, an INFO .rela) and with
    // the dynamic table, whose spare DT_NULL slots differ, last.
    let firmware = t.write(
        "firmware.ld",
        "PHDRS { text PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); dynamic PT_DYNAMIC FLAGS(4); }\n\
         SECTIONS { . = PECOFF_HEADER_SIZE;\n\
         .text : ALIGN(0x1000) { *(.text .text.*) *(.rodata .rodata.*) } :text\n\
         .data ALIGN(ALIGNOF(.text)) : ALIGN(0x1000) { *(.data .data.*) *(.bss .bss.*) } :data\n\
         .rela.dyn : { *(.rela .rela.*) } :data\n\
         .dynamic : { *(.dynamic) } :data :dynamic\n\
         /DISCARD/ : { *(.interp) *(.dynsym) *(.dynstr) *(.hash .gnu.hash) *(.eh_frame) *(.note.gnu.property) } }\n",
    );
    let firmware = firmware.to_str().unwrap();
    let plain = t.write("plain.ld", "SECTIONS { . = SIZEOF_HEADERS; .text : { *(.text) } .data : { *(.data) } }\n");
    let plain = plain.to_str().unwrap();
    let have_gnu = system_ld().is_some();
    let loader = "--dynamic-linker=/lib64/ld-linux-x86-64.so.2";
    let mut refusers = vec![(Linker::Bald, bald_test_support_base::bald_bfd_executable())];
    refusers.extend(system_ld().map(|gnu| (Linker::GnuLd, PathBuf::from(gnu))));
    for magic in ["-n", "-N"] {
        let edk2 = ["-pie", magic, "-q", loader, "--defsym=PECOFF_HEADER_SIZE=0x228", "-z", "notext", "-T", firmware];
        let ours = link(&t, Linker::Bald, &edk2, &obj, "firmware");
        let headers = phdrs(&ours);
        let summary: Vec<_> = headers.iter().map(|p| (p.kind.as_str(), p.vaddr, p.flags.as_str())).collect();
        assert_eq!(summary, [("LOAD", 0x1000, "RE"), ("LOAD", 0x2000, "RW"), ("DYNAMIC", 0x2028, "R")], "{magic}");
        assert_eq!(elf_type(&ours), "EXEC", "{magic}");
        assert!(dynamic_entries(&ours).iter().any(|entry| entry.ends_with("Flags: PIE")), "{magic}");
        assert_eq!(dynamic_relocations(&ours).len(), 1, "{magic}");
        if have_gnu {
            let theirs = link(&t, Linker::GnuLd, &edk2, &obj, "firmware-gnu");
            // bald's dynamic table keeps spare DT_NULL slots, so the data
            // segment and PT_DYNAMIC are longer; where they are is ld's.
            let place = |image: &Path| -> Vec<(String, u64, u64, String, u64)> {
                (phdrs(image).into_iter()).map(|p| (p.kind, p.offset, p.vaddr, p.flags, p.align)).collect()
            };
            assert_eq!(place(&ours), place(&theirs), "{magic}");
            assert_eq!(headers[0].filesz, phdrs(&theirs)[0].filesz, "{magic}");
            assert_eq!(elf_type(&theirs), "EXEC", "{magic}");
            assert_eq!(dynamic_entries(&ours), dynamic_entries(&theirs), "{magic}");
            assert_eq!(dynamic_relocations(&ours), dynamic_relocations(&theirs), "{magic}");
        }
        // Without a script ld's -n/-N layout starts at 0x400000 + headers.
        let static_pie = ["-pie", magic, "--no-dynamic-linker"];
        let ours = link(&t, Linker::Bald, &static_pie, &obj, "no-interp");
        let kinds_and_places = |image: &Path| -> Vec<(String, u64, u64)> {
            (phdrs(image).into_iter()).filter(|p| p.kind != "GNU_STACK").map(|p| (p.kind, p.offset, p.vaddr)).collect()
        };
        assert_eq!(kinds_and_places(&ours)[0], ("LOAD".to_owned(), 0xb0, 0x4000b0), "{magic}");
        assert_eq!(elf_type(&ours), "EXEC", "{magic}");
        assert_eq!(run(&ours).status.code(), Some(7), "{magic}");
        if have_gnu {
            let theirs = link(&t, Linker::GnuLd, &static_pie, &obj, "no-interp-gnu");
            let types = |image: &Path| -> Vec<String> {
                kinds_and_places(image).into_iter().map(|(kind, _, _)| kind).collect()
            };
            assert_eq!(types(&ours), types(&theirs), "{magic}");
            assert_eq!(kinds_and_places(&ours)[0], kinds_and_places(&theirs)[0], "{magic}");
            assert_eq!(dynamic_relocations(&ours).len(), dynamic_relocations(&theirs).len(), "{magic}");
        }
        // An interpreter, GNU ld's default or a named one, needs a PT_PHDR
        // that no unpaged LOAD covers, with or without a script.
        for args in [&["-pie", magic][..], &["-pie", magic, loader], &["-pie", magic, "-T", plain]] {
            for (linker, program) in &refusers {
                let out = Command::new(program).args(args).arg(&obj).arg("-o").arg(t.path("refused")).output().unwrap();
                let stderr = String::from_utf8_lossy(&out.stderr);
                assert!(
                    !out.status.success() && stderr.contains("PHDR segment not covered by LOAD segment"),
                    "{linker:?} {args:?}: {stderr}"
                );
            }
        }
    }
}

/// Run as ld.lld, a LOAD that starts with NOBITS keeps its page-congruent
/// file offset as the file cursor, as LLD's `computeFileOffset` does. Without
/// that, the read-only LOAD after a lone `.bss` reused `.text`'s file page and
/// mapped code over the `.bss` page, and a `.tbss` that starts PT_TLS at the
/// end of a declared LOAD stretched p_filesz over the symbol tables written
/// after it. Each program exits with its `.bss` bytes ORed together: zero.
#[test]
fn lld_nobits_first_sections_keep_their_file_offset() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let bss = t.object(
        "bss.s",
        ".globl _start\n.text\n_start: lea zb(%rip), %rsi\nxor %edi, %edi\nmov $256, %ecx\n\
         1: or (%rsi), %dil\ninc %rsi\ndec %ecx\njnz 1b\nmov $60, %eax\nsyscall\n\
         .section .rodata,\"a\"\n.asciz \"readonly\"\n.data\n.quad 1\n\
         .section .tbss,\"awT\",@nobits\n.zero 8\n.bss\nzb: .zero 256\n",
    );
    let scripts = [
        "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text ALIGN(0x1000) : { *(.text) }\n\
         .bss ALIGN(0x10000) : { *(.bss) } .rodata : { *(.rodata) } .data : { *(.data) }\n\
         .tbss : { *(.tbss) } }\n",
        "PHDRS { text PT_LOAD FILEHDR PHDRS; bss PT_LOAD; ro PT_LOAD; }\n\
         SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text ALIGN(0x1000) : { *(.text) } :text\n\
         .bss ALIGN(0x10000) : { *(.bss) } :bss .rodata : { *(.rodata) *(.data) } :ro .tbss : { *(.tbss) } :ro }\n",
        "PHDRS { text PT_LOAD FILEHDR PHDRS; data PT_LOAD; tls PT_TLS; }\n\
         SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text) *(.rodata) } :text\n\
         . = ALIGN(0x1000); .data : { *(.data) } :data .bss : { *(.bss) } :data\n\
         . = ALIGN(0x1000); .tbss : { *(.tbss) } :data :tls }\n",
    ];
    for (index, script) in scripts.into_iter().enumerate() {
        let name = format!("s{index}.ld");
        let path = t.write(&name, script);
        let image = link(&t, Linker::BaldLld, &["-T", path.to_str().unwrap()], &bss, &format!("out{index}"));
        assert_eq!(run(&image).status.code(), Some(0), "script {index}: {:?}", phdrs(&image));
    }
}

/// GNU ld refuses two PHDRS layouts that lld takes: headers (`FILEHDR`,
/// `PHDRS`) in a segment with sections that is neither a LOAD nor a PHDR
/// (BFD PR 17512), and a PT_DYNAMIC whose first section is not `.dynamic`.
/// GNU-mode Bald refuses them too, rather than writing a table the loader
/// misreads; LLD mode keeps lld's acceptance.
#[test]
fn gnu_refuses_headers_in_non_load_segments_and_dynamic_not_first() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let obj = t.object("p.s", PROGRAM);
    let headers = t.write(
        "headers.ld",
        "PHDRS { text PT_LOAD FILEHDR PHDRS; dynamic PT_DYNAMIC FILEHDR; data PT_LOAD; }\n\
         SECTIONS { . = SIZEOF_HEADERS; .text : { *(.text) } :text .rodata : { *(.rodata) }\n\
         .dynamic : { *(.dynamic) } :dynamic .data : { *(.data) } :data }\n",
    );
    let dynamic = t.write(
        "dynamic.ld",
        "PHDRS { text PT_DYNAMIC; }\nSECTIONS { .text : { *(.text) } :text .data : { *(.data) } }\n",
    );
    let have_gnu = system_ld().is_some();
    for (script, message) in [
        (&headers, "non-load segment 1 includes file header and/or program header"),
        (&dynamic, "the first section in the PT_DYNAMIC segment is not the .dynamic section"),
    ] {
        let args = ["-shared", "-z", "now", "-T", script.to_str().unwrap()];
        let refused = |program: PathBuf| {
            let out = Command::new(program).args(args).arg(&obj).arg("-o").arg(t.path("out")).output().unwrap();
            assert!(!out.status.success(), "{script:?} linked");
            String::from_utf8_lossy(&out.stderr).into_owned()
        };
        let ours = refused(bald_test_support_base::bald_bfd_executable());
        assert!(ours.contains(message), "{ours}");
        if have_gnu {
            refused(system_ld().unwrap().into());
        }
        link(&t, Linker::BaldLld, &args, &obj, "lld-mode");
        link(&t, Linker::Lld, &args, &obj, "lld");
    }
}
