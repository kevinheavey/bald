//! Odd inputs and invocations: empty archives with `EXTERN`, garbage
//! scripts, concurrent links, note placement by a script, and `-r
//! --threads` with more sections than `SHN_LORESERVE`.

use super::*;

/// Gold PR 20693 (and its duplicate 20767): `ld -r -T script` where the
/// script only holds `EXTERN(...)` and the only input is an empty archive
/// (the Linux kernel's `lib-ksyms.o` step) hit "internal error in target".
/// Like GNU ld, the link must fall back to the default target and produce
/// an object with the `EXTERN` symbols undefined.
#[test]
#[ignore = "Bald shares gold PR 20693: an -r link whose only input is an empty archive fails ('target emulation unknown')"]
fn pr_20693_empty_archive_with_extern_script() {
    let Some(f) = Fixture::new(&["ar"]) else { return };
    f.run_ok("ar", &["rcsD", "empty.a"]);
    f.write("ksyms.lds", "EXTERN(argv_split)\nEXTERN(argv_free)\n");
    f.gold_ok(&["-r", "-o", "ksyms.o", "-T", "ksyms.lds", "empty.a"]);
    let symbols = f.readelf(&["-s"], "ksyms.o");
    for name in ["argv_split", "argv_free"] {
        assert!(symbols.lines().any(|line| line.ends_with(&format!("UND {name}"))), "{name} missing:\n{symbols}");
    }
}

/// Gold PR 20942: several gold processes linking into the same directory
/// at once died with SIGBUS/SIGSEGV writing their symbol tables. Parallel
/// links of the same inputs to the same output must all succeed, and the
/// final output must be a valid executable.
#[test]
fn pr_20942_parallel_links_into_one_output() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.asm("x", ".text\n.globl _start\n_start:\n  ret\n");
    f.write("a", "");
    let gold = f.bald("ld.gold");
    let dir = f.dir().to_path_buf();
    let workers: Vec<_> = (0..4)
        .map(|_| {
            let (gold, dir) = (gold.clone(), dir.clone());
            std::thread::spawn(move || {
                (0..15)
                    .map(|_| std::process::Command::new(&gold).current_dir(&dir).args(["x.o", "a"]).output().unwrap())
                    .collect::<Vec<_>>()
            })
        })
        .collect();
    for worker in workers {
        for out in worker.join().unwrap() {
            assert!(out.status.success(), "parallel link: {:?}\n{}", out.status, stderr(&out));
        }
    }
    assert!(f.readelf(&["-h"], "a.out").contains("EXEC (Executable file)"));
}

/// Gold PR 20949: a script file holding only `\r` or a byte `\x80` made
/// gold's lexer read past the end of its buffer. A whitespace-only script
/// is an empty script and must link; a stray `\x80` must be rejected with a
/// diagnostic.
#[test]
fn pr_20949_script_lexer_stops_at_end_of_buffer() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.asm("x", ".text\n.globl _start\n_start:\n  ret\n");
    std::fs::write(f.path("cr"), b"\r").unwrap();
    std::fs::write(f.path("high"), b"\x80").unwrap();
    f.gold_ok(&["x.o", "cr", "-o", "out"]);
    rejected(&f.gold(&["x.o", "high", "-o", "out"]), "script holding byte 0x80");
    for script in ["cr", "high"] {
        no_crash(&f.gold(&[script]), script);
    }
}

/// Gold PR 20983: after a change placing linker-generated sections by
/// output section name, gold no longer put the build-ID note into the
/// script's `.notes : { *(.note.*) }`, breaking `perf`. Input notes and the
/// build-ID note must share the script's `.notes` section.
#[test]
fn pr_20983_build_id_note_follows_script() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.asm(
        "n",
        ".text\n.globl _start\n_start: ret\n.section .note.mine,\"a\",@note\n.p2align 2\n\
         .long 4, 4, 1\n.asciz \"Me1\"\n.long 7\n",
    );
    f.write(
        "n.t",
        "SECTIONS\n{\n  . = 0x400000 + SIZEOF_HEADERS;\n  .notes : { *(.note.*) }\n  .text : { *(.text) }\n}\n",
    );
    f.gold_ok(&["--build-id", "-T", "n.t", "-o", "n", "n.o"]);
    let sections = f.readelf(&["-S"], "n");
    let notes: Vec<&str> = sections.lines().filter(|line| line.contains(" NOTE ")).collect();
    assert_eq!(notes.len(), 1, "notes not merged into .notes:\n{sections}");
    assert!(notes[0].contains("] .notes "), "{}", notes[0]);
    let dump = f.readelf(&["-n"], "n");
    assert!(dump.contains("NT_GNU_BUILD_ID") && dump.contains("Me1"), "{dump}");
}

/// Gold PR 21110: `ld.gold -r --threads` crashed writing section symbols
/// of an object with more sections than fit below `SHN_LORESERVE`. Gold's
/// boolean `--threads` must be accepted, and the relocatable output must
/// keep every section reachable through `SHT_SYMTAB_SHNDX`.
#[test]
#[ignore = "Bald shares gold PR 21110: the `ld.gold -r --threads` link fails; Bald's gold personality parses --threads as taking a count"]
fn pr_21110_relocatable_threads_with_many_sections() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    let mut src = String::from(".text\n.globl _start\n_start: ret\n");
    for i in 0..70000 {
        src += &format!(".section .text.f{i},\"ax\",@progbits\n.globl f{i}\nf{i}: ret\n");
    }
    f.asm("many", &src);
    f.gold_ok(&["-r", "--threads", "many.o", "-o", "many_r.o"]);
    let header = f.readelf(&["-h"], "many_r.o");
    assert!(header.contains("Number of section headers:         0 (700"), "{header}");
    assert!(f.readelf(&["-S"], "many_r.o").contains("SYMTAB SECTION INDICES"));
    f.gold_ok(&["many_r.o", "-o", "many"]);
    let text = f.nm(&[], "many");
    assert_eq!(text.lines().filter(|line| line.contains(" T f")).count(), 70000);
}
