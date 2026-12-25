//! Patches that lay a `$`-grouped table out again keep what a fresh link
//! would hold: no null inside the loader's TLS callback array, and no loss of
//! the linker's own entries between a registry's pieces.
use crate::support::{coff_imports, link_retained};
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::command_in;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_pe::pe::{P, has, header_field, pe_section_bytes, read_at_rva, stderr, tools};
use std::process::Command;

/// The loader stops at the first null TLS callback, so a shrunken entry may
/// not keep its old slot as a CRT initializer table entry does.
#[test]
fn removing_a_tls_callback_leaves_no_null_inside_the_array() {
    skip_unless!(tools());
    for target in ["x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc"] {
        let t = P::new();
        let fixed = t.cc_target(
            target,
            "fixed.s",
            ".text\n.globl entry\nentry: ret\n.section .CRT$XLA,\"dr\"\n.quad 0\n.section .CRT$XLZ,\"dr\"\n.quad 0\n",
        );
        let tail = t.cc_target(target, "tail.s", ".section .CRT$XLN,\"dr\"\n.quad entry+12\n");
        for (generation, callbacks) in [[4, 8].as_slice(), &[8], &[4, 8]].into_iter().enumerate() {
            let entries: String = callbacks.iter().map(|at| format!(".quad entry+{at}\n")).collect();
            let changed = t.cc_target(target, "changed.s", &format!(".section .CRT$XLM,\"dr\"\n{entries}"));
            let link = |fresh: bool| {
                let output = link_retained(&t, &[&fixed, &changed, &tail], fresh);
                let log = String::from_utf8(output.stderr).unwrap();
                assert!(output.status.success(), "{target} generation {generation}: {log}");
                log
            };
            let log = link(false);
            if generation > 0 {
                assert!(log.contains("patch-link"), "{target} generation {generation}: {log}");
            }
            link(true);
            let used = (callbacks.len() + 3) * 8;
            let warm = pe_section_bytes(&t.path("warm.exe"), b".CRT");
            let fresh = pe_section_bytes(&t.path("fresh.exe"), b".CRT");
            assert_eq!(&warm[..used], &fresh[..used], "{target} generation {generation}");
            let pointers: Vec<_> = warm[..used].chunks(8).map(|p| p.iter().any(|&b| b != 0)).collect();
            let mut expected = vec![true; callbacks.len() + 3];
            (expected[0], expected[callbacks.len() + 2]) = (false, false);
            assert_eq!(pointers, expected, "{target} generation {generation}: a null inside the callbacks");
        }
    }
}

/// A GNU import library's `.idata$N` pieces form a registry table with the
/// linker's own descriptors among them. A patch that changes another table
/// of the group (a CRT initializer) leaves them all in place.
#[test]
fn crt_changes_keep_imports_between_gnu_import_library_pieces() {
    skip_unless!(tools() && has("x86_64-w64-mingw32-dlltool") && has("llvm-dlltool"));
    let t = P::new();
    let def = |name: &str, dll: &str, exports: &str| {
        std::fs::write(t.path(&format!("{name}.def")), format!("LIBRARY {dll}\nEXPORTS\n{exports}")).unwrap();
    };
    def("k32", "kernel32.dll", "ExitProcess\nGetTickCount\n");
    def("hlp", "hlp.dll", "h7\n");
    let run = |command: &mut Command| assert!(command.current_dir(t.path("")).status().unwrap().success());
    run(Command::new("x86_64-w64-mingw32-dlltool").args(["-d", "k32.def", "-l", "k32.lib"]));
    run(Command::new("llvm-dlltool").args(["-m", "i386:x86-64", "-d", "hlp.def", "-l", "hlp.lib"]));
    let target = "x86_64-pc-windows-msvc";
    let consumer = t.cc_target(
        target,
        "consumer.s",
        ".text\n.globl entry\nentry:\ncallq *__imp_h7(%rip)\ncallq *__imp_GetTickCount(%rip)\n\
         callq *__imp_ExitProcess(%rip)\nret\n.section .CRT$XCA,\"dr\"\n.quad 0\n.section .CRT$XCZ,\"dr\"\n.quad 0\n",
    );
    for (generation, initializers) in [0, 1, 2, 0].into_iter().enumerate() {
        let entries = ".quad entry\n".repeat(initializers);
        let changed = t.cc_target(
            target,
            "changed.s",
            &format!(".data\n.long {generation}\n.section .CRT$XCU,\"dr\"\n{entries}"),
        );
        let link = |fresh: bool| {
            let output = link_retained(&t, &[&consumer, &changed, &t.path("k32.lib"), &t.path("hlp.lib")], fresh);
            let log = String::from_utf8(output.stderr).unwrap();
            assert!(output.status.success(), "generation {generation}: {log}");
            log
        };
        let log = link(false);
        // The first initializer is the edit that used to lose the import.
        if generation == 1 {
            assert!(log.contains("patch-link"), "generation {generation}: {log}");
        }
        link(true);
        let [warm, fresh] = coff_imports(&t, |report| {
            report
                .lines()
                .filter(|line| line.contains("Name:") || line.contains("Symbol:"))
                .collect::<Vec<_>>()
                .join("\n")
        });
        assert!(warm.contains("hlp.dll") && warm.contains("h7"), "generation {generation}: {warm}");
        assert_eq!(warm, fresh, "generation {generation}");
    }
}

/// The entries that the program finds between a table's markers.
fn entries(t: &P, image: &str) -> Vec<u64> {
    let image = t.path(image);
    let base = u64::from_str_radix(header_field(&image, "ImageBase").trim_start_matches("0x"), 16).unwrap();
    let words = |bytes: &[u8]| bytes.as_chunks().0.iter().map(|&word| u64::from_le_bytes(word)).collect::<Vec<_>>();
    let [begin, end] = words(&pe_section_bytes(&image, b".bounds")[..16])[..] else { unreachable!() };
    assert!(begin <= end, "{image:?}: {begin:#x}..{end:#x}");
    let mut entries = words(&read_at_rva(&image, begin - base, (end - begin) as usize));
    entries.retain(|&entry| entry != 0);
    entries
}

/// Its begin and end markers may be empty, or known to their object alone.
#[test]
fn a_growing_table_stays_between_its_markers() {
    let Some(t) = P::with_tools() else { return };
    for (case, begin, middle, end, flags) in [
        ("initializers", ".CRT$XCA", ".CRT$XCU", ".CRT$XCZ", "dr"),
        ("earlier-table", ".CRT$XPA", ".CRT$XIU", ".CRT$XPZ", "dr"),
        ("data", ".data$a", ".data$bb", ".data$z", "dw"),
    ] {
        for (kind, linkage, zero) in
            [("empty-global", ".globl first, last\n", ""), ("empty-local", "", ""), ("null-local", "", ".quad 0\n")]
        {
            let own = if case == "earlier-table" { ".section .CRT$XPX,\"dr\"\n.quad 0x77\n" } else { "" };
            let entry = format!(
                ".text\n.globl entry\nentry: ret\n{linkage}.section {begin},\"{flags}\"\nfirst: {zero}{own}\
                 .section {end},\"{flags}\"\nlast: {zero}.section .bounds,\"dr\"\n.quad first, last\n"
            );
            let entry = t.assemble("entry", "x86_64-pc-windows-msvc", &entry);
            let cache = t.path(&format!("cache-{case}-{kind}"));
            for (step, values) in ["", ".quad 1, 2\n", ".quad 1, 2, 3\n", ".quad 4\n"].into_iter().enumerate() {
                let source = format!(".section {middle},\"{flags}\"\n.p2align 3\n{values}");
                let edited = t.assemble("edited", "x86_64-pc-windows-msvc", &source);
                let found = ["warm.exe", "fresh.exe"].map(|image| {
                    let output = command_in(bald_executable(), t.path(""))
                        .args(["-flavor", "lld-link", "--no-fork", "/incremental", "/nodefaultlib", "/entry:entry"])
                        .args(["/subsystem:console", &format!("/out:{image}")])
                        .args([&entry, &edited])
                        .env("BALD_CACHE", if image == "warm.exe" { cache.as_os_str() } else { "0".as_ref() })
                        .output()
                        .unwrap();
                    assert!(output.status.success(), "{}", stderr(&output));
                    entries(&t, image)
                });
                assert_eq!(found[0], found[1], "{case} {kind} {step}");
            }
        }
    }
}

/// Windows takes the size of a section in the file where its virtual size is
/// zero, and then refuses the image for the place of the next section.
#[test]
fn losing_the_last_thread_local_leaves_no_empty_section() {
    skip_unless!(tools());
    let t = P::new();
    let target = "x86_64-pc-windows-msvc";
    let entry = t.cc_target(target, "entry.s", ".text\n.globl entry\nentry: ret\n.data\n.quad entry\n");
    let source = |held: &str| format!(".data\n.long 1\n{held}");
    for (generation, held) in ["", ".section .tls$,\"dw\"\n.long 5\n", ""].into_iter().enumerate() {
        let edited = t.cc_target(target, "edited.s", &source(held));
        let output = link_retained(&t, &[&entry, &edited], false);
        assert!(output.status.success(), "generation {generation}: {}", stderr(&output));
        let image = std::fs::read(t.path("warm.exe")).unwrap();
        let word = |at: usize| u32::from_le_bytes(image[at..at + 4].try_into().unwrap()) as usize;
        let header = word(0x3c);
        let sections = (word(header + 6) & 0xffff, header + 24 + (word(header + 20) & 0xffff));
        let sizes: Vec<_> = (0..sections.0).map(|i| word(sections.1 + i * 40 + 8)).collect();
        assert!(!sizes.contains(&0), "generation {generation}: {sizes:x?}");
        assert_eq!(image.windows(8).any(|name| name == b".tls\0\0\0\0"), !held.is_empty(), "{generation}");
    }
}

/// Windows loads no image whose sections leave pages between them. A TLS
/// template that loses pages keeps its last one, zeroed, until a full link.
#[test]
fn a_shrinking_tls_template_leaves_no_gap_before_the_next_section() {
    skip_unless!(tools());
    for section in [".tls$", ".tls"] {
        let t = P::new();
        let target = "x86_64-pc-windows-msvc";
        let entry = t.cc_target(target, "entry.s", ".text\n.globl entry\nentry: ret\n.data\n.quad entry\n");
        for (step, size) in [9000, 100, 5000, 200, 9000].into_iter().enumerate() {
            let source = format!(".section {section},\"dw\"\n.globl v\nv: .fill {size},1,{}\n", step + 1);
            let edited = t.cc_target(target, "edited.s", &source);
            let output = link_retained(&t, &[&entry, &edited], false);
            let log = stderr(&output);
            assert!(output.status.success(), "{section} {step}: {log}");
            assert!(step == 0 || log.contains("patch-link"), "{section} {step}: {log}");
            let image = std::fs::read(t.path("warm.exe")).unwrap();
            let word = |at: usize| u32::from_le_bytes(image[at..at + 4].try_into().unwrap()) as usize;
            let header = word(0x3c);
            let sections = (word(header + 6) & 0xffff, header + 24 + (word(header + 20) & 0xffff));
            let extents: Vec<_> =
                (0..sections.0).map(|i| sections.1 + i * 40).map(|at| (word(at + 12), word(at + 8))).collect();
            for pair in extents.windows(2) {
                assert_eq!(
                    (pair[0].0 + pair[0].1).next_multiple_of(0x1000),
                    pair[1].0,
                    "{section} {step}: {extents:x?}"
                );
            }
            let template = pe_section_bytes(&t.path("warm.exe"), b".tls");
            let expected: Vec<_> = (0..template.len()).map(|at| if at < size { step as u8 + 1 } else { 0 }).collect();
            assert!(template.len() >= size && template == expected, "{section} {step}");
        }
    }
}

/// MinGW's per-function `.pdata$f` sections are no table of the inputs'
/// order: laying another table out again leaves the exception records that
/// earlier patches added.
#[test]
fn a_longer_table_keeps_the_exception_records_of_earlier_patches() {
    skip_unless!(tools());
    let t = P::new();
    let target = "x86_64-w64-windows-gnu";
    let function = |name: &str, section: &str| {
        format!(
            ".def {name}; .scl 2; .type 32; .endef\n.globl {name}\n{section}\n.p2align 4\n.seh_proc {name}\n{name}:\n\
             pushq %rbx\n.seh_pushreg %rbx\n.seh_endprologue\npopq %rbx\nret\n.seh_endproc\n"
        )
    };
    let own = |name: &str| function(name, &format!(".section .text${name},\"xr\",one_only,{name}"));
    let entry = t.cc_target(
        target,
        "entry.s",
        &format!("{}.section .rdata$a,\"dr\"\n.quad 1\n.section .rdata$z,\"dr\"\n.quad 2\n", own("entry")),
    );
    let records = |image: &str| {
        let image = t.path(image);
        let rows = pe_section_bytes(&image, b".pdata");
        let size =
            u32::from_str_radix(header_field(&image, "ExceptionTableSize").trim_start_matches("0x"), 16).unwrap();
        rows[..size as usize].chunks(12).map(|row| u32::from_le_bytes(row[..4].try_into().unwrap())).collect::<Vec<_>>()
    };
    for (step, (added, entries)) in [(0, 1), (1, 1), (1, 2), (2, 2), (2, 4)].into_iter().enumerate() {
        let functions: String = (0..added).map(|i| function(&format!("added{i}"), ".text")).collect();
        let grown = t.cc_target(target, "grown.s", &format!("{functions}.data\n.quad 0\n"));
        let table = ".quad 3\n".repeat(entries);
        let edited = t.cc_target(target, "edited.s", &format!("{}.section .rdata$m,\"dr\"\n{table}", own("other")));
        let log = stderr(&link_retained(&t, &[&entry, &grown, &edited], false));
        assert!(step == 0 || log.contains("patch-link"), "{step}: {log}");
        let found = records("warm.exe");
        assert_eq!(found.len(), 2 + added, "{step}: {found:x?}");
        assert!(found[0] != 0 && found.is_sorted_by(|a, b| a < b), "{step}: {found:x?}");
    }
}

/// A library member's first edit works out its sections' places from the
/// names in the image. A table entry no name shows is still not part of the
/// COMDAT before it, whose padding would clear it.
#[test]
fn an_entry_without_a_name_survives_its_members_first_edit() {
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
    let target = "x86_64-pc-windows-msvc";
    let entry = ".text\n.globl entry\nentry: ret\n.section .data$b,\"dw\"\n.quad member\n";
    let entry = t.cc_target(target, "entry.s", entry);
    for step in 0..3u32 {
        let member = t.cc_target(
            target,
            "member.s",
            &format!(
                ".section .data$a,\"dw\"\n.p2align 3\n.quad 0x1111\n.section .data,\"dw\",one_only,shared\n.globl shared\n\
                 shared: .long {}\n.text\n.globl member\nmember: movl ${step}, %eax\nret\n",
                step + 5
            ),
        );
        let library = t.path("member.lib");
        let _ = std::fs::remove_file(&library);
        assert!(Command::new("llvm-ar").arg("rcs").args([&library, &member]).status().unwrap().success());
        let log = stderr(&link_retained(&t, &[&entry, &library], false));
        assert!(step == 0 || log.contains("patch-link"), "{step}: {log}");
        let data = pe_section_bytes(&t.path("warm.exe"), b".data");
        let words: Vec<u64> = data.as_chunks().0.iter().map(|&word| u64::from_le_bytes(word)).collect();
        assert!(words.contains(&0x1111) && words.contains(&u64::from(step + 5)), "{step}: {:x?}", &words[..8]);
    }
}
