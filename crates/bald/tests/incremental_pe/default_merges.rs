use bald_test_support_base::bald_executable;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_pe::pe::{P, export_rva, read_at_rva, stderr, tools};
use std::process::Command;

#[test]
fn default_aliases_and_generated_exports_keep_native_patch_proofs() {
    bald_test_support_host_tools::skip_unless!(tools());
    for target in ["x86_64-pc-windows-msvc", "i686-pc-windows-msvc", "aarch64-pc-windows-msvc"] {
        let t = P::new();
        for (step, value) in [0u32, 7, 13].into_iter().enumerate() {
            let object = t.cc_flags(target, "code.c", &format!(
                "int zero[32]; int state={value}; int entry(void){{return state+zero[0];}} int caller(void){{return entry();}}"
            ), &["-O0"]);
            let mut images = Vec::new();
            for fresh in [false, true] {
                let image = t.path(if fresh { "fresh.exe" } else { "app.exe" });
                let output = Command::new(bald_executable())
                    .args(bald_test_support_incremental::SERIAL_STATS)
                    .args(crate::support::CONSOLE)
                    .args([
                        "/safeseh:no",
                        "/opt:noref,noicf",
                        "/timestamp:0",
                        "/export:state,data",
                        "/export:entry",
                        "/export:caller",
                    ])
                    .arg(format!("/out:{}", image.display()))
                    .arg(&object)
                    .env("BALD_CACHE", if fresh { "0".into() } else { t.path("cache").into_os_string() })
                    .checked_output();
                if step != 0 && !fresh {
                    assert!(stderr(&output).contains("patch-link:"), "{target}: {}", stderr(&output));
                }
                let rva = export_rva(&image, "state");
                if value != 0 {
                    assert_eq!(read_at_rva(&image, rva, 4), value.to_le_bytes());
                }
                assert_eq!(&std::fs::read(&image).unwrap()[..2], b"MZ");
                images.push(image);
            }
            // Both output paths expose all three exports after each edit.
            for image in images {
                assert_ne!(export_rva(&image, "entry"), 0);
                assert_ne!(export_rva(&image, "caller"), 0);
            }
        }
    }
}

#[test]
fn gnu_readonly_runtime_tables_keep_native_patches_and_callback_bounds() {
    let Some(t) = P::with_tools() else { return };
    let fixed = t.assemble(
        "fixed",
        "x86_64-w64-windows-gnu",
        ".text\n.globl entry\nentry: retq\n.section .rdata,\"dr\"\n.quad 0x5a5a5a5a5a5a5a5a\n",
    );
    for (step, count) in [1usize, 1, 2, 2, 1].into_iter().enumerate() {
        let changed = t.assemble(
            "changed",
            "x86_64-w64-windows-gnu",
            &format!(".data\n.long {step}\n.section .CRT$XCU,\"dr\"\n{}", ".quad entry\n".repeat(count)),
        );
        for fresh in [false, true] {
            let image = t.path(if fresh { "fresh.exe" } else { "app.exe" });
            let output = Command::new(bald_executable())
                .args(["--no-fork", "--threads=1", "--stats", "--incremental", "-m", "i386pep", "-e", "entry", "-o"])
                .arg(&image)
                .arg(&fixed)
                .arg(&changed)
                .env("BALD_CACHE", if fresh { "0".into() } else { t.path("cache").into_os_string() })
                .checked_output();
            if !fresh && matches!(step, 1 | 3) {
                assert!(stderr(&output).contains("patch-link:"), "{}", stderr(&output));
            }
            if !fresh && matches!(step, 2 | 4) {
                assert!(stderr(&output).contains("GNU CRT geometry changed"), "{}", stderr(&output));
            }
            let symbols = bald_test_support_pe::pe::run(Command::new("llvm-nm").arg(&image));
            let address = |name: &str| {
                symbols
                    .lines()
                    .find_map(|line| {
                        line.strip_suffix(&format!(" {name}"))
                            .and_then(|row| u64::from_str_radix(row.split_whitespace().next()?, 16).ok())
                    })
                    .unwrap()
            };
            let start = address("___crt_xc_start__");
            let end = address("___crt_xc_end__");
            // Incremental links also reserve 32 null initializer entries.
            assert_eq!(end - start, ((count + 32) * 8) as u64, "{symbols}");
            let base = bald_test_support_pe::pe::hex(&bald_test_support_pe::pe::header_field(&image, "ImageBase"));
            let bytes = read_at_rva(&image, start - base, count * 8);
            for word in bytes.as_chunks::<8>().0 {
                assert_eq!(u64::from_le_bytes(*word), address("entry"));
            }
        }
    }
}

/// A GNU import library supplies `.idata$N` members that lld-link merges into
/// `.rdata`; body edits beside them still patch, and keep the import table.
#[test]
fn gnu_import_library_members_merged_into_rdata_keep_patches() {
    gnu_import_library_relinks(|value| format!("int entry(void){{return imported({value});}}"));
}

/// An ordered table that grows beside those members is re-laid alone: the
/// members' tables keep their order, and the patch the import table.
#[test]
fn gnu_import_library_members_are_not_reordered_by_a_patch() {
    gnu_import_library_relinks(|value| {
        let rows: String = (0..value % 4).map(|i| format!("A(\".fz$b\") const int row{i} = {i};")).collect();
        format!(
            "#pragma section(\".fz$a\", read)\n#pragma section(\".fz$b\", read)\n#pragma section(\".fz$z\", read)\n\
                 #define A(s) __declspec(allocate(s))\nA(\".fz$a\") const int first = 0; {rows} A(\".fz$z\") const int last = 0;\n\
                 int entry(void){{int s=0; for (const int *p=&first+1; p<&last; ++p) s+=*p; return imported(s);}}"
        )
    });
}

fn gnu_import_library_relinks(code: impl Fn(u32) -> String) {
    let Some(t) = P::with_tools() else { return };
    if !bald_test_support_pe::pe::has("x86_64-w64-mingw32-dlltool") || !bald_test_support_pe::pe::has("llvm-readobj") {
        eprintln!("skipping: needs x86_64-w64-mingw32-dlltool and llvm-readobj");
        return;
    }
    std::fs::write(t.path("k.def"), "LIBRARY k.dll\nEXPORTS\nimported\n").unwrap();
    let dlltool = Command::new("x86_64-w64-mingw32-dlltool")
        .current_dir(t.path(""))
        .args(["-d", "k.def", "-l", "libk.a"])
        .status()
        .unwrap();
    assert!(dlltool.success());
    let imports = |image: &str| {
        let output = Command::new("llvm-readobj").arg("--coff-imports").arg(t.path(image)).checked_output();
        String::from_utf8(output.stdout).unwrap().lines().skip(2).collect::<Vec<_>>().join("\n")
    };
    for (step, value) in [3u32, 9, 6, 27].into_iter().enumerate() {
        let object = t.cc_flags(
            "x86_64-pc-windows-msvc",
            "code.c",
            &format!("__declspec(dllimport) int imported(int);\n{}", code(value)),
            &["-O1"],
        );
        for fresh in [false, true] {
            let output = Command::new(bald_executable())
                .args(bald_test_support_incremental::SERIAL_STATS)
                .args(crate::support::CONSOLE)
                .arg(format!("/out:{}", t.path(if fresh { "fresh.exe" } else { "app.exe" }).display()))
                .arg(&object)
                .arg(t.path("libk.a"))
                .env("BALD_CACHE", if fresh { "0".into() } else { t.path("cache").into_os_string() })
                .checked_output();
            if step != 0 && !fresh {
                assert!(stderr(&output).contains("patch-link:"), "{}", stderr(&output));
            }
        }
        assert_eq!(imports("app.exe"), imports("fresh.exe"));
        assert!(imports("app.exe").contains("imported"));
    }
}

/// A GNU link's own `.idata` takes a dlltool library's head, entries and
/// tail in the full link's order, not their owners' (the head is pulled
/// after the entries that name it). A patch that grows another `$` table
/// leaves that order, and the descriptor's pointers into it, as they were.
#[test]
fn gnu_import_tables_keep_their_order_when_another_table_grows() {
    let Some(t) = P::with_tools() else { return };
    if !bald_test_support_pe::pe::has("x86_64-w64-mingw32-dlltool") || !bald_test_support_pe::pe::has("llvm-readobj") {
        eprintln!("skipping: needs x86_64-w64-mingw32-dlltool and llvm-readobj");
        return;
    }
    std::fs::write(t.path("k.def"), "LIBRARY k.dll\nEXPORTS\nimported\nother\n").unwrap();
    let dlltool = Command::new("x86_64-w64-mingw32-dlltool")
        .current_dir(t.path(""))
        .args(["-d", "k.def", "-l", "libk.a"])
        .status()
        .unwrap();
    assert!(dlltool.success());
    let fixed = t.assemble(
        "fixed",
        "x86_64-w64-windows-gnu",
        ".text\n.globl entry\nentry: call imported\ncall other\nretq\n.section .data$fixed,\"dw\"\n.long 1\n",
    );
    let imports = |image: &str| {
        let output = Command::new("llvm-readobj").arg("--coff-imports").arg(t.path(image)).checked_output();
        String::from_utf8(output.stdout).unwrap().lines().skip(2).collect::<Vec<_>>().join("\n")
    };
    for step in 1..4 {
        let rows: String =
            (0..step).map(|i| format!(".section .data$g{i},\"dw\"\n.globl g{i}\ng{i}: .long {i}\n")).collect();
        let changed = t.assemble("changed", "x86_64-w64-windows-gnu", &format!(".text\n.globl f\nf: retq\n{rows}"));
        for fresh in [false, true] {
            let output = Command::new(bald_executable())
                .args(["--no-fork", "--threads=1", "--stats", "--incremental", "-m", "i386pep", "-e", "entry", "-o"])
                .arg(t.path(if fresh { "fresh.exe" } else { "app.exe" }))
                .arg(&fixed)
                .arg(&changed)
                .arg(t.path("libk.a"))
                .env("BALD_CACHE", if fresh { "0".into() } else { t.path("cache").into_os_string() })
                .checked_output();
            if step != 1 && !fresh {
                assert!(stderr(&output).contains("patch-link:"), "{}", stderr(&output));
            }
        }
        assert_eq!(imports("app.exe"), imports("fresh.exe"));
        assert!(imports("app.exe").contains("imported") && imports("app.exe").contains("other"));
    }
}
