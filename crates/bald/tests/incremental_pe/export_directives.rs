//! An lld-link DLL whose objects add, drop or change `/EXPORT` directives
//! is patched: the patch writes the export table and import library a
//! full link would.
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_pe::pe::{P, export_rva, read_at_rva, stderr, tools};
use std::process::Command;

const STEPS: [&str; 6] = [
    "int g(void){return 7;} int v = 3;",
    "__declspec(dllexport) int g(void){return 7;} int v = 3;",
    "__declspec(dllexport) int g(void){return 8;} __declspec(dllexport) int v = 4; \
     __declspec(dllexport) int h(void){return 9;}",
    "int g(void){return 8;} __declspec(dllexport) int v = 5;",
    "#pragma comment(linker, \"/export:alias=g\")\nint g(void){return 6;} int v = 5;",
    "int g(void){return 6;} int v = 5;",
];

#[test]
fn changed_export_directives_patch_the_table_and_import_library() {
    bald_test_support_host_tools::skip_unless!(tools());
    for target in ["x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc"] {
        let t = P::new();
        let fixed = t.cc_target(target, "a.c", "int g(void); __declspec(dllexport) int f(void){return g()+1;}");
        for dir in ["app", "fresh"] {
            std::fs::create_dir_all(t.path(dir)).unwrap();
        }
        for (step, source) in STEPS.into_iter().enumerate() {
            let edited = t.cc_target(target, "b.c", source);
            let exports = |dir: &str| {
                let output =
                    Command::new("llvm-readobj").arg("--coff-exports").arg(t.path(dir).join("t.dll")).checked_output();
                let text = String::from_utf8(output.stdout).unwrap();
                text.lines()
                    .filter(|line| !line.contains("RVA:") && !line.contains("File:"))
                    .collect::<Vec<_>>()
                    .join("\n")
            };
            for dir in ["app", "fresh"] {
                let output = Command::new(bald_executable())
                    .args(bald_test_support_incremental::SERIAL_STATS)
                    .args(["/dll", "/noentry", "/incremental", "/debug", "/nodefaultlib"])
                    .arg(format!("/out:{}", t.path(dir).join("t.dll").display()))
                    .args([&fixed, &edited])
                    .env("BALD_CACHE", if dir == "fresh" { "0".into() } else { t.path("cache").into_os_string() })
                    .checked_output();
                if step != 0 && dir == "app" {
                    assert!(stderr(&output).contains("pe-replace:"), "{target} {step}: {}", stderr(&output));
                }
            }
            assert_eq!(exports("app"), exports("fresh"), "{target} {step}");
            let library = |dir: &str| std::fs::read(t.path(dir).join("t.lib")).unwrap();
            assert!(library("app") == library("fresh"), "{target} {step}: the import libraries differ");
            let image = t.path("app").join("t.dll");
            // The DLL's name heads an export table: none a patch replaced stays.
            let tables = |dir: &str| {
                let image = std::fs::read(t.path(dir).join("t.dll")).unwrap();
                image.windows(6).filter(|bytes| bytes == b"t.dll\0").count()
            };
            assert_eq!(tables("app"), tables("fresh"), "{target} {step}: an old export table is left");
            if (2..4).contains(&step) {
                let value = [4u32, 5][step - 2];
                assert_eq!(read_at_rva(&image, export_rva(&image, "v"), 4), value.to_le_bytes(), "{target} {step}");
            }
        }
    }
}

/// A cache shared with another link records that link's inputs, which
/// this link's outputs may replace: a DLL relinked after the program
/// using its import library writes that import library again.
#[test]
fn a_shared_cache_does_not_protect_another_links_inputs() {
    let Some(t) = P::with_tools_quiet() else { return };
    let dll = |exports: &str| {
        crate::support::assemble(
            &t,
            "dll",
            &format!(
                ".text\n.globl dfun, extra, DllEntry\ndfun: ret\nextra: ret\nDllEntry: movl $1, %eax\nret\n\
                 .section .drectve,\"yn\"\n.ascii \"{exports}\"\n"
            ),
        );
        Command::new(bald_executable())
            .args(["--no-fork", "/incremental", "/dll", "/nodefaultlib", "/entry:DllEntry"])
            .arg(format!("/out:{}", t.path("d.dll").display()))
            .arg(format!("/implib:{}", t.path("d.lib").display()))
            .arg(t.path("dll.obj"))
            .env("BALD_CACHE", t.path("shared.cache"))
            .checked_output();
    };
    dll(" /EXPORT:dfun");
    crate::support::assemble(&t, "main", ".text\n.globl entry\nentry: call *__imp_dfun(%rip)\nret\n");
    Command::new(bald_executable())
        .args(["--no-fork", "/incremental", "/nodefaultlib", "/entry:entry", "/subsystem:console"])
        .arg(format!("/out:{}", t.path("a.exe").display()))
        .arg(t.path("main.obj"))
        .arg(t.path("d.lib"))
        .env("BALD_CACHE", t.path("shared.cache"))
        .checked_output();
    dll(" /EXPORT:dfun /EXPORT:extra");
    assert_ne!(export_rva(&t.path("d.dll"), "extra"), 0);
}
