//! An lld-link DLL whose objects add, drop or change `/EXPORT` directives
//! is patched: the patch writes the export table and import library a
//! full link would.
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_pe::pe::{P, export_rva, read_at_rva, stderr, tools};
use std::process::Command;

const STEPS: [&str; 7] = [
    "int g(void){return 7;} int v = 3;",
    "__declspec(dllexport) int g(void){return 7;} int v = 3;",
    "__declspec(dllexport) int g(void){return 8;} __declspec(dllexport) int v = 4; \
     __declspec(dllexport) int h(void){return 9;}",
    "int g(void){return 8;} __declspec(dllexport) int v = 5;",
    // The same exports, one of which moves as it grows.
    "int g(void){return 8;} __declspec(dllexport) int v[99] = {6};",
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
            if (2..5).contains(&step) {
                let value = [4u32, 5, 6][step - 2];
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
    let Some(t) = P::with_tools() else { return };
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

/// A patch that cannot write the import library fails as a full link does,
/// before it touches the image. It reported success and left the library
/// without the new exports.
#[cfg(target_os = "linux")]
#[test]
fn a_patch_without_room_for_the_import_library_fails() {
    bald_test_support_host_tools::skip_unless!(tools());
    let t = P::new();
    let target = "x86_64-pc-windows-msvc";
    t.cc_target(target, "a.c", "int g(void); __declspec(dllexport) int f(void){return g()+1;}");
    // More new exports than the library's last page has room for.
    let more: String = (0..200).map(|i| format!(" __declspec(dllexport) int more{i}(void){{return {i};}}")).collect();
    for (step, source) in [STEPS[0], STEPS[1], &format!("{}{more}", STEPS[2])].into_iter().enumerate() {
        t.cc_target(target, &format!("b{step}.c"), source);
    }
    std::fs::create_dir(t.path("lib")).unwrap();
    let script = r#"
        mount -t tmpfs -o size=64k none lib || exit 77
        link() {
            cp "b$1.obj" b.obj
            "$0" --no-fork /dll /noentry /incremental /debug /nodefaultlib /out:t.dll /implib:lib/t.lib a.obj b.obj
        }
        # The second link lays the image out for patches.
        link 0 && link 1 || exit 78
        cp t.dll old.dll; cp lib/t.lib old.lib
        cat /dev/zero > lib/full 2>/dev/null
        link 2 && exit 79
        cmp t.dll old.dll && cmp lib/t.lib old.lib || exit 80
        rm lib/full
        link 2 || exit 81
        grep -q more199 t.dll && grep -q more199 lib/t.lib || exit 82
    "#;
    let output = Command::new("unshare")
        .current_dir(t.path(""))
        .args(["--user", "--map-root-user", "--mount", "sh", "-c", script])
        .arg(bald_test_support_base::bald_as(&t.path(""), "lld-link"))
        .env("BALD_CACHE", t.path("cache"))
        .output()
        .unwrap();
    let errors = stderr(&output);
    if output.status.code() == Some(77) || errors.starts_with("unshare:") {
        eprintln!("skipping: cannot mount a tmpfs");
        return;
    }
    assert!(output.status.success() && errors.contains("t.lib"), "{:?}: {errors}", output.status);
}
