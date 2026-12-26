use bald_llvm_lto_core::{Lib, Module};
use bald_llvm_lto_types::CompileOptions;
use std::path::{Path, PathBuf};
use std::process::Command;

fn bitcode(directory: &Path, tools: &Path, name: &str, body: &str, thin: bool) -> Vec<u8> {
    let source = directory.join(format!("{name}.ll"));
    let object = directory.join(format!("{name}.bc"));
    std::fs::write(
        &source,
        format!("target datalayout = \"e-m:o-i64:64-f80:128-n8:16:32:64-S128\"\ntarget triple = \"x86_64-apple-macosx13.0.0\"\n{body}\n"),
    )
    .unwrap();
    let mut command = Command::new(tools.join(if thin { "opt" } else { "llvm-as" }));
    if thin {
        command.args(["-module-summary", "-module-hash"]);
    }
    let output = command.arg(&source).arg("-o").arg(&object).output().unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    std::fs::read(object).unwrap()
}

fn compile(
    lib: &Lib,
    modules: &[&[u8]],
    preserve: &[&[u8]],
    options: CompileOptions<'_>,
    cache_policy: Option<&str>,
) -> anyhow::Result<Vec<Vec<u8>>> {
    let metadata: Vec<_> = modules
        .iter()
        .map(|module| Ok(Module::parse_metadata(lib, module)?.metadata()))
        .collect::<anyhow::Result<_>>()?;
    let modules: Vec<_> = modules.iter().copied().zip(&metadata).collect();
    bald_llvm_lto_capi::compile(lib, &modules, preserve, options, (cache_policy, false))
}

fn options() -> CompileOptions<'static> {
    CompileOptions { threads: 1, cache_dir: None, backend: &[], tuning: None }
}

fn sdk() -> Option<(Lib, PathBuf)> {
    let config = std::env::var_os("LLVM_CONFIG").unwrap_or_else(|| "llvm-config".into());
    let output = Command::new(config).args(["--libdir", "--bindir"]).output().ok()?;
    if !output.status.success() {
        return None;
    }
    let paths = String::from_utf8(output.stdout).ok()?;
    let mut paths = paths.lines();
    let library = Path::new(paths.next()?).join(if cfg!(target_os = "macos") {
        "libLTO.dylib"
    } else if cfg!(windows) {
        "LTO.dll"
    } else {
        "libLTO.so"
    });
    let tools = PathBuf::from(paths.next()?);
    if !library.exists() {
        return None;
    }
    Some((Lib::open(&library).expect("test SDK can open libLTO (enable bald-lto-built/lto)"), tools))
}

#[test]
fn capi_rejects_duplicate_strong_thin_definitions_and_keeps_weak_control() {
    let directory = tempfile::tempdir().unwrap();
    let Some((lib, tools)) = sdk() else {
        eprintln!("skipping: LLVM SDK unavailable");
        return;
    };
    let a = bitcode(directory.path(), &tools, "a", "define i32 @foo() { ret i32 1 }", true);
    let b = bitcode(directory.path(), &tools, "b", "define i32 @foo() { ret i32 2 }", true);
    let error = compile(&lib, &[&a, &b], &[b"_foo"], options(), None).unwrap_err();
    assert!(error.to_string().contains("duplicate LLVM symbol: _foo"), "{error:#}");
    let weak = bitcode(directory.path(), &tools, "weak", "define weak i32 @foo() { ret i32 3 }", true);
    assert!(!compile(&lib, &[&a, &weak], &[b"_foo"], options(), None).unwrap().is_empty());
}

#[test]
fn capi_treats_codegen_error_diagnostic_as_failure() {
    let directory = tempfile::tempdir().unwrap();
    let Some((lib, tools)) = sdk() else {
        eprintln!("skipping: LLVM SDK unavailable");
        return;
    };
    let bad =
        bitcode(directory.path(), &tools, "bad", "module asm \"invalid\"\ndefine i32 @main() { ret i32 0 }", false);
    let error = compile(&lib, &[&bad], &[b"_main"], options(), None).unwrap_err();
    assert!(error.to_string().contains("invalid"), "{error:#}");
}

#[test]
fn thin_codegen_error_cannot_succeed() {
    const CHILD: &str = "BALD_TEST_THIN_ERROR_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let Some((lib, tools)) = sdk() else {
            std::process::exit(77);
        };
        let directory = tempfile::tempdir().unwrap();
        let bad = bitcode(
            directory.path(),
            &tools,
            "bad-thin",
            "module asm \"invalid\"\ndefine i32 @main() { ret i32 0 }",
            true,
        );
        let result = compile(&lib, &[&bad], &[b"_main"], options(), None);
        if let Err(error) = result {
            eprintln!("{error:#}");
            std::process::exit(42);
        }
        std::process::exit(0);
    }
    let output = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "thin_codegen_error_cannot_succeed", "--nocapture"])
        .env(CHILD, "1")
        .output()
        .unwrap();
    if output.status.code() == Some(77) {
        return;
    }
    assert!(!output.status.success(), "ThinLTO silently accepted invalid module asm");
    assert!(String::from_utf8_lossy(&output.stderr).contains("invalid"), "{}", String::from_utf8_lossy(&output.stderr));
}

#[test]
fn eager_metadata_retains_autolink_options_in_a_disposable_context() {
    let directory = tempfile::tempdir().unwrap();
    let Some((lib, tools)) = sdk() else { return };
    for thin in [false, true] {
        for options in [false, true] {
            let body = if options {
                "define i32 @foo() { ret i32 1 }\n!llvm.linker.options = !{!0}\n!0 = !{!\"-framework\", !\"Example\", !\"-lprovider\"}"
            } else {
                "define i32 @foo() { ret i32 1 }"
            };
            let bytes = bitcode(directory.path(), &tools, "options", body, thin);
            assert_eq!(bald_llvm_irsymtab::bitstream::may_have_linker_options(&bytes).unwrap(), options);
            for _ in 0..3 {
                let module = Module::parse_metadata_eager(&lib, &bytes).unwrap();
                let linker_options = module.linker_options();
                let metadata = module.metadata();
                assert_eq!(linker_options, metadata.linker_options);
                assert_eq!(
                    linker_options,
                    if options { b" -framework Example -lprovider".as_slice() } else { b"".as_slice() }
                );
                assert!(metadata.symbols.iter().any(|(name, _)| name == b"_foo"));
            }
            assert!(!Module::parse_metadata(&lib, &bytes).unwrap().metadata().symbols.is_empty());
        }
    }
}

/// libLTO points its shared context's diagnostics at the code generator last
/// created there and leaves them there when it is disposed.
#[test]
fn a_later_module_reports_diagnostics_without_the_disposed_generator() {
    const CHILD: &str = "BALD_TEST_LATER_DIAGNOSTIC_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let Some((lib, tools)) = sdk() else {
            std::process::exit(77);
        };
        let directory = tempfile::tempdir().unwrap();
        let good = bitcode(directory.path(), &tools, "good", "define i32 @main() { ret i32 0 }", false);
        // Parsing this in full warns that its debug information is unreadable.
        let source = directory.path().join("old.ll");
        let old = source.with_extension("bc");
        std::fs::write(&source, OLD_DEBUG_INFO).unwrap();
        let assembled = Command::new(tools.join("llvm-as"))
            .arg("-disable-auto-upgrade-debug-info")
            .arg(&source)
            .arg("-o")
            .arg(&old)
            .status()
            .unwrap();
        assert!(assembled.success());
        let old = std::fs::read(old).unwrap();
        for module in [&good, &old, &good] {
            assert!(!compile(&lib, &[module], &[b"_main"], options(), None).unwrap().is_empty());
        }
        std::process::exit(42);
    }
    let output = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "a_later_module_reports_diagnostics_without_the_disposed_generator", "--nocapture"])
        .env(CHILD, "1")
        // glibc overwrites freed memory, so a stale generator is not silently usable.
        .env("MALLOC_PERTURB_", "165")
        .output()
        .unwrap();
    if output.status.code() == Some(77) {
        eprintln!("skipping: LLVM SDK unavailable");
        return;
    }
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(42), "{:?}: {stderr}", output.status);
    assert!(stderr.contains("invalid version (999)"), "{stderr}");
}

const OLD_DEBUG_INFO: &str = r#"target datalayout = "e-m:o-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-apple-macosx13.0.0"
define i32 @main() !dbg !3 { ret i32 0 }
!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2}
!0 = distinct !DICompileUnit(language: DW_LANG_C99, file: !1, emissionKind: FullDebug)
!1 = !DIFile(filename: "a.c", directory: "/")
!2 = !{i32 2, !"Debug Info Version", i32 999}
!3 = distinct !DISubprogram(name: "main", file: !1, unit: !0, type: !4, spFlags: DISPFlagDefinition)
!4 = !DISubroutineType(types: !5)
!5 = !{null}
"#;

/// LLVM reads the symbol table its own producer wrote without checking it.
#[test]
fn thin_link_rejects_a_corrupt_symbol_table() {
    const CHILD: &str = "BALD_TEST_CORRUPT_SYMBOL_TABLE_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let Some((lib, tools)) = sdk() else {
            std::process::exit(77);
        };
        let directory = tempfile::tempdir().unwrap();
        let mut bytes = bitcode(directory.path(), &tools, "bad", "define i32 @main() { ret i32 0 }", true);
        let table = bald_llvm_irsymtab::bitstream::extract(&bytes).unwrap().symbols;
        // The offset of the first symbol's name.
        let name = bald_llvm_irsymtab::word(table, 28).unwrap() + table.as_ptr() as usize - bytes.as_ptr() as usize;
        bytes[name..][..4].copy_from_slice(&0x7fff_0000u32.to_le_bytes());
        let error = compile(&lib, &[&bytes], &[b"_main"], options(), None).unwrap_err();
        assert!(format!("{error:#}").contains("malformed LLVM symbol table"), "{error:#}");
        std::process::exit(42);
    }
    // In its own process: reading a bad table can end it.
    let output = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "thin_link_rejects_a_corrupt_symbol_table", "--nocapture"])
        .env(CHILD, "1")
        .output()
        .unwrap();
    if output.status.code() == Some(77) {
        eprintln!("skipping: LLVM SDK unavailable");
        return;
    }
    assert_eq!(output.status.code(), Some(42), "{:?}: {}", output.status, String::from_utf8_lossy(&output.stderr));
}

/// libLTO destroys a code generator's private context before the linker
/// whose map of metadata points into it. C++ classes with debug information
/// fill that map, and Xcode's libLTO crashed on an Intel Mac for them.
#[test]
fn classes_with_debug_information_survive_the_generator() {
    const CHILD: &str = "BALD_TEST_LTO_CLASS_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let output = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "classes_with_debug_information_survive_the_generator", "--nocapture"])
            .env(CHILD, "1")
            // Make glibc overwrite what is freed, with a byte that LLVM
            // takes for metadata it has to stop tracking.
            .env("MALLOC_PERTURB_", "7")
            .output()
            .unwrap();
        assert!(output.status.success(), "{:?}: {}", output.status, String::from_utf8_lossy(&output.stderr));
        return;
    }
    let directory = tempfile::tempdir().unwrap();
    let Some((lib, tools)) = sdk() else {
        eprintln!("skipping: LLVM SDK unavailable");
        return;
    };
    let module = |name: &str| {
        let body = format!(
            r#"define i32 @{name}() !dbg !5 {{ ret i32 0, !dbg !9 }}
!llvm.dbg.cu = !{{!0}}
!llvm.module.flags = !{{!2, !3}}
!0 = distinct !DICompileUnit(language: DW_LANG_C_plus_plus, file: !1, emissionKind: FullDebug, retainedTypes: !4)
!1 = !DIFile(filename: "{name}.cc", directory: "/")
!2 = !{{i32 2, !"Debug Info Version", i32 3}}
!3 = !{{i32 2, !"Dwarf Version", i32 4}}
!4 = !{{!8}}
!5 = distinct !DISubprogram(name: "{name}", file: !1, line: 1, type: !6, unit: !0, spFlags: DISPFlagDefinition)
!6 = !DISubroutineType(types: !7)
!7 = !{{!8}}
!8 = distinct !DICompositeType(tag: DW_TAG_class_type, name: "C", file: !1, line: 1, size: 32, elements: !10, identifier: "_ZTS1C")
!9 = !DILocation(line: 1, scope: !5)
!10 = !{{!11}}
!11 = !DIDerivedType(tag: DW_TAG_member, name: "n", scope: !8, file: !1, line: 1, baseType: !12, size: 32)
!12 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
"#
        );
        bitcode(directory.path(), &tools, name, &body, false)
    };
    let (a, b) = (module("a"), module("b"));
    for _ in 0..4 {
        assert!(!compile(&lib, &[&a, &b], &[b"_a", b"_b"], options(), None).unwrap().is_empty());
    }
}

/// Whatever befalls an entry of the cache Bald chose, the objects stay those
/// of a compile without a cache.
#[test]
fn a_damaged_entry_of_the_own_cache_is_compiled_again() {
    let directory = tempfile::tempdir().unwrap();
    let Some((lib, tools)) = sdk() else { return };
    let modules: Vec<_> = (0..3)
        .map(|i| {
            let body = format!("define i32 @f{i}(i32 %x) {{ %y = mul i32 %x, {} ret i32 %y }}", i + 3);
            bitcode(directory.path(), &tools, &format!("m{i}"), &body, true)
        })
        .collect();
    let metadata: Vec<_> =
        modules.iter().map(|module| Module::parse_metadata(&lib, module).unwrap().metadata()).collect();
    let modules: Vec<_> = modules.iter().map(Vec::as_slice).zip(&metadata).collect();
    let keep: [&[u8]; 3] = [b"_f0", b"_f1", b"_f2"];
    let cache = directory.path().join("cache");
    let compile = |cache_dir| {
        let options = CompileOptions { cache_dir, ..options() };
        bald_llvm_lto_capi::compile(&lib, &modules, &keep, options, (None, true)).unwrap()
    };
    let expected = compile(None);
    assert_eq!(compile(Some(&cache)), expected);
    let namespace = std::fs::read_dir(&cache).unwrap().next().unwrap().unwrap().path();
    let entries = || -> Vec<PathBuf> {
        let mut entries: Vec<_> = std::fs::read_dir(&namespace)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.file_name().unwrap().to_str().unwrap().starts_with("llvmcache-"))
            .collect();
        entries.sort();
        entries
    };
    assert_eq!(entries().len(), 3);
    for (entry, damage) in entries().into_iter().zip([0, 100, usize::MAX]) {
        let mut bytes = std::fs::read(&entry).unwrap();
        let sound = bytes.clone();
        bytes.truncate(damage);
        if damage == usize::MAX {
            let half = bytes.len() / 2;
            bytes[half..].fill(0);
        }
        std::fs::write(&entry, bytes).unwrap();
        assert_eq!(compile(Some(&cache)), expected);
        assert_eq!(std::fs::read(&entry).unwrap(), sound);
    }
}
