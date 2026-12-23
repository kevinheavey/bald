use bald_test_support_pe::pe::{has, mingw_tool, readobj, run};

use super::support::{Case, GNU32, MSVC32, NO_CORE, has_target, msvc_std_target, windows_cases};

macro_rules! stage {
    ($case:expr, $dir:literal, $($file:literal),+ $(,)?) => {
        $($case.source($file, include_str!(concat!("fixtures/", $dir, "/", $file)));)+
    };
}

fn windows32_cases() -> impl Iterator<Item = Case> {
    let gnu = has_target(GNU32) && has("i686-w64-mingw32-gcc");
    if !gnu {
        eprintln!("skipping: requires {GNU32} and i686-w64-mingw32-gcc for the GNU lane");
    }
    [msvc_std_target(MSVC32).then_some(MSVC32), gnu.then_some(GNU32)].into_iter().flatten().map(Case::new)
}

fn link_importer(case: &Case, source: &str, output: &str) -> Option<String> {
    let mut command = case.link_rustc(source);
    if case.target.ends_with("-gnu") {
        let arch = case.target.split('-').next().unwrap();
        let dlltool = mingw_tool(arch, "dlltool");
        if !has(&dlltool) {
            eprintln!("skipping: requires {dlltool}");
            return None;
        }
        command.arg(format!("-Cdlltool={dlltool}"));
    }
    run(command.env("RUSTC_BOOTSTRAP", "1").args(["-o", output]));
    Some(readobj(&["--coff-imports"], &case.path(output)))
}

fn c_provider(case: &Case, source: &str, dll: &str, def: Option<&str>) {
    if case.target.ends_with("-msvc") {
        let object = case.temp.cc_flags(
            case.target,
            source,
            &std::fs::read_to_string(case.path(source)).unwrap(),
            &["-fms-runtime-lib=dll"],
        );
        case.source("sdk.rs", NO_CORE);
        let mut command = case.msvc_rustc("sdk.rs");
        command.env("RUSTC_BOOTSTRAP", "1").args(["--crate-type=cdylib", "-Cpanic=abort", "-o", dll]);
        command.arg(format!("-Clink-arg={}", object.display()));
        if let Some(def) = def {
            command.arg(format!("-Clink-arg=/def:{def}"));
        }
        run(&mut command);
    } else {
        let mut command = case.gnu_driver(case.gcc());
        command.args(["-shared", source, "-o", dll]);
        if let Some(def) = def {
            command.arg(def);
        }
        run(&mut command);
    }
}

fn expected_runtime(case: &Case, image: &str, args: &[&str], expected: &str) {
    if !cfg!(windows) && matches!(case.target, MSVC32 | GNU32) {
        eprintln!("skipping: PE32 runtime assertion requires Windows");
        return;
    }
    if let Some(output) = case.execute(image, args, 0) {
        assert_eq!(output, expected.replace("\r\n", "\n"));
    }
}

#[test]
fn raw_dylib_c() {
    if !has("clang") || !has("llvm-readobj") {
        eprintln!("skipping: requires clang and llvm-readobj");
        return;
    }
    const EXPECTED: &str = include_str!("fixtures/raw-dylib-c/output.txt");
    for case in windows_cases() {
        stage!(case, "raw-dylib-c", "lib.rs", "driver.rs", "extern_1.c", "extern_2.c");
        run(case.rustc("lib.rs").args(["--crate-type=rlib", "--crate-name=raw_dylib_test"]));
        let Some(imports) = link_importer(&case, "driver.rs", "driver.exe") else { continue };
        assert!(imports.contains("Name: extern_1.dll") && imports.contains("Name: extern_2.dll"), "{imports}");
        for symbol in
            ["extern_fn_1", "extern_fn_2", "extern_fn_3", "extern_fn_4", "extern_variable", "print_extern_variable"]
        {
            assert!(imports.contains(&format!("Symbol: {symbol} ")), "{imports}");
        }
        assert!(!imports.contains("extern_fn_4_renamed"), "{imports}");
        c_provider(&case, "extern_1.c", "extern_1.dll", None);
        c_provider(&case, "extern_2.c", "extern_2.dll", None);
        expected_runtime(&case, "driver.exe", &[], EXPECTED);
        link_importer(&case, "lib.rs", "standalone.exe").unwrap();
        expected_runtime(&case, "standalone.exe", &[], EXPECTED);
    }
}

#[test]
fn raw_dylib_link_ordinal() {
    if !has("clang") || !has("llvm-readobj") {
        eprintln!("skipping: requires clang and llvm-readobj");
        return;
    }
    for case in windows_cases() {
        stage!(case, "raw-dylib-link-ordinal", "lib.rs", "driver.rs", "exporter.c", "exporter.def");
        check_ordinals(&case, "exporter.def", &[5, 9, 13], include_str!("fixtures/raw-dylib-link-ordinal/output.txt"));
    }
}

#[test]
fn raw_dylib_stdcall_ordinal() {
    if !has("clang") || !has("llvm-readobj") {
        eprintln!("skipping: requires clang and llvm-readobj");
        return;
    }
    for case in windows32_cases() {
        stage!(
            case,
            "raw-dylib-stdcall-ordinal",
            "lib.rs",
            "driver.rs",
            "exporter.c",
            "exporter-msvc.def",
            "exporter-gnu.def"
        );
        let def = if case.target == MSVC32 { "exporter-msvc.def" } else { "exporter-gnu.def" };
        check_ordinals(&case, def, &[15, 18], include_str!("fixtures/raw-dylib-stdcall-ordinal/expected_output.txt"));
    }
}

fn check_ordinals(case: &Case, def: &str, ordinals: &[u16], expected: &str) {
    run(case.rustc("lib.rs").args(["--crate-type=rlib", "--crate-name=raw_dylib_test"]));
    let Some(imports) = link_importer(case, "driver.rs", "driver.exe") else { return };
    let exporter = imports.split("Import {").find(|block| block.contains("Name: exporter.dll")).unwrap();
    let mut actual: Vec<u16> = exporter
        .lines()
        .filter_map(|line| {
            line.trim().strip_prefix("Symbol:")?.trim().strip_prefix('(')?.strip_suffix(')')?.parse().ok()
        })
        .collect();
    actual.sort_unstable();
    assert_eq!(actual, ordinals, "{imports}");
    c_provider(case, "exporter.c", "exporter.dll", Some(def));
    expected_runtime(case, "driver.exe", &[], expected);
}

#[test]
fn raw_dylib_alt_calling_convention() {
    if !has("clang") || !has("llvm-readobj") {
        eprintln!("skipping: requires clang and llvm-readobj");
        return;
    }
    for case in windows32_cases() {
        stage!(case, "raw-dylib-alt-calling-convention", "lib.rs", "driver.rs", "extern.c");
        run(case
            .rustc("lib.rs")
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--crate-type=rlib", "--crate-name=raw_dylib_alt_calling_convention_test"]));
        let Some(imports) = link_importer(&case, "driver.rs", "driver.exe") else { continue };
        assert!(imports.contains("Name: extern.dll"), "{imports}");
        for symbol in ["stdcall_fn_1", "fastcall_fn_1", "stdcall_fn_10", "fastcall_fn_10"] {
            assert!(imports.contains(symbol), "{imports}");
        }
        assert_eq!(imports.contains("vectorcall_fn_1"), case.target == MSVC32, "{imports}");
        c_provider(&case, "extern.c", "extern.dll", None);
        expected_runtime(
            &case,
            "driver.exe",
            &[],
            include_str!("fixtures/raw-dylib-alt-calling-convention/output.txt"),
        );
        if case.target == MSVC32 {
            expected_runtime(
                &case,
                "driver.exe",
                &["true"],
                include_str!("fixtures/raw-dylib-alt-calling-convention/output.msvc.txt"),
            );
        }
    }
}

#[test]
fn raw_dylib_import_name_type() {
    if !has("clang") || !has("llvm-readobj") {
        eprintln!("skipping: requires clang and llvm-readobj");
        return;
    }
    for case in windows32_cases() {
        stage!(case, "raw-dylib-import-name-type", "driver.rs", "extern.c", "extern.msvc.def", "extern.gnu.def");
        let Some(imports) = link_importer(&case, "driver.rs", "driver.exe") else { continue };
        for symbol in [
            "LooksLikeAPrivateGlobal",
            "stdcall_fn_undecorated",
            "stdcall_fn_noprefix@4",
            "_stdcall_fn_decorated@4",
            "fastcall_fn_noprefix@4",
            "@fastcall_fn_decorated@4",
            "extern_variable_undecorated",
            "extern_variable_noprefix",
            "extern_variable_decorated",
        ] {
            assert!(imports.contains(&format!("Symbol: {symbol} ")), "{imports}");
        }
        let def = if case.target == MSVC32 { "extern.msvc.def" } else { "extern.gnu.def" };
        c_provider(&case, "extern.c", "extern.dll", Some(def));
        expected_runtime(&case, "driver.exe", &[], include_str!("fixtures/raw-dylib-import-name-type/output.txt"));
    }
}
