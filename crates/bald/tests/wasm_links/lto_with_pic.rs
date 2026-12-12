use bald_test_support_drivers::{CheckedCommand, write_fixture};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use crate::support::wasm_setup;
use bald_test_support_wasm_objects::wasm_linker;
use bald_test_support_wasm_reader::import_names;

/// Compiles C `source` at -O2 for `target` with `flags` into `dir/name.o`.
fn wasm_compile(dir: &Path, target: &str, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    let c = write_fixture(dir.join(format!("{name}.c")), source);
    let object = dir.join(format!("{name}.o"));
    Command::new("clang")
        .arg(format!("--target={target}"))
        .args(["-O2", "-c"])
        .args(flags)
        .input_output(&c, &object)
        .checked_output();
    object
}

fn wasm_link(reference: bool, args: &[&OsStr], out: &Path) -> Output {
    wasm_linker(reference).args(args).arg("-o").arg(out).output().unwrap()
}

/// The module's imports as `module.name`, in section order.
fn imports(module: &Path) -> Vec<String> {
    import_names(&std::fs::read(module).unwrap(), true)
}

/// wasm-ld 23 tells LTO a definition is visible outside the IR only when a
/// regular object uses it or it is exported; in a `-pie` main module without
/// `--export-dynamic` nothing is exported by default, so an unused weak
/// default-visibility bitcode function is internalized and deleted by LTO,
/// whatever `--gc-sections` says, and its references vanish with it. With a
/// `-fPIC -fvisibility=default -flto` / `-flto=thin` object holding
/// `__attribute__((weak)) void report_error(const char *msg) {
/// platform_log(msg); }` (a default error hook nothing calls) next to the
/// exported `run`, `-pie --experimental-pic --import-memory --no-entry
/// --export=run --no-gc-sections` links with the reference (no import of
/// `platform_log`).
#[test]
fn pie_lto_drops_unexported_weak_function_without_gc_sections() {
    let Some(dir) = wasm_setup() else { return };
    let dir = dir.path();
    let source = "void platform_log(const char *msg);\n\
                  __attribute__((weak)) void report_error(const char *msg) { platform_log(msg); }\n\
                  int run(void) { return 42; }\n";
    let mut failures = Vec::new();
    for (target, extra) in [("wasm32-unknown-unknown", None), ("wasm64-unknown-unknown", Some("-mwasm64"))] {
        for lto in ["-flto=full", "-flto=thin"] {
            let object = wasm_compile(
                dir,
                target,
                &format!("hook_{}_{}", &target[..6], &lto[6..]),
                source,
                &["-fPIC", "-fvisibility=default", lto],
            );
            for dynamic in [false, true] {
                let mut args: Vec<&OsStr> = extra.iter().map(OsStr::new).collect();
                args.extend(
                    ["--experimental-pic", "-pie", "--import-memory", "--no-entry", "--export=run", "--no-gc-sections"]
                        .map(OsStr::new),
                );
                if dynamic {
                    args.push(OsStr::new("--unresolved-symbols=import-dynamic"));
                }
                args.push(object.as_os_str());
                let reference = dir.join("ref.wasm");
                let ours = dir.join("bald.wasm");
                let ref_output = wasm_link(true, &args, &reference);
                assert!(
                    ref_output.status.success(),
                    "{target} {lto}: wasm-ld failed: {}",
                    String::from_utf8_lossy(&ref_output.stderr)
                );
                let ref_imports = imports(&reference);
                assert!(
                    !ref_imports.iter().any(|name| name.ends_with("platform_log")),
                    "{target} {lto}: wasm-ld drops report_error: {ref_imports:?}"
                );
                let bald_output = wasm_link(false, &args, &ours);
                let case = format!("{target} {lto}{}", if dynamic { " import-dynamic" } else { "" });
                if !bald_output.status.success() {
                    failures
                        .push(format!("{case}: bald failed: {}", String::from_utf8_lossy(&bald_output.stderr).trim()));
                } else if imports(&ours) != ref_imports {
                    failures.push(format!("{case}: bald imports {:?}", imports(&ours)));
                }
            }
        }
    }
    assert!(
        failures.is_empty(),
        "wasm-ld 23 lets LTO delete the unexported, unused weak report_error of a PIE (also with \
         --no-gc-sections), so platform_log is never needed; bald kept it: {failures:?}"
    );
}
