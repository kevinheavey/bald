#![cfg(target_os = "linux")]
use bald_test_support_drivers::CheckedCommand;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use crate::support::{wasm_compile_o2, wasm_setup};
use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_tools::available;
use bald_test_support_lld::{Flavor, reference_lld_path};

fn wasm_link(reference: Option<&Path>, args: &[&str], object: &Path, out: &Path) -> Output {
    let mut command = if let Some(reference) = reference {
        Command::new(reference)
    } else {
        let mut command = Command::new(bald_executable());
        command
            .env("BALD_CACHE", "0")
            .args(["-flavor", "wasm"])
            .arg("--lto-library")
            .arg(bald_test_support_dynamic::elf_dynamic::clang_file("libLTO.so").expect("clang's libLTO.so"));
        command
    };
    command.args(args).input_output(object, out).output().unwrap()
}

fn clang_path(option: &str) -> PathBuf {
    let output = Command::new("clang").arg(option).output().unwrap();
    assert!(output.status.success(), "clang {option}: {}", String::from_utf8_lossy(&output.stderr));
    let path = PathBuf::from(String::from_utf8(output.stdout).unwrap().trim());
    assert!(path.is_file(), "clang {option} returned unavailable tool {}", path.display());
    path
}

/// With `--lto-partitions=2` the LTO module is split so that one partition
/// defines the TLS variable and uses it, while the other partition only carries
/// an unused external declaration of it. That partition has no function with
/// the `atomics` feature, so the WebAssembly backend strips `thread_local` from
/// it and the compiled object holds a plain (non-TLS) undefined data symbol
/// that no relocation uses. wasm-ld 23 accepts the link (the unused undefined
/// binds to the TLS definition) and the module runs.
#[test]
fn lld_partitioned_lto_accepts_an_unused_non_tls_declaration_of_a_tls_variable() {
    let Some(dir) = wasm_setup() else { return };
    let dir = dir.path();
    let object = wasm_compile_o2(
        dir,
        "counter",
        "_Thread_local int value = 7;\nint bump(void) { return ++value; }\n",
        &["-flto", "-matomics", "-mbulk-memory"],
    );
    let args = ["--no-entry", "--export=bump", "--shared-memory", "--max-memory=131072", "--lto-partitions=2"];
    let pinned = reference_lld_path(Flavor::WasmLd);
    let matching = clang_path("-print-prog-name=wasm-ld");
    let pinned_out = dir.join("pinned.wasm");
    let reference = wasm_link(Some(&pinned), &args, &object, &pinned_out);
    assert!(reference.status.success(), "pinned wasm-ld failed: {}", String::from_utf8_lossy(&reference.stderr));
    // Bald enables atomics and bulk memory for shared-memory LTO.
    // Give Clang's linker that same backend policy. Otherwise LLVM 22
    // disallows shared memory in the partition with no functions.
    let mut matching_args = args.to_vec();
    matching_args.extend(["-mllvm", "-mattr=+atomics,+bulk-memory"]);
    let matching_out = dir.join("matching.wasm");
    let reference = wasm_link(Some(&matching), &matching_args, &object, &matching_out);
    assert!(reference.status.success(), "matching wasm-ld failed: {}", String::from_utf8_lossy(&reference.stderr));
    let bald_out = dir.join("bald-strict.wasm");
    let bald = wasm_link(None, &args, &object, &bald_out);
    assert!(bald.status.success(), "{}", String::from_utf8_lossy(&bald.stderr));
    let mut images = vec![pinned_out, matching_out, bald_out];
    for (mode, flags) in
        [("one", vec!["--lto-partitions=1"]), ("two", vec!["--lto-partitions=2", "--no-check-features"])]
    {
        let mut args = args[..4].to_vec();
        args.extend(flags);
        for (name, linker) in [("matching", Some(matching.as_path())), ("bald", None)] {
            let image = dir.join(format!("{name}-{mode}.wasm"));
            let output = wasm_link(linker, &args, &object, &image);
            assert!(output.status.success(), "{name}/{mode}: {}", String::from_utf8_lossy(&output.stderr));
            images.push(image);
        }
    }
    if available("node") {
        for image in images {
            Command::new("node")
                .args([
                    "-e",
                    r#"
const fs=require('fs'), assert=require('assert');
const bytes=fs.readFileSync(process.argv[1]);
assert(WebAssembly.validate(bytes));
const instance=new WebAssembly.Instance(new WebAssembly.Module(bytes));
assert(instance.exports.memory.buffer instanceof SharedArrayBuffer);
assert.equal(instance.exports.bump(),8); assert.equal(instance.exports.bump(),9);
"#,
                ])
                .arg(image)
                .checked_output();
        }
    } else {
        eprintln!("skipping: runtime verification unavailable: node missing; all link controls checked");
    }
}

/// Without `--shared-memory`, LLVM makes a thread-local variable ordinary data
/// in a module left without functions, though its users still address it as
/// thread-local. Bald then compiles once more with atomics; the objects that
/// `--lto-obj-path` saves are the ones linked, and a cached link repeats it.
#[test]
fn lto_keeps_thread_locals_of_modules_without_functions() {
    let Some(dir) = wasm_setup() else { return };
    let dir = dir.path();
    let user = "extern _Thread_local int value; int bump(void) { return ++value; }\n";
    let threads = ["-matomics", "-mbulk-memory"];
    for (name, user_mode, mode) in [
        ("thin", Some("-flto=thin"), "-flto=thin"),
        ("native-thin", None, "-flto=thin"),
        ("native-full", None, "-flto"),
    ] {
        let user_args: Vec<_> = threads.into_iter().chain(user_mode).collect();
        let user = wasm_compile_o2(dir, &format!("{name}-user"), user, &user_args);
        let args = [&threads[..], &[mode]].concat();
        let value = wasm_compile_o2(dir, &format!("{name}-value"), "_Thread_local int value = 7;\n", &args);
        let (saved, cache) = (dir.join(format!("{name}-lto.o")), dir.join(format!("{name}-cache")));
        let saved_arg = format!("--lto-obj-path={}", saved.display());
        let cache_arg = format!("--thinlto-cache-dir={}", cache.display());
        let flags = ["--no-entry", "--export=bump", user.to_str().unwrap()];
        for (round, extra) in [&[][..], &[&*saved_arg], &[&*cache_arg], &[&*cache_arg]].into_iter().enumerate() {
            let out = dir.join(format!("{name}-{round}.wasm"));
            let output = wasm_link(None, &[&flags[..], extra].concat(), &value, &out);
            assert!(output.status.success(), "{name} {extra:?}: {}", String::from_utf8_lossy(&output.stderr));
            if available("node") {
                let script = "const m=new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
                    const e=new WebAssembly.Instance(m).exports; require('assert').deepEqual([e.bump(),e.bump()],[8,9]);";
                Command::new("node").args(["-e", script]).arg(out).checked_output();
            }
        }
        assert!(
            std::fs::read_dir(dir)
                .unwrap()
                .flatten()
                .any(|entry| { entry.file_name().to_string_lossy().starts_with(&format!("{name}-lto.o")) })
        );
    }
}
