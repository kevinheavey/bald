//! `__declspec(thread)` programs linked in lld-link mode and run, compared
//! with LLD 23: thread-local data across objects, archives, COMDATs (C++
//! inline variables), LTO and `/OPT:REF`, over-aligned variables, TLS
//! callbacks and i386. Each program brings its own `_tls_used` in place of
//! the CRT's, so the links need nothing but kernel32.

use crate::support::{cc_for, clang_tools, exit_code};
use bald_test_support_lld::{Flavor, reference_lld, reference_lld_path};
use bald_test_support_pe::pe::{P, bald_as_lld_link, readobj, run};
use std::path::{Path, PathBuf};
use std::process::Command;

const X64: &str = "x86_64-pc-windows-msvc";
const I386: &str = "i686-pc-windows-msvc";

/// The CRT's TLS support reduced to the directory and its bounds: the
/// template runs from `.tls` to `.tls$ZZZ`, and callbacks, when given, are
/// the pointers between `.CRT$XLA` and `.CRT$XLZ`.
fn tls_support(callbacks: bool) -> String {
    let (lists, first) = if callbacks {
        (
            "__attribute__((section(\".CRT$XLA\"))) void *__xl_a = 0;\n\
             __attribute__((section(\".CRT$XLZ\"))) void *__xl_z = 0;\n",
            "(Word)(&__xl_a + 1)",
        )
    } else {
        ("", "0")
    };
    format!(
        "typedef __UINTPTR_TYPE__ Word;\n{lists}\
         unsigned int _tls_index = 0;\n\
         __attribute__((section(\".tls\"))) char _tls_start = 0;\n\
         __attribute__((section(\".tls$ZZZ\"))) char _tls_end = 0;\n\
         typedef struct {{ Word start, end, index, callbacks; unsigned zero_fill, characteristics; }} TlsDirectory;\n\
         __attribute__((section(\".rdata$T\"), used)) const TlsDirectory _tls_used = {{\n\
             (Word)&_tls_start, (Word)&_tls_end, (Word)&_tls_index, {first}, 0, 0 }};\n"
    )
}

/// kernel32's thread functions, and `run_thread(worker)`: the worker's exit
/// code, or 99 when the thread cannot be made.
const THREADS: &str = "typedef void *HANDLE; typedef unsigned long DWORD;\n\
    __declspec(dllimport) HANDLE __stdcall CreateThread(void *, __SIZE_TYPE__, DWORD (__stdcall *)(void *), void *, DWORD, DWORD *);\n\
    __declspec(dllimport) DWORD __stdcall WaitForSingleObject(HANDLE, DWORD);\n\
    __declspec(dllimport) int __stdcall GetExitCodeThread(HANDLE, DWORD *);\n\
    static int run_thread(DWORD (__stdcall *worker)(void *)) {\n\
        HANDLE thread = CreateThread(0, 0, worker, 0, 0, 0);\n\
        if (!thread) return 99;\n\
        WaitForSingleObject(thread, 0xffffffff);\n\
        DWORD code = 98;\n\
        GetExitCodeThread(thread, &code);\n\
        return (int)code;\n\
    }\n";

/// A thread sees every variable's initial value, zero-filled tail included,
/// while the main thread keeps its own changes; `other_tls` lives elsewhere.
fn threads_program() -> String {
    format!(
        "{THREADS}\
         __declspec(thread) int counter = 7;\n\
         __declspec(thread) int zeroed[64];\n\
         extern __declspec(thread) int other_tls;\n\
         int bump_other(void);\n\
         static DWORD __stdcall worker(void *arg) {{\n\
             if (counter != 7 || zeroed[63] != 0 || other_tls != 3) return 10;\n\
             counter = 91; zeroed[63] = 1;\n\
             return bump_other() == 4 ? 0 : 11;\n\
         }}\n\
         int main(void) {{\n\
             counter = 42; zeroed[63] = 5; other_tls = 100;\n\
             int code = run_thread(worker);\n\
             if (code) return 30 + code;\n\
             return counter == 42 && zeroed[63] == 5 && other_tls == 100 ? 0 : 40;\n\
         }}\n"
    )
}

const OTHER: &str = "__declspec(thread) int other_tls = 3;\nint bump_other(void) { return ++other_tls; }\n";

struct Tls {
    t: P,
    kernel32: PathBuf,
}

fn setup() -> Option<Tls> {
    if !reference_lld_path(Flavor::LldLink).is_file() {
        eprintln!("skipping: no reference lld-link");
        return None;
    }
    if !clang_tools(&["llvm-lib", "llvm-dlltool"]) {
        return None;
    }
    let t = P::new();
    let kernel32 = t.import_lib("kernel32", &["CreateThread", "WaitForSingleObject", "GetExitCodeThread"])?;
    Some(Tls { t, kernel32 })
}

impl Tls {
    fn cc(&self, target: &str, name: &str, source: &str, flags: &[&str]) -> PathBuf {
        // Without the CRT there is no dynamic TLS initialization to guard.
        // Clang before 19 neither guards it nor takes the option.
        static GUARDS: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        let guards = *GUARDS.get_or_init(|| {
            let probe = self.t.path("tls-guard-probe.c");
            std::fs::write(&probe, "int x;\n").unwrap();
            Command::new("clang")
                .args(["--target=x86_64-pc-windows-msvc", "-fno-ms-tls-guards", "-c", "-o"])
                .arg(probe.with_extension("obj"))
                .arg(&probe)
                .output()
                .is_ok_and(|out| out.status.success())
        });
        let no_guards: &[&str] = if guards { &["-fno-ms-tls-guards"] } else { &[] };
        cc_for(&self.t, target, name, source, &[no_guards, flags].concat())
    }

    fn support(&self, target: &str, callbacks: bool) -> PathBuf {
        let name = format!("tls-{target}-{callbacks}.c");
        self.cc(target, &name, &tls_support(callbacks), &[])
    }

    /// Link with lld-link and bald, run both, and compare their exit codes
    /// (where the host runs PE images) and TLS directories.
    #[track_caller]
    fn same(&self, stem: &str, args: &[&str], inputs: &[&Path]) {
        let mut bald = bald_as_lld_link(self.t.dir.path());
        bald.env("BALD_CACHE", "0");
        let images = [(reference_lld(Flavor::LldLink), "ref"), (bald, "bald")].map(|(mut command, who)| {
            let image = self.t.path(&format!("{stem}.{who}.exe"));
            let output = command
                .current_dir(self.t.dir.path())
                .args(["/nologo", "/nodefaultlib", "/subsystem:console", "/entry:main"])
                .arg(format!("/out:{}", image.display()))
                .args(args)
                .args(inputs)
                .output()
                .unwrap();
            assert!(output.status.success(), "{stem}: {who}: {}", String::from_utf8_lossy(&output.stderr));
            image
        });
        let directory = |image: &Path| {
            readobj(&["--coff-tls-directory"], image)
                .lines()
                .map(str::trim)
                .filter(|line| !line.starts_with("File:"))
                .map(str::to_owned)
                .collect::<Vec<_>>()
        };
        assert_eq!(directory(&images[1]), directory(&images[0]), "{stem}: bald's TLS directory is lld-link's");
        if let Some(code) = exit_code(&images[0]) {
            assert_eq!(code, 0, "{stem}: lld-link's program");
            assert_eq!(exit_code(&images[1]), Some(0), "{stem}: bald's program");
        }
    }
}

/// Threads get fresh copies of variables from several objects, whether those
/// objects are given directly, come from an archive, or are bitcode.
#[test]
fn threads_get_fresh_copies_across_objects_archives_and_lto() {
    let Some(tls) = setup() else { return };
    let support = tls.support(X64, false);
    let main = tls.cc(X64, "main.c", &threads_program(), &[]);
    let other = tls.cc(X64, "other.c", OTHER, &[]);
    tls.same("objects", &[], &[&main, &other, &support, &tls.kernel32]);
    let archive = tls.t.llvm_lib("other.lib", &[&other]);
    tls.same("archive", &[], &[&main, &archive, &support, &tls.kernel32]);
    let main = tls.cc(X64, "main-lto.c", &threads_program(), &["-flto"]);
    let other = tls.cc(X64, "other-lto.c", OTHER, &["-flto"]);
    tls.same("lto", &[], &[&main, &other, &support, &tls.kernel32]);
}

/// An over-aligned variable raises the template's alignment and stays aligned
/// in every thread; `/OPT:REF` drops an unused variable as lld-link does.
#[test]
fn template_alignment_and_unused_variables_match() {
    let Some(tls) = setup() else { return };
    let support = tls.support(X64, false);
    let aligned = tls.cc(
        X64,
        "aligned.c",
        &format!(
            "{THREADS}\
             __declspec(thread) char small = 1;\n\
             __declspec(thread) __declspec(align(64)) char wide[3] = {{9, 8, 7}};\n\
             static DWORD __stdcall worker(void *arg) {{\n\
                 return (__UINTPTR_TYPE__)wide % 64 == 0 && wide[0] == 9 && small == 1 ? 0 : 1;\n\
             }}\n\
             int main(void) {{ return (__UINTPTR_TYPE__)wide % 64 ? 50 : run_thread(worker); }}\n"
        ),
        &[],
    );
    tls.same("aligned", &[], &[&aligned, &support, &tls.kernel32]);
    let unused = tls.cc(
        X64,
        "unused.c",
        "__declspec(thread) int used_tls = 4;\n\
         __declspec(thread) int unused_tls[100] = {1};\n\
         int main(void) { return used_tls - 4; }\n",
        &["-fdata-sections"],
    );
    tls.same("opt-ref", &["/opt:ref"], &[&unused, &support]);
    tls.same("opt-noref", &["/opt:noref"], &[&unused, &support]);
}

/// Two objects' C++ inline `thread_local` COMDATs become one variable.
#[test]
fn inline_thread_locals_fold_to_one_variable() {
    let Some(tls) = setup() else { return };
    let support = tls.support(X64, false);
    let first = tls.cc(
        X64,
        "one.cpp",
        "inline thread_local int shared_tls = 5;\nint from_one() { return ++shared_tls; }\n",
        &["-std=c++17"],
    );
    let second = tls.cc(
        X64,
        "two.cpp",
        "inline thread_local int shared_tls = 5;\nint from_one();\n\
         extern \"C\" int main() { int a = from_one(); return a == 6 && shared_tls == 6 ? 0 : 1; }\n",
        &["-std=c++17", "-Wno-main"],
    );
    tls.same("inline", &[], &[&first, &second, &support]);
}

/// A TLS callback listed between `.CRT$XLA` and `.CRT$XLZ` runs before the
/// entry point.
#[test]
fn tls_callbacks_run_before_the_entry_point() {
    let Some(tls) = setup() else { return };
    let support = tls.support(X64, true);
    let program = tls.cc(
        X64,
        "callback.c",
        "int attached = 0;\n\
         static void __stdcall on_tls(void *h, unsigned long reason, void *r) { if (reason == 1) attached += 1; }\n\
         __attribute__((section(\".CRT$XLB\"), used)) void (__stdcall *callback)(void *, unsigned long, void *) = on_tls;\n\
         __declspec(thread) int value = 3;\n\
         int main(void) { return attached == 1 && value == 3 ? 0 : 1 + attached; }\n",
        &[],
    );
    tls.same("callbacks", &[], &[&program, &support]);
}

/// i386 code reaches its thread's block through `fs:[0x2c]` and `_tls_index`.
#[test]
fn i386_threads_get_fresh_copies() {
    let Some(tls) = setup() else { return };
    // `-k` imports the stdcall functions by their undecorated names.
    let def = tls.t.path("kernel32_32.def");
    std::fs::write(
        &def,
        "LIBRARY kernel32.dll\nEXPORTS\nCreateThread@24\nWaitForSingleObject@8\nGetExitCodeThread@8\n",
    )
    .unwrap();
    let kernel32 = tls.t.path("kernel32_32.lib");
    run(Command::new("llvm-dlltool").args(["-m", "i386", "-k", "-d"]).arg(&def).arg("-l").arg(&kernel32));
    // The CRT's absolute `__tls_array`: the TEB offset of the TLS pointer array.
    let tls_array = ".globl @feat.00\n.set @feat.00, 1\n.globl __tls_array\n.set __tls_array, 44\n";
    let tls_array = cc_for(&tls.t, I386, "tls_array.s", tls_array, &[]);
    let support = tls.support(I386, false);
    let main = tls.cc(I386, "main32.c", &threads_program(), &[]);
    let other = tls.cc(I386, "other32.c", OTHER, &[]);
    tls.same("i386", &["/machine:x86"], &[&main, &other, &support, &tls_array, &kernel32]);
}
