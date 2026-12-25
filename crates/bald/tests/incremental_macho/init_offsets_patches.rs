#![cfg(unix)]
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_macho::image::{read_at_vmaddr, segments};
use bald_test_support_macho::macho::{Md, have_tools, sym_addr};
use std::path::{Path, PathBuf};
use std::process::Command;

fn object(t: &Md, arch: &str, value: u32) -> PathBuf {
    let ret = |value| {
        if arch == "arm64" { format!("mov w0,#{value}\nret") } else { format!("mov ${value},%eax\nretq") }
    };
    t.cc_for(
        &format!("{arch}-apple-macos14"),
        "input.s",
        &format!(
            ".text\n.globl _ctor,_value\n_ctor: {}\n_value: {}\n\
             .section __DATA,__mod_init_func,mod_init_funcs\n.p2align 3\n.quad _ctor\n\
             .subsections_via_symbols\n",
            ret(0),
            ret(value)
        ),
    )
}

fn link(t: &Md, arch: &str, inputs: &[&PathBuf], incremental: bool, fresh: bool) -> (PathBuf, String) {
    let output = t.path(if fresh { "fresh.dylib" } else { "cached.dylib" });
    let mut command = Command::new(bald_executable());
    command.args(bald_test_support_incremental::SERIAL_STATS).args(bald_test_support_incremental::dylib_args(
        arch,
        "14",
        "/init.dylib",
    ));
    if incremental {
        command.arg("--incremental");
    }
    let result = command
        .args(inputs)
        .arg("-o")
        .arg(&output)
        .env("ZERO_AR_DATE", "1")
        .env("BALD_CACHE", if fresh { PathBuf::from("0") } else { t.path("cache") })
        .checked_output();
    (output, String::from_utf8_lossy(&result.stderr).into_owned())
}

fn verify(image: &Path, arch: &str, incremental: bool, expected: u32) {
    let data = std::fs::read(image).unwrap();
    let value =
        bald_test_support_incremental::constant_return_value(sym_addr(image, "_value"), arch == "arm64", |address| {
            read_at_vmaddr(&data, address, if arch == "arm64" { 4 } else { 5 }).unwrap().to_vec()
        });
    assert_eq!(value, expected);
    let segments = segments(&data);
    let sections = || segments.iter().flat_map(|segment| &segment.sections);
    if incremental {
        // Patches place its pointers.
        assert!(sections().any(|section| section.name == "__mod_init_func"));
        assert!(!sections().any(|section| section.name == "__init_offsets"));
        return;
    }
    let text = segments.iter().find(|segment| segment.name == "__TEXT").unwrap();
    let init = text.sections.iter().find(|section| section.name == "__init_offsets").unwrap();
    assert_eq!(init.size, 4);
    let at = init.file_offset as usize;
    let offset = u32::from_le_bytes(data[at..at + 4].try_into().unwrap());
    assert_eq!(u64::from(offset) + text.vmaddr, sym_addr(image, "_ctor"));
    assert!(!sections().any(|section| section.name == "__mod_init_func"));
}

/// Check that a table of `image` holds pointers to `functions`, in order.
fn assert_runs(image: &Path, table: &str, functions: &[&str]) {
    let data = std::fs::read(image).unwrap();
    let segments = segments(&data);
    let section = segments.iter().flat_map(|segment| &segment.sections).find(|section| section.name == table).unwrap();
    let at = section.file_offset as usize;
    // A chained rebase holds its target in the low 36 bits.
    let pointers = data[at..at + section.size as usize].as_chunks::<8>().0.iter();
    let pointers = pointers.map(|word| u64::from_le_bytes(*word) & ((1 << 36) - 1));
    let base = segments.iter().find(|segment| segment.name == "__TEXT").unwrap().vmaddr;
    let expected: Vec<u64> = functions.iter().map(|name| sym_addr(image, name) - base).collect();
    assert_eq!(pointers.collect::<Vec<_>>(), expected, "{}: {functions:?}", image.display());
}

#[test]
fn chained_constructor_tables_keep_plain_body_patches() {
    bald_test_support_host_tools::skip_unless!(have_tools(), "skipping: Mach-O compiler or LLVM tools unavailable");
    for arch in ["arm64", "x86_64"] {
        for incremental in [false, true] {
            let t = Md::new();
            let input = object(&t, arch, 1);
            let (image, _) = link(&t, arch, &[&input], incremental, false);
            verify(&image, arch, incremental, 1);
            for value in [2, 3] {
                object(&t, arch, value);
                let (cached, log) = link(&t, arch, &[&input], incremental, false);
                assert!(log.contains("patch-link:"), "{arch} incremental={incremental}: {log}");
                let (fresh, _) = link(&t, arch, &[&input], incremental, true);
                verify(&cached, arch, incremental, value);
                verify(&fresh, arch, incremental, value);
            }
        }
    }
}

/// An image with a constructor used to keep no state for structural patches,
/// so that edits which moved a function, or changed the constructors, linked
/// any C++ program with a static initializer in full.
#[test]
fn programs_with_constructors_take_structural_patches() {
    bald_test_support_host_tools::skip_unless!(have_tools(), "skipping: Mach-O compiler or LLVM tools unavailable");
    for arch in ["arm64", "x86_64"] {
        let t = Md::new();
        let source = |constructors: &[&str], padding: usize| {
            let nops = "nop\n".repeat(padding);
            let bodies: String = constructors.iter().map(|name| format!("{name}:\n{nops}ret\n")).collect();
            let table: String = constructors.iter().map(|name| format!(".quad {name}\n")).collect();
            t.cc_for(
                &format!("{arch}-apple-macos14"),
                "input.s",
                &format!(
                    ".text\n.globl _value\n_value:\n{nops}ret\n{bodies}\
                     .section __DATA,__mod_init_func,mod_init_funcs\n.p2align 3\n{table}.subsections_via_symbols\n"
                ),
            )
        };
        let input = source(&["_first"], 1);
        link(&t, arch, &[&input], true, false);
        // Another table links in full, and the image it leaves is patched again.
        let edits: [(&[&str], usize, bool); 5] = [
            (&["_first"], 400, true),
            (&["_first", "_second"], 400, false),
            (&["_first", "_second"], 900, true),
            (&["_second"], 900, false),
            (&["_second"], 1500, true),
        ];
        for (constructors, padding, patched) in edits {
            source(constructors, padding);
            let (cached, log) = link(&t, arch, &[&input], true, false);
            assert!(!patched || log.contains("patch-link:"), "{arch} {constructors:?} {padding}: {log}");
            assert_runs(&cached, "__mod_init_func", constructors);
        }
    }
}

/// Each pointer that has a name of its own is an atom, which a patch finds by
/// its name. It put each back where it was, though the source had them in
/// another order, or in an object that the link reads later.
#[test]
fn named_pointers_run_in_the_order_of_the_inputs() {
    bald_test_support_host_tools::skip_unless!(have_tools(), "skipping: Mach-O compiler or LLVM tools unavailable");
    for arch in ["arm64", "x86_64"] {
        for (table, kind) in [("__mod_init_func", "mod_init_funcs"), ("__mod_term_func", "mod_term_funcs")] {
            let t = Md::new();
            let object = |file: &str, functions: &[&str], padding: usize| {
                let nops = "nop\n".repeat(padding);
                let code: String =
                    functions.iter().map(|name| format!(".globl {name}\n{name}:\n{nops}ret\n")).collect();
                let pointers: String = (functions.iter())
                    .map(|name| format!(".globl {name}_pointer\n{name}_pointer: .quad {name}\n"))
                    .collect();
                t.cc_for(
                    &format!("{arch}-apple-macos14"),
                    file,
                    &format!(
                        ".text\n{code}.section __DATA,{table},{kind}\n.p2align 3\n{pointers}.subsections_via_symbols\n"
                    ),
                )
            };
            let edits: [(&[&str], &[&str], bool); 5] = [
                (&["_a", "_b"], &["_c"], false),
                (&["_a", "_b"], &["_c"], true),
                (&["_b", "_a"], &["_c"], false),
                (&["_b"], &["_c", "_a"], false),
                (&["_b"], &["_c", "_a"], true),
            ];
            for (step, (first, last, patched)) in edits.into_iter().enumerate() {
                let inputs = [object("first.s", first, 1 + step * 400), object("last.s", last, 1)];
                let (cached, log) = link(&t, arch, &[&inputs[0], &inputs[1]], true, false);
                assert!(!patched || log.contains("patch-link:"), "{arch} {table} {step}: {log}");
                assert_runs(&cached, table, &[first, last].concat());
            }
        }
    }
}
