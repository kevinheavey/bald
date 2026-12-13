//! Check both consumers of rustc's anonymous shared library.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu", not(kani)))]
#![forbid(unsafe_code)]
mod hosted;

use bald_validate::{Error, validate_invocation};
use std::{fs, process::Command};

#[test]
#[ignore = "requires rustc, GCC, glibc, Bald and the link_snapshot example"]
fn compiler_metadata_and_loader_exports() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("mini.rs"),
        r#"extern crate proc_macro;
use proc_macro::TokenStream;
#[proc_macro]
pub fn answer(_:TokenStream)->TokenStream { "42".parse().unwrap() }
"#,
    )
    .unwrap();
    let status = hosted::compiler(dir, "rustc", "bfd")
        .args(["--crate-type", "proc-macro", "-Clink-self-contained=-linker", "-Clinker=cc"])
        .arg(format!("-Clink-arg=-B{}/", dir.join("shim").display()))
        .args([
            "-Clink-arg=-Wl,--no-incremental,--no-fork,--build-id=none",
            "-Clink-arg=-fno-use-linker-plugin",
            "-Clink-arg=-fuse-ld=bfd",
            "-Cstrip=debuginfo",
            "mini.rs",
            "-o",
            "libmini.so",
        ])
        .status()
        .unwrap();
    assert!(status.success());
    let pin = fs::read_to_string(dir.join("pin")).unwrap();
    let mut saved = bald_validate_capture::replay(&dir.join("frozen"), pin.trim()).unwrap();
    assert_eq!(saved.image, fs::read(dir.join("libmini.so")).unwrap());
    validate_invocation(&saved.invocation, &saved.image).unwrap();

    // Ask the compiler to actually load the checked library and expand its macro.
    fs::write(dir.join("use.rs"), "const _: [(); 42] = [(); mini::answer!()];").unwrap();
    assert!(
        Command::new("rustc")
            .current_dir(dir)
            .args([
                "--crate-name=consumer",
                "--crate-type=lib",
                "--emit=metadata",
                "--extern",
                "mini=libmini.so",
                "use.rs"
            ])
            .status()
            .unwrap()
            .success()
    );

    let elf = bald_validate_elf::parse_pie(&saved.image).unwrap();
    let section = |name: &[u8]| *elf.sections.iter().find(|s| s.name == name).unwrap();
    let change = |offset: u64, reason: &str| {
        let mut bad = saved.image.clone();
        bad[offset as usize] ^= 1;
        let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
        assert!(matches!(&err,Error::Contradiction(s) if s.contains(reason)), "expected {reason}, got {err}");
    };
    let metadata = section(b".rustc");
    change(metadata.offset + metadata.size - 1, "wrong .rustc metadata");
    let symbols = section(b".dynsym");
    let names = section(b".dynstr").data;
    for prefix in [b"rust_metadata_".as_slice(), b"__rustc_proc_macro_decls_"] {
        let row = symbols
            .data
            .as_chunks::<24>()
            .0
            .iter()
            .position(|r| {
                let start = u32::from_le_bytes(r[..4].try_into().unwrap()) as usize;
                names[start..].starts_with(prefix)
            })
            .unwrap();
        change(symbols.offset + row as u64 * 24 + 8, "wrong shared export");
    }
    let got = section(b".got");
    let records = section(b".rela.dyn");
    let mut modules = Vec::new();
    for row in records.data.as_chunks::<24>().0 {
        if row[8..16] == 16u64.to_le_bytes() {
            let slot = u64::from_le_bytes(row[..8].try_into().unwrap());
            let at = got.offset + (slot - got.addr);
            modules.push(at as usize);
            change(at, "invalid localized TLS module pair");
            change(at + 8, "missing expected TLS slot");
        }
    }
    // Exchanging offsets preserves the entire set of required pairs.
    // The original instructions must reach the right one at every use.
    assert!(modules.len() > 1);
    let mut bad = saved.image.clone();
    for byte in 8..16 {
        bad.swap(modules[0] + byte, modules[1] + byte);
    }
    let err = validate_invocation(&saved.invocation, &bad).unwrap_err();
    assert!(matches!(&err, Error::Contradiction(s) if s.contains("expected target")), "{err}");
    let script = &mut saved.invocation.version_script.as_mut().unwrap().1;
    *script = b"{ global: *; local: *; };".as_slice().into();
    assert!(matches!(validate_invocation(&saved.invocation, &saved.image), Err(Error::Unsupported(_))));
}
