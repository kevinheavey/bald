//! Exercise the real Cargo driver, Rust standard library, unwinder, C
//! runtime and frozen DSO scope together. Only the valid image is executed.
#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate::{Error, validate_invocation};
use bald_validate_capture::replay;
use bald_validate_elf::parse_pie;
use std::env;
use std::path::Path;
use std::process::Command;

#[test]
#[ignore = "requires Cargo, glibc, GCC, Bald and the link_snapshot example"]
fn cargo_std_panic_and_unwind() {
    let dir = tempfile::tempdir().unwrap();
    let bundle = dir.path().join("frozen");
    let report = dir.path().join("result.json");
    let script = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../scripts/capture-validator-cargo.py");
    let status = Command::new("python3")
        .arg(script)
        .args(["--package", "validator-std", "--runs", "0"])
        .arg("--linker")
        .arg(env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap())
        .arg("--snapshot")
        .arg(env::var_os("BALD_INTERNAL_TEST_SNAPSHOT").unwrap())
        .args(["--validator", env!("CARGO_BIN_EXE_bald-validate")])
        .arg("--destination")
        .arg(&bundle)
        .arg("--json")
        .arg(&report)
        .status()
        .unwrap();
    assert!(status.success());
    let json: serde_json::Value = serde_json::from_slice(&std::fs::read(report).unwrap()).unwrap();
    assert_eq!(json["version"], "validator-std 42");
    assert_eq!(json["unwind"], "caught panic");
    let saved = replay(&bundle, json["pin"].as_str().unwrap()).unwrap();
    let cmd = &saved.invocation;
    assert!(cmd.gc_sections && cmd.pie && cmd.eh_frame_hdr);
    let coverage = validate_invocation(cmd, &saved.image).unwrap();
    assert!(coverage.fields > 0 && coverage.frames > 0 && coverage.dynamic_fields > 0);

    let image = parse_pie(&saved.image).unwrap();
    let section = |name: &[u8]| image.sections.iter().find(|s| s.name == name).unwrap();
    let symbol = |name: &[u8]| image.symbols.iter().find(|s| s.name == name).unwrap();
    let reject = |bad: &[u8], reason: &str| {
        let err = validate_invocation(cmd, bad).unwrap_err();
        assert!(matches!(&err, Error::Contradiction(s) if s.contains(reason)), "expected {reason:?}, got {err}");
    };
    let change = |at: u64, reason: &str| {
        let mut bad = saved.image.clone();
        bad[at as usize] ^= 1;
        reject(&bad, reason);
    };

    let probe = image.symbols.iter().find(|s| s.kind == 2 && s.name.ends_with(b"validator_probe")).unwrap();
    let text = image.sections[probe.section];
    change(text.offset + probe.value - text.addr, "unrelocated byte");
    let sites = bald_validate_frames::initial_pc_sites(&image).unwrap();
    let (index, initial_pc) = sites[&probe.value];
    change(image.sections[index].offset + initial_pc + 4, "wrong range");
    let row = sites.keys().position(|pc| *pc == probe.value).unwrap();
    change(section(b".eh_frame_hdr").offset + 16 + 8 * row as u64, "search entry");
    // The FDE for validator_probe has a PC-relative cleanup table pointer.
    let frame = image.sections[index];
    let field = initial_pc + 9;
    let at = field as usize;
    assert_eq!(frame.data[at - 1], 4);
    let disp = i32::from_le_bytes(frame.data[at..at + 4].try_into().unwrap());
    let cleanup = (frame.addr + field).checked_add_signed(disp.into()).unwrap();
    let tables = section(b".gcc_except_table");
    assert!((tables.addr..tables.addr + tables.size).contains(&cleanup));
    change(tables.offset + cleanup - tables.addr, "unrelocated byte");
    change(frame.offset + field, "wrong personality or LSDA");

    // Repoint the actual DW.ref cell and its RELATIVE addend together
    // to another valid function. Rust still needs its own personality.
    let cell = symbol(b"DW.ref.rust_eh_personality");
    let owner = image.sections[cell.section];
    let at = (owner.offset + cell.value - owner.addr) as usize;
    let relas = section(b".rela.dyn");
    let rows = relas.data.as_chunks::<24>().0;
    let row = rows.iter().position(|r| r[..8] == cell.value.to_le_bytes() && r[8..16] == 8u64.to_le_bytes()).unwrap();
    let mut bad = saved.image.clone();
    for site in [at, relas.offset as usize + 24 * row + 16] {
        assert_eq!(bad[site..site + 8], symbol(b"rust_eh_personality").value.to_le_bytes());
        bad[site..site + 8].copy_from_slice(&probe.value.to_le_bytes());
    }
    reject(&bad, "expected target");

    // The version indices are assigned by the linker. Require the CRT
    // and unwinder sites to refer to their respective frozen providers.
    let strings = section(b".dynstr").data;
    let versions = section(b".gnu.version");
    let index = |name: &[u8]| {
        let row = section(b".dynsym")
            .data
            .as_chunks::<24>()
            .0
            .iter()
            .position(|r| {
                let at = u32::from_le_bytes(r[..4].try_into().unwrap()) as usize;
                strings[at..].split(|&b| b == 0).next() == Some(name)
            })
            .unwrap();
        versions.offset as usize + row * 2
    };
    let crt = index(b"__libc_start_main");
    let resume = index(b"_Unwind_Resume");
    let mut bad = saved.image.clone();
    bad[resume..resume + 2].copy_from_slice(&saved.image[crt..crt + 2]);
    reject(&bad, "import or version");
}
