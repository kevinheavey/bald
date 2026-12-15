//! A global that moves between two objects of one patch, which alone use
//! it, takes a new address in the object that now defines it.

use bald_test_support_base::bald_executable;
use bald_test_support_pe::pe::{P, export_rva, read_at_rva, stderr};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const TARGETS: &[(&str, u64)] = &[("x86_64-pc-windows-msvc", 0x140000000), ("i686-pc-windows-msvc", 0x400000)];

/// `a.c` and `b.c`, the global `g` (`value`) in `owner`'s.
fn sources(t: &P, triple: &str, flags: &[&str], owner: char, value: u32, both: bool) -> Vec<PathBuf> {
    ['a', 'b']
        .into_iter()
        .map(|unit| {
            let mut source =
                if unit == owner || both { format!("int g = {value};\n") } else { "extern int g;\n".into() };
            if unit == 'a' {
                source += "int *gp = &g;\nvoid entry(void) {}\n";
            }
            source += &format!("int {unit}_get(void) {{ return g + 1; }}\nint {unit}_pad[256] = {{1}};\n");
            t.cc_flags(triple, &format!("{unit}.c"), &source, flags)
        })
        .collect()
}

fn link(t: &P, objects: &[PathBuf], fresh: bool) -> Output {
    Command::new(bald_executable())
        .args(bald_test_support_incremental::SERIAL_STATS)
        .args(crate::support::CONSOLE)
        .args(["/export:gp,DATA", "/export:a_get", "/export:b_get"])
        .arg(format!("/out:{}", t.path(if fresh { "fresh.exe" } else { "app.exe" }).display()))
        .args(objects)
        .env("BALD_CACHE", if fresh { "0".into() } else { t.path("cache").into_os_string() })
        .output()
        .unwrap()
}

/// The value `gp` points at.
fn pointee(image: &Path, base: u64, narrow: bool) -> u32 {
    let width = if narrow { 4 } else { 8 };
    let mut pointer = [0u8; 8];
    pointer[..width].copy_from_slice(&read_at_rva(image, export_rva(image, "gp"), width));
    let at = u64::from_le_bytes(pointer) - base;
    u32::from_le_bytes(read_at_rva(image, at, 4).try_into().unwrap())
}

#[test]
fn a_global_only_its_patch_uses_moves_between_its_objects() {
    if P::with_tools_quiet().is_none() {
        return;
    }
    for &(triple, base) in TARGETS {
        for flags in [&["-O0"][..], &["-O0", "-fdata-sections"]] {
            let t = P::new();
            for (step, (owner, value)) in
                [('a', 10), ('a', 11), ('b', 11), ('b', 12), ('a', 13)].into_iter().enumerate()
            {
                let objects = sources(&t, triple, flags, owner, value, false);
                let live = link(&t, &objects, false);
                assert!(live.status.success(), "{}", stderr(&live));
                if step != 0 {
                    assert!(stderr(&live).contains("patch-link:"), "{triple} {flags:?} step {step}: {}", stderr(&live));
                }
                let fresh = link(&t, &objects, true);
                assert!(fresh.status.success(), "{}", stderr(&fresh));
                for image in ["app.exe", "fresh.exe"] {
                    assert_eq!(pointee(&t.path(image), base, triple.starts_with("i686")), value, "{triple} {image}");
                }
            }
            // Both objects defining it is the full link's error, patched or not.
            let objects = sources(&t, triple, flags, 'a', 14, true);
            for fresh in [true, false] {
                let output = link(&t, &objects, fresh);
                assert!(!output.status.success(), "{}", stderr(&output));
                assert!(stderr(&output).contains("duplicate"), "{}", stderr(&output));
            }
        }
    }
}
