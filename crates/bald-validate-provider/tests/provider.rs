#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

use bald_validate_elf::parse_pie;
use bald_validate_provider::read;
use object::elf;
use std::fs;
use std::path::Path;
use std::process::Command;

fn run(cwd: &Path, cmd: &mut Command) {
    let output = cmd.current_dir(cwd).output().unwrap();
    assert!(output.status.success(), "{cmd:?} {output:?}");
}

fn fixture(style: &str) -> Vec<u8> {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("provider.s"),
        r#"
.text
.globl old,newer
.type old,@function
.type newer,@function
old: ret
newer: ret
.symver old,work@OLD
.symver newer,work@@CURRENT
.data
.globl borrowed
.quad borrowed
.weak item
.type item,@object
item: .long 7
.size item,.-item
"#,
    )
    .unwrap();
    fs::write(dir.join("versions"), "OLD { global: work; }; CURRENT { global: work; item; local: *; } OLD;").unwrap();
    run(dir, Command::new("as").args(["--64", "-o", "p.o", "provider.s"]));
    run(
        dir,
        Command::new("ld").args([
            "-shared",
            "-soname",
            "libfixture.so",
            "--version-script=versions",
            &format!("--hash-style={style}"),
            "-o",
            "p.so",
            "p.o",
        ]),
    );
    fs::read(dir.join("p.so")).unwrap()
}

#[test]
fn explicit_and_default_versions_retain_their_wire_rows() {
    for style in ["sysv", "gnu", "both"] {
        let bytes = fixture(style);
        let library = read(&bytes).unwrap();
        assert_eq!(library.soname(), b"libfixture.so");
        assert_eq!(library.preemptible().len(), 0);
        assert!(library.lookup(b"borrowed", None).is_none());
        let current = library.lookup(b"work", None).unwrap();
        let old = library.lookup(b"work", Some(b"OLD")).unwrap();
        assert_eq!(current.version, Some(b"CURRENT".as_slice()));
        assert_eq!(current.row, library.lookup(b"work", Some(b"CURRENT")).unwrap().row);
        assert!(current.default && !old.default);
        assert_eq!(old.symbol.value + 1, current.symbol.value);
        let weak = library.lookup(b"item", None).unwrap();
        assert_eq!((weak.symbol.bind, weak.symbol.kind, weak.symbol.size), (elf::STB_WEAK, elf::STT_OBJECT, 4));
        assert!(library.lookup(b"item", Some(b"OLD")).is_none());
        let image = parse_pie(&bytes).unwrap();
        let table = image.sections.iter().find(|s| s.kind == elf::SHT_DYNSYM).unwrap();
        assert_eq!(table.size as usize / 24, library.exports().len() + 2);
        for export in library.exports() {
            let at = 24 * export.row + 8;
            assert_eq!(table.data[at..at + 8], export.symbol.value.to_le_bytes());
        }
        let mut hidden = bytes.clone();
        hidden[table.offset as usize + 24 * current.row + 5] = elf::STV_HIDDEN;
        let library = read(&hidden).unwrap();
        assert!(library.lookup(b"work", None).is_none());
        assert_eq!(library.lookup(b"work", Some(b"OLD")).unwrap().row, old.row);
    }
}

#[test]
fn inconsistent_lookup_tables_are_rejected() {
    let bytes = fixture("both");
    let image = parse_pie(&bytes).unwrap();
    let section = |kind| *image.sections.iter().find(|s| s.kind == kind).unwrap();
    let offset = |kind| section(kind).offset as usize;
    let dynamic = section(elf::SHT_DYNAMIC);
    let tag = |wanted: u32| {
        dynamic.offset as usize
            + 8
            + 16 * dynamic
                .data
                .as_chunks::<16>()
                .0
                .iter()
                .position(|row| row[..8] == u64::from(wanted).to_le_bytes())
                .unwrap()
    };
    let library = read(&bytes).unwrap();
    let old = library.lookup(b"work", Some(b"OLD")).unwrap().row;
    let gnu = section(elf::SHT_GNU_HASH);
    for (at, mask) in [
        (tag(elf::DT_SONAME), 1),
        (tag(elf::DT_VERDEFNUM), 1),
        (tag(elf::DT_STRTAB), 1),
        (offset(elf::SHT_HASH) + 4, 1),                    // SysV chain count
        ((gnu.offset + gnu.size) as usize - 4, 2),         // GNU chain fingerprint
        (offset(elf::SHT_GNU_VERDEF) + 8, 1),              // base name hash
        (offset(elf::SHT_GNU_VERDEF) + 16, 1),             // invalid next record
        (offset(elf::SHT_GNU_VERSYM) + 2 * old, 0x40),     // undefined version
        (offset(elf::SHT_GNU_VERSYM) + 2 * old + 1, 0x80), // two defaults
    ] {
        let mut bad = bytes.clone();
        bad[at] ^= mask;
        assert!(read(&bad).is_err(), "mutation at {at:#x}");
    }
    for end in [0, 63, 64, bytes.len() - 1] {
        assert!(read(&bytes[..end]).is_err());
    }
}

#[test]
fn system_providers_support_versioned_crt_and_eh_imports() {
    // The pinned Linux distribution provides these x86-64 ABI libraries.
    // Other build hosts may place the DSOs elsewhere or omit libstdc++.
    let system = Path::new("/lib/x86_64-linux-gnu");
    for (file, name, version, kind) in [
        ("libc.so.6", "__errno_location", "GLIBC_2.2.5", elf::STT_FUNC),
        ("libgcc_s.so.1", "_Unwind_Resume", "GCC_3.0", elf::STT_FUNC),
        ("ld-linux-x86-64.so.2", "__tls_get_addr", "GLIBC_2.3", elf::STT_FUNC),
        ("libstdc++.so.6", "__gxx_personality_v0", "CXXABI_1.3", elf::STT_FUNC),
    ] {
        let path = system.join(file);
        if !path.exists() {
            continue;
        }
        let bytes = fs::read(path).unwrap();
        let lib = read(&bytes).unwrap();
        assert_eq!(lib.soname(), file.as_bytes());
        let export = lib.lookup(name.as_bytes(), None).unwrap();
        assert_eq!(export.version, Some(version.as_bytes()));
        assert_eq!(export.symbol.kind, kind);
        if file == "libc.so.6" {
            let legacy = lib.lookup(b"memcpy", Some(b"GLIBC_2.2.5")).unwrap();
            let current = lib.lookup(b"memcpy", None).unwrap();
            assert_ne!(legacy.row, current.row);
            assert_eq!(current.version, Some(b"GLIBC_2.14".as_slice()));
            assert_eq!(current.symbol.kind, elf::STT_GNU_IFUNC);
            assert_eq!(lib.lookup(b"errno", None).unwrap().symbol.kind, elf::STT_TLS);
        }
    }
}

#[test]
fn base_record_does_not_reserve_a_public_version_name() {
    let mut bytes = fixture("both");
    let image = parse_pie(&bytes).unwrap();
    let defs = image.sections.iter().find(|s| s.kind == elf::SHT_GNU_VERDEF).unwrap();
    let base = defs.offset as usize;
    let old = base + 28;
    let current = old + 28;
    // Copy both the first Verdaux string offset and its matching hash.
    for at in [8, 20] {
        bytes.copy_within(base + at..base + at + 4, old + at);
    }
    let library = read(&bytes).unwrap();
    assert!(library.lookup(b"work", Some(b"libfixture.so")).is_some());
    for at in [8, 20] {
        bytes.copy_within(base + at..base + at + 4, current + at);
    }
    assert!(read(&bytes).is_err());
}
