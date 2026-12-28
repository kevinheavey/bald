//! Small, tool-independent COFF reproducers. Compare loader-visible fields
//! with the pinned LLD; these fixtures require no cross compiler or Wine.
use bald_test_support_lld::{Flavor, reference_lld};
use std::path::{Path, PathBuf};
use std::process::Command;

fn put32(bytes: &mut [u8], at: usize, value: u32) {
    bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
}
fn get32(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}
fn get16(bytes: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(bytes[at..at + 2].try_into().unwrap())
}
struct Symbol<'a>(&'a str, u32, i16, u8, Vec<u8>);
struct Section<'a>(&'a str, Vec<u8>, u32, Vec<(u32, u32, u16)>);
fn symbol(name: &str, value: u32, section: i16) -> Symbol<'_> {
    Symbol(name, value, section, 2, Vec::new())
}
fn object(path: &Path, machine: u16, sections: &[Section<'_>], symbols: &[Symbol<'_>]) {
    let mut bytes = vec![0; 20 + sections.len() * 40];
    bytes[..2].copy_from_slice(&machine.to_le_bytes());
    bytes[2..4].copy_from_slice(&(sections.len() as u16).to_le_bytes());
    let mut strings = vec![0; 4];
    for (index, Section(name, data, chars, relocations)) in sections.iter().enumerate() {
        let header = 20 + index * 40;
        // A name longer than eight bytes is `/offset` into the string table.
        let field = if name.len() <= 8 {
            name.to_string()
        } else {
            let field = format!("/{}", strings.len());
            strings.extend_from_slice(name.as_bytes());
            strings.push(0);
            field
        };
        bytes[header..header + field.len()].copy_from_slice(field.as_bytes());
        put32(&mut bytes, header + 16, data.len() as u32);
        let raw = bytes.len() as u32;
        put32(&mut bytes, header + 20, raw);
        bytes.extend_from_slice(data);
        let reloc = bytes.len() as u32;
        put32(&mut bytes, header + 24, reloc);
        bytes[header + 32..header + 34].copy_from_slice(&(relocations.len() as u16).to_le_bytes());
        put32(&mut bytes, header + 36, *chars);
        for (offset, symbol, kind) in relocations {
            bytes.extend_from_slice(&offset.to_le_bytes());
            bytes.extend_from_slice(&symbol.to_le_bytes());
            bytes.extend_from_slice(&kind.to_le_bytes());
        }
    }
    let table = bytes.len();
    put32(&mut bytes, 8, table as u32);
    for Symbol(name, value, section, class, auxiliary) in symbols {
        let mut record = [0; 18];
        if name.len() <= 8 {
            record[..name.len()].copy_from_slice(name.as_bytes());
        } else {
            put32(&mut record, 4, strings.len() as u32);
            strings.extend_from_slice(name.as_bytes());
            strings.push(0);
        }
        put32(&mut record, 8, *value);
        record[12..14].copy_from_slice(&section.to_le_bytes());
        record[16] = *class;
        record[17] = (auxiliary.len() / 18) as u8;
        bytes.extend_from_slice(&record);
        bytes.extend_from_slice(auxiliary);
    }
    let count = (bytes.len() - table) / 18;
    put32(&mut bytes, 12, count as u32);
    let size = strings.len() as u32;
    put32(&mut strings, 0, size);
    bytes.extend_from_slice(&strings);
    std::fs::write(path, bytes).unwrap();
}
fn link(dir: &Path, inputs: &[&Path], flags: &[&str], lld: bool) -> Vec<u8> {
    let out = dir.join(if lld { "reference.exe" } else { "bald.exe" });
    let mut command = if lld { reference_lld(Flavor::LldLink) } else { Command::new(env!("CARGO_BIN_EXE_bald-pe")) };
    let flags = if let ["--flavor", flavor, rest @ ..] = flags {
        command.args(["--flavor", *flavor]);
        rest
    } else {
        flags
    };
    command
        .args(["/entry:entry", "/subsystem:console", "/nodefaultlib", "/opt:noref", "/safeseh:no"])
        .arg(format!("/out:{}", out.display()))
        .args(flags)
        .args(inputs);
    let output = command.output().unwrap();
    assert!(output.status.success(), "{command:?}: {}", String::from_utf8_lossy(&output.stderr));
    std::fs::read(out).unwrap()
}
fn section<'a>(image: &'a [u8], name: &[u8]) -> (u32, &'a [u8]) {
    let pe = get32(image, 60) as usize;
    let headers = pe + 24 + get16(image, pe + 20) as usize;
    for index in 0..get16(image, pe + 6) as usize {
        let at = headers + index * 40;
        let mut header_name = &image[at..at + 8];
        if header_name[0] == b'/' {
            // A long name, in the string table after the symbol table.
            let digits = header_name[1..].iter().take_while(|c| c.is_ascii_digit()).count();
            let offset: usize = std::str::from_utf8(&header_name[1..1 + digits]).unwrap().parse().unwrap();
            let strings = get32(image, pe + 12) as usize + get32(image, pe + 16) as usize * 18;
            let long = &image[strings + offset..];
            header_name = &long[..long.iter().position(|&c| c == 0).unwrap()];
        }
        if header_name.starts_with(name) {
            let start = get32(image, at + 20) as usize;
            let len = get32(image, at + 8) as usize;
            return (get32(image, at + 12), &image[start..start + len]);
        }
    }
    panic!("missing section {name:?}")
}
fn entry(dir: &Path) -> PathBuf {
    let path = dir.join("entry.obj");
    object(&path, 0x8664, &[Section(".text", vec![0xc3], 0x60000020, vec![])], &[symbol("entry", 0, 1)]);
    path
}

#[test]
fn i386_local_imports_of_load_config_symbols() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("imports.obj");
    let names = [
        "__imp____guard_flags",
        "__imp____guard_fids_count",
        "__imp____enclave_config",
        "__imp____safe_se_handler_table",
    ];
    let mut symbols = vec![symbol("_entry", 0, 1)];
    symbols.extend(names.iter().map(|name| symbol(name, 0, 0)));
    // IMAGE_REL_I386_DIR32 references to the local import slots.
    let relocations = (0..names.len() as u32).map(|i| (4 * i, i + 1, 6)).collect();
    object(&path, 0x14c, &[Section(".text", vec![0; 4 * names.len()], 0x60000020, relocations)], &symbols);
    let image = link(dir.path(), &[&path], &["/fixed"], false);
    let (rva, slots) = section(&image, b".rdata");
    let (_, text) = section(&image, b".text");
    let base = get32(&image, get32(&image, 60) as usize + 24 + 28);
    for (i, name) in names.iter().enumerate() {
        let at = (get32(text, 4 * i) - base - rva) as usize;
        assert_eq!(get32(slots, at), 0, "{name}");
    }
}

#[test]
fn strong_definitions_override_references_to_external_absolute_symbols() {
    let dir = tempfile::tempdir().unwrap();
    let main = entry(dir.path());
    let absolute = dir.path().join("absolute.obj");
    object(
        &absolute,
        0x8664,
        &[Section(".rdata", vec![0; 8], 0x40000040, vec![(0, 0, 1)])],
        &[symbol("value", 42, -1)],
    );
    let strong = dir.path().join("strong.obj");
    object(&strong, 0x8664, &[Section(".data", vec![0; 4], 0xc0000040, vec![])], &[symbol("value", 0, 1)]);
    for inputs in [[main.as_path(), &absolute, &strong], [main.as_path(), &strong, &absolute]] {
        let image = link(dir.path(), &inputs, &["--flavor", "lld-link"], false);
        let reference = link(dir.path(), &inputs, &[], true);
        assert_eq!(section(&image, b".rdata").1, section(&reference, b".rdata").1);
    }
}

#[test]
fn weak_auxiliary_indices_can_resolve_object_local_comdat_definitions() {
    let dir = tempfile::tempdir().unwrap();
    let main = entry(dir.path());
    let path = dir.path().join("weak.obj");
    let mut weak_aux = vec![0; 18];
    put32(&mut weak_aux, 0, 4);
    put32(&mut weak_aux, 4, 3);
    let mut section_aux = vec![0; 18];
    section_aux[14] = 2;
    object(
        &path,
        0x8664,
        &[Section(".data", vec![0; 8], 0xc0000040, vec![(0, 0, 1)]), Section(".text", vec![0xc3], 0x60001020, vec![])],
        &[Symbol("weak", 0, 0, 105, weak_aux), Symbol(".text", 0, 2, 3, section_aux), Symbol("local", 0, 2, 3, vec![])],
    );
    for flags in [&["/opt:ref"][..], &["/opt:noref"][..], &["/opt:ref,icf"][..]] {
        let image = link(dir.path(), &[&main, &path], flags, false);
        let reference = link(dir.path(), &[&main, &path], flags, true);
        assert_eq!(section(&image, b".data").1, section(&reference, b".data").1);
    }
}

#[test]
fn section_relocations_accept_absolute_and_image_base_symbols() {
    for (machine, kind, instruction, name) in [
        (0x8664, 10, vec![0xc3], "entry"),
        (0xaa64, 13, 0xd65f03c0u32.to_le_bytes().to_vec(), "entry"),
        (0x14c, 10, vec![0xc3], "_entry"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("section.obj");
        object(
            &path,
            machine,
            &[
                Section(".text", instruction, 0x60000020, vec![]),
                Section(".data", vec![0; 4], 0xc0000040, vec![(0, 1, kind), (2, 2, kind)]),
            ],
            &[
                symbol(name, 0, 1),
                symbol("absolute", 42, -1),
                symbol(if machine == 0x14c { "___ImageBase" } else { "__ImageBase" }, 0, 0),
            ],
        );
        let image = link(dir.path(), &[&path], &[], false);
        let reference = link(dir.path(), &[&path], &[], true);
        assert_eq!(section(&image, b".data").1, section(&reference, b".data").1);
    }
}

/// With DWARF, the debug sections are written after `.reloc` is placed and
/// numbered. Their SECTION sentinel already counts `.reloc` and must not be
/// adjusted for it again, nor a loaded section's that references DWARF and
/// is written twice.
#[test]
fn section_sentinels_written_after_base_relocations_count_them_once() {
    for (machine, kind, instruction, addr64, rva) in
        [(0x8664, 10, vec![0xc3], 1, 3), (0xaa64, 13, 0xd65f03c0u32.to_le_bytes().to_vec(), 14, 2)]
    {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("dwarf.obj");
        object(
            &path,
            machine,
            &[
                Section(".text", instruction, 0x60000020, vec![]),
                // A base relocation, so the image has `.reloc`.
                Section(".data", vec![0; 16], 0xc0000040, vec![(0, 0, addr64), (8, 1, kind), (12, 2, rva)]),
                Section(".debug_info", vec![0; 6], 0x42000040, vec![(4, 1, kind)]),
            ],
            &[symbol("entry", 0, 1), symbol("__ImageBase", 0, 0), Symbol("dbgv", 0, 3, 3, Vec::new())],
        );
        let flags = ["/debug:dwarf", "/incremental:no"];
        let image = link(dir.path(), &[&path], &flags, false);
        let reference = link(dir.path(), &[&path], &flags, true);
        for (name, at) in [(&b".data"[..], 8), (b".debug_info", 4)] {
            let (actual, expected) = (section(&image, name).1, section(&reference, name).1);
            assert_eq!(get16(actual, at), get16(expected, at), "{machine:#x} {}", name.escape_ascii());
        }
    }
}

#[test]
fn arm64_branches_to_explicit_absolutes_reserve_a_thunk_in_small_images() {
    let dir = tempfile::tempdir().unwrap();
    for (class, external) in [(3, false), (2, false), (2, true)] {
        let path = dir.path().join("branch.obj");
        let absolute = dir.path().join("absolute.obj");
        object(
            &path,
            0xaa64,
            &[Section(".text", 0x94000000u32.to_le_bytes().to_vec(), 0x60000020, vec![(0, 1, 3)])],
            &[symbol("entry", 0, 1), Symbol("absolute", 0, if external { 0 } else { -1 }, class, vec![])],
        );
        object(&absolute, 0xaa64, &[], &[symbol("absolute", 0, -1)]);
        let image = link(dir.path(), &[&path, &absolute], &[], false);
        let (_, text) = section(&image, b".text");
        // The branch reaches a MOVZ/MOVK/BR island that jumps to address zero.
        let at = ((get32(text, 0) & 0x03ffffff) * 4) as usize;
        assert_eq!(get32(text, at), 0xd2800010);
        assert_eq!(get32(text, at + 4), 0xf2a00010);
        assert_eq!(get32(text, at + 8), 0xd61f0200);
    }
}

#[test]
fn icf_uses_the_prevailing_section_definition_of_an_absolute_external() {
    let dir = tempfile::tempdir().unwrap();
    let main = entry(dir.path());
    let mut paths = Vec::new();
    for (function, target) in [("first", "a"), ("second", "b")] {
        let path = dir.path().join(format!("{function}.obj"));
        let mut auxiliary = vec![0; 18];
        auxiliary[14] = 2;
        object(
            &path,
            0x8664,
            &[Section(".text", vec![0; 8], 0x60001020, vec![(0, 3, 1)])],
            &[Symbol(".text", 0, 1, 3, auxiliary), symbol(function, 0, 1), symbol(target, 42, -1)],
        );
        paths.push(path);
    }
    let definitions = dir.path().join("definitions.obj");
    object(
        &definitions,
        0x8664,
        &[Section(".data", vec![0; 8], 0xc0000040, vec![])],
        &[symbol("a", 0, 1), symbol("b", 4, 1)],
    );
    for flags in [&["/opt:noref,icf"][..], &["/opt:ref,icf", "/include:first", "/include:second"][..]] {
        let inputs = [&main as &Path, &paths[0], &paths[1], &definitions];
        let mut lld_flags = vec!["--flavor", "lld-link"];
        lld_flags.extend_from_slice(flags);
        let image = link(dir.path(), &inputs, &lld_flags, false);
        let reference = link(dir.path(), &inputs, flags, true);
        assert_eq!(section(&image, b".text").1, section(&reference, b".text").1);
    }
}

#[test]
fn weak_local_relinks_follow_the_auxiliary_symbol_coordinates() {
    let dir = tempfile::tempdir().unwrap();
    let main = entry(dir.path());
    let path = dir.path().join("weak.obj");
    for offset in [0u32, 16, 0] {
        let mut auxiliary = vec![0; 18];
        put32(&mut auxiliary, 0, 2);
        put32(&mut auxiliary, 4, 3);
        let mut code = vec![0x90; offset as usize];
        code.extend_from_slice(&[0xb8, 7, 0, 0, 0, 0xc3]);
        object(
            &path,
            0x8664,
            &[Section(".data", vec![0; 8], 0xc0000040, vec![(0, 0, 1)]), Section(".text", code, 0x60000020, vec![])],
            &[Symbol("weak", 0, 0, 105, auxiliary), Symbol("local", offset, 2, 3, vec![])],
        );
        let image = link(dir.path(), &[&main, &path], &["/incremental"], false);
        let pointer = u64::from_le_bytes(section(&image, b".data").1[..8].try_into().unwrap());
        let (rva, text) = section(&image, b".text");
        let target = (pointer - 0x140000000 - u64::from(rva)) as usize;
        assert_eq!(&text[target..target + 6], &[0xb8, 7, 0, 0, 0, 0xc3]);
    }
}

/// Planning reserves a thunk for a branch it cannot prove reaches: a target
/// in another output section, or one whose address is not yet known (here,
/// an `/alternatename`). The island follows the caller's section, beyond a
/// TBZ's 32 KiB at the start of a larger one, so a branch that reaches its
/// target must go there directly, as lld-link's does.
#[test]
fn arm64_branches_in_reach_go_direct_even_when_a_thunk_is_reserved() {
    const RET: u32 = 0xd65f03c0;
    const TBZ: u32 = 0x3600_0000; // tbz w0, #0, .
    let mut caller = TBZ.to_le_bytes().to_vec();
    caller.resize(4 + 0x8000, 0);
    caller.extend_from_slice(&RET.to_le_bytes());
    for (caller_section, target, flags) in
        [(".code2", "entry", &[][..]), (".text$b", "aliasf", &["/alternatename:aliasf=entry"][..])]
    {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("branch.obj");
        let mut symbols = vec![symbol("entry", 0, 1)];
        if target != "entry" {
            symbols.push(symbol(target, 0, 0));
        }
        object(
            &path,
            0xaa64,
            &[
                Section(".text", RET.to_le_bytes().to_vec(), 0x60000020, vec![]),
                // IMAGE_REL_ARM64_BRANCH14.
                Section(caller_section, caller.clone(), 0x60000020, vec![(0, symbols.len() as u32 - 1, 0x10)]),
            ],
            &symbols,
        );
        let image = link(dir.path(), &[&path], flags, false);
        let reference = link(dir.path(), &[&path], flags, true);
        let name = &caller_section.as_bytes()[..5];
        let tbz = |image: &[u8]| {
            let (rva, bytes) = section(image, name);
            let at = bytes.windows(4).position(|word| get32(word, 0) & 0xff00_001f == TBZ).unwrap();
            (rva + at as u32, get32(bytes, at))
        };
        let ((site, word), (reference_site, reference_word)) = (tbz(&image), tbz(&reference));
        let (entry, reference_entry) = (section(&image, b".text").0, section(&reference, b".text").0);
        // Both branch back to `entry` itself.
        let back = |site: u32, entry: u32| TBZ | ((((entry as i64 - site as i64) >> 2) as u32 & 0x3fff) << 5);
        assert_eq!(reference_word, back(reference_site, reference_entry), "{caller_section}");
        assert_eq!(word, back(site, entry), "{caller_section}");
    }
}

#[test]
fn arm64_overridden_absolutes_do_not_reserve_unused_islands() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("branch.obj");
    object(
        &path,
        0xaa64,
        &[Section(".text", 0x94000000u32.to_le_bytes().to_vec(), 0x60000020, vec![(0, 1, 3)])],
        &[symbol("entry", 0, 1), symbol("target", 0, -1)],
    );
    let strong = dir.path().join("strong.obj");
    object(
        &strong,
        0xaa64,
        &[Section(".text", 0xd65f03c0u32.to_le_bytes().to_vec(), 0x60000020, vec![])],
        &[symbol("target", 0, 1)],
    );
    let image = link(dir.path(), &[&path, &strong], &["--flavor", "lld-link"], false);
    let reference = link(dir.path(), &[&path, &strong], &[], true);
    let actual = section(&image, b".text").1;
    let expected = section(&reference, b".text").1;
    assert_eq!(actual.len(), expected.len());
    assert_eq!(get32(actual, 0), get32(expected, 0));
    assert_eq!(&actual[actual.len() - 4..], &expected[expected.len() - 4..]);
}

/// An undefined section-class symbol declares an empty section of its name
/// (lld-link; link.exe 14.44 fails such links with LNK1000 when no input
/// section has the exact name). A reference to it keeps nothing else live:
/// under /OPT:REF, link.exe and lld-link both collect the COMDAT `.group$a`
/// and `.group$z` contributions and keep the plain `.group$a`, which the
/// reference addresses.
#[test]
fn section_class_references_keep_no_contributions_live() {
    let dir = tempfile::tempdir().unwrap();
    let main = entry(dir.path());
    let refs = |name: &str| {
        let path = dir.path().join(format!("refs-{}.obj", &name[7..]));
        object(
            &path,
            0x8664,
            &[Section(".rdata", vec![0; 4], 0x40000040, vec![(0, 0, 3)])],
            &[Symbol(name, 0x40000040, 0, 104, vec![])],
        );
        path
    };
    let member = |name: &str, key: &str, marker: u8, comdat: bool| {
        let path = dir.path().join(format!("{marker}.obj"));
        let mut aux = vec![0; 18];
        aux[14] = 2; // IMAGE_COMDAT_SELECT_ANY
        let (characteristics, aux) = if comdat { (0x40101040, aux) } else { (0x40100040, Vec::new()) };
        object(
            &path,
            0x8664,
            &[Section(name, vec![marker], characteristics, vec![])],
            &[Symbol(name, 0, 1, 3, aux), symbol(key, 0, 1)],
        );
        path
    };
    let comdats = [
        member(".group$z", "last", 3, true),
        member(".group$a", "first", 1, true),
        member(".group$a", "first", 2, true),
        member(".unused", "unused", 4, true),
    ];
    // Without GC the declaration sorts between the groups as an empty,
    // four-byte-aligned contribution, and the reference addresses it.
    let declared = refs(".group$x");
    let mut inputs = vec![main.as_path(), declared.as_path()];
    inputs.extend(comdats.iter().map(PathBuf::as_path));
    let image = link(dir.path(), &inputs, &["/incremental:no"], false);
    let reference = link(dir.path(), &inputs, &["/incremental:no"], true);
    for name in [b".rdata".as_slice(), b".group", b".unused"] {
        assert_eq!(section(&image, name), section(&reference, name), "{}", String::from_utf8_lossy(name));
    }
    assert_eq!(section(&image, b".group").1, [1, 0, 0, 0, 3]);
    let plain = member(".group$a", "plain", 5, false);
    let declared = refs(".group$a");
    let mut inputs = vec![main.as_path(), declared.as_path(), plain.as_path()];
    inputs.extend(comdats.iter().map(PathBuf::as_path));
    // Large symbol tables use the precomputed parallel GC graph.
    let large = dir.path().join("locals.obj");
    let locals: Vec<_> = (0..16384).map(|_| Symbol("local", 0, -1, 3, Vec::new())).collect();
    object(&large, 0x8664, &[], &locals);
    let flags = ["/opt:ref,noicf", "/incremental:no"];
    let reference = link(dir.path(), &inputs, &flags, true);
    // Where native link.exe runs, it must agree (the Windows runners). Git
    // for Windows' coreutils also ship a link.exe: check the banner.
    let msvc = Command::new("link.exe")
        .output()
        .is_ok_and(|output| String::from_utf8_lossy(&output.stdout).contains("Microsoft (R) Incremental Linker"));
    let native = dir.path().join("native.exe");
    if msvc {
        let output = Command::new("link.exe")
            .args(["/nologo", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/safeseh:no"])
            .arg(format!("/out:{}", native.display()))
            .args(flags)
            .args(&inputs)
            .output()
            .unwrap();
        assert!(output.status.success(), "link.exe: {}", String::from_utf8_lossy(&output.stdout));
        let native = std::fs::read(&native).unwrap();
        assert_eq!(section(&native, b".group"), section(&reference, b".group"));
        assert_eq!(get32(section(&native, b".rdata").1, 0), section(&native, b".group").0);
    }
    for threads in ["--threads=1", "--threads=4"] {
        if threads == "--threads=4" {
            inputs.push(&large);
        }
        let image = link(dir.path(), &inputs, &[flags[0], flags[1], threads], false);
        let (group_rva, group) = section(&image, b".group");
        assert_eq!(group, [5]);
        assert_eq!(get32(section(&image, b".rdata").1, 0), group_rva);
        assert_eq!(section(&image, b".group"), section(&reference, b".group"));
        assert!(!image.windows(8).any(|name| name == b".unused\0"));
    }
}

#[test]
fn low_address_x64_executable_uses_a_representable_default_base() {
    let dir = tempfile::tempdir().unwrap();
    let main = entry(dir.path());
    let refs = dir.path().join("pointer.obj");
    object(&refs, 0x8664, &[Section(".data", vec![0; 4], 0xc0000040, vec![(0, 0, 2)])], &[symbol("entry", 0, 0)]);
    for (extra, base) in [("/fixed", 0x400000), ("/base:0x10000000", 0x10000000)] {
        let image = link(dir.path(), &[&main, &refs], &["/largeaddressaware:no", "/incremental:no", extra], false);
        let pe = get32(&image, 60) as usize;
        let base_offset = pe + 24 + 24;
        assert_eq!(u64::from_le_bytes(image[base_offset..base_offset + 8].try_into().unwrap()), base);
        assert_eq!(base + u64::from(section(&image, b".text").0), u64::from(get32(section(&image, b".data").1, 0)));
    }
}

#[test]
fn native_weak_search_defaults_follow_input_order_across_relinks() {
    let dir = tempfile::tempdir().unwrap();
    let main = entry(dir.path());
    let reference = dir.path().join("reference.obj");
    object(&reference, 0x8664, &[Section(".data", vec![0; 4], 0xc0000040, vec![(0, 0, 2)])], &[symbol("weak", 0, 0)]);
    let weak = |name: &str, value, search| {
        let path = dir.path().join(format!("{name}.obj"));
        let mut aux = vec![0; 18];
        put32(&mut aux, 4, search); // Fallback is the first symbol.
        object(&path, 0x8664, &[], &[symbol(name, value, -1), Symbol("weak", 0, 0, 105, aux)]);
        path
    };
    for mode in ["/incremental:no", "/incremental"] {
        for (left, right, expected) in [(1, 2, 17), (2, 1, 17), (4, 2, 17), (4, 3, 34), (3, 1, 17)] {
            let a = weak("a", 17, left);
            let b = weak("b", 34, right);
            let image = link(dir.path(), &[&main, &reference, &a, &b], &[mode], false);
            assert_eq!(get32(section(&image, b".data").1, 0), expected, "{mode} {left} {right}");
        }
    }
}

#[test]
fn native_absolute_conflicts_follow_link_order_and_preserve_absolute_relocations() {
    let dir = tempfile::tempdir().unwrap();
    let main = entry(dir.path());
    let absolute = dir.path().join("absolute.obj");
    let common = dir.path().join("common.obj");
    let regular = dir.path().join("regular.obj");
    let user = dir.path().join("user.obj");
    object(&absolute, 0x8664, &[], &[symbol("value", 0x1234, -1)]);
    object(&common, 0x8664, &[], &[symbol("value", 321, 0)]);
    object(&regular, 0x8664, &[Section(".data", vec![0; 4], 0xc0000040, vec![])], &[symbol("value", 0, 1)]);
    object(&user, 0x8664, &[Section(".rdata", vec![0; 8], 0x40000040, vec![(0, 0, 1)])], &[symbol("value", 0, 0)]);
    for incremental in ["/incremental:no", "/incremental"] {
        for (first, second) in [(&common, &absolute), (&regular, &absolute), (&absolute, &regular)] {
            let image = link(dir.path(), &[&main, &absolute, &common, &user], &[incremental], false);
            assert_eq!(u64::from_le_bytes(section(&image, b".rdata").1[..8].try_into().unwrap()), 0x1234);
            let output = Command::new(env!("CARGO_BIN_EXE_bald-pe"))
                .current_dir(dir.path())
                .args([
                    "/entry:entry",
                    "/subsystem:console",
                    "/nodefaultlib",
                    "/opt:noref",
                    "/safeseh:no",
                    "/out:bald.exe",
                    incremental,
                ])
                .args([&main, first, second, &user])
                .output()
                .unwrap();
            assert!(!output.status.success());
            let diagnostic = String::from_utf8_lossy(&output.stderr);
            assert!(diagnostic.contains("duplicate symbol `value`"), "{diagnostic}");
        }
    }
}

#[test]
fn gnu_pe_reports_the_first_spelling_rejected_by_the_selected_emulation() {
    let dir = tempfile::tempdir().unwrap();
    let obj = dir.path().join("entry.obj");
    let image = dir.path().join("out.exe");
    for (machine, emulation, entry, valid, first, later) in [
        (0x14c, "i386pe", "_entry", "--large-address-aware", "--disable-high-entropy-va", "--high-entropy-va"),
        (0x14c, "i386pe", "_entry", "--large-address-aware", "--high-entropy-va", "--no-high-entropy-va"),
        (0x14c, "i386pe", "_entry", "--large-address-aware", "-disable-high-ent", "--disable-high-entropy-va"),
        (0x8664, "i386pep", "entry", "--high-entropy-va", "--disable-large-address-aware", "--large-address-aware"),
        (0x8664, "i386pep", "entry", "--high-entropy-va", "--large-address-aware", "--disable-large-address-aware"),
    ] {
        object(&obj, machine, &[Section(".text", vec![0xc3], 0x60000020, vec![])], &[symbol(entry, 0, 1)]);
        // The first -o consumes an option-looking operand. Only a switch in option position can be rejected.
        let output = Command::new(env!("CARGO_BIN_EXE_bald-pe"))
            .current_dir(dir.path())
            .args(["--no-fork", "-e", entry, "-o", later, "-o"])
            .arg(&image)
            .arg(&obj)
            .args([valid, first, later, "-m", emulation])
            .output()
            .unwrap();
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && !image.exists(), "{diagnostic}");
        assert!(
            diagnostic.lines().any(|line| line.ends_with(&format!("unrecognized option: {first}"))),
            "{diagnostic}"
        );
    }
}

#[test]
fn mingw_relocation_and_aslr_requests_are_resolved_independently() {
    let dir = tempfile::tempdir().unwrap();
    let obj = dir.path().join("pointer.obj");
    let out = dir.path().join("linked.exe");
    for (machine, emulation, entry, width, relocation, directories) in
        [(0x14c, "i386pe", "_entry", 4, 6, 96), (0x8664, "i386pep", "entry", 8, 1, 112)]
    {
        object(
            &obj,
            machine,
            &[
                Section(".text", vec![0xc3], 0x60000020, vec![]),
                Section(".data", vec![0; width], 0xc0000040, vec![(0, 0, relocation)]),
            ],
            &[symbol(entry, 0, 1)],
        );
        for (flags, relocations, aslr) in [
            (&["--disable-reloc-section", "--enable-reloc-section"][..], true, true),
            (&["--disable-reloc-section", "--dynamicbase"], false, false),
            (&["--dynamicbase", "--disable-reloc-section"], false, false),
            (&["--disable-reloc-section", "--disable-dynamicbase", "--enable-reloc-section"], true, false),
            (&["--disable-dynamicbase", "--enable-reloc-section", "--dynamicbase"], true, true),
        ] {
            let mut bald = Command::new(env!("CARGO_BIN_EXE_bald-pe"));
            bald.args(["-flavor", "ld.lld", "--no-fork"]);
            for mut command in [bald, reference_lld(Flavor::LdLld)] {
                let result = command
                    .args(["-m", emulation, "-e", entry, "--subsystem", "console"])
                    .args(flags)
                    .arg(&obj)
                    .arg("-o")
                    .arg(&out)
                    .output()
                    .unwrap();
                assert!(result.status.success(), "{command:?}: {}", String::from_utf8_lossy(&result.stderr));
                let image = std::fs::read(&out).unwrap();
                std::fs::remove_file(&out).unwrap();
                let pe = get32(&image, 0x3c) as usize;
                let optional = pe + 24;
                let base_reloc = optional + directories + 5 * 8;
                assert_eq!(get16(&image, pe + 22) & 1 == 0, relocations, "{command:?}");
                assert_eq!(get16(&image, optional + 70) & 0x40 != 0, aslr, "{command:?}");
                assert_eq!(get32(&image, base_reloc) != 0, relocations, "{command:?}");
                assert_eq!(get32(&image, base_reloc + 4) != 0, relocations, "{command:?}");
            }
        }
    }
}

/// A bare reference to DLL data auto-imports through an `__imp_` slot that
/// is already defined, as GNU ld does: here by `-lvb` for an earlier
/// `dllimport` reference. Another import library's provider of the slot,
/// later in the scan, must not be loaded as well, which defined the slot
/// twice.
#[test]
fn auto_imports_use_an_already_defined_import_slot() {
    let dir = tempfile::tempdir().unwrap();
    let gnu = |args: &[&str]| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_bald-pe"));
        command.current_dir(dir.path()).args(["-m", "i386pep"]).args(args);
        let output = command.output().unwrap();
        assert!(output.status.success(), "{command:?}: {}", String::from_utf8_lossy(&output.stderr));
    };
    for name in ["va", "vb"] {
        object(
            &dir.path().join(format!("{name}.obj")),
            0x8664,
            &[Section(".data", vec![0; 4], 0xc0000040, vec![])],
            &[symbol("var", 0, 1)],
        );
        let (input, dll, implib) = (format!("{name}.obj"), format!("{name}.dll"), format!("lib{name}.a"));
        gnu(&["--shared", "-e", "0", &input, "-o", &dll, "--out-implib", &implib]);
    }
    // entry: movq __imp_var(%rip), %rax; ret. The relocator is the MinGW
    // runtime's, which auto-import requires.
    object(
        &dir.path().join("o1.obj"),
        0x8664,
        &[Section(".text", vec![0x48, 0x8b, 0x05, 0, 0, 0, 0, 0xc3, 0xc3], 0x60000020, vec![(3, 2, 4)])],
        &[symbol("entry", 0, 1), symbol("_pei386_runtime_relocator", 8, 1), symbol("__imp_var", 0, 0)],
    );
    // g2: movl var(%rip), %eax; ret.
    object(
        &dir.path().join("o2.obj"),
        0x8664,
        &[Section(".text", vec![0x8b, 0x05, 0, 0, 0, 0, 0xc3], 0x60000020, vec![(2, 1, 4)])],
        &[symbol("g2", 0, 1), symbol("var", 0, 0)],
    );
    gnu(&["-e", "entry", "-u", "g2", "o1.obj", "-L.", "-lvb", "o2.obj", "-lva", "-o", "out.exe"]);
    let image = std::fs::read(dir.path().join("out.exe")).unwrap();
    let has = |name: &[u8]| image.windows(name.len()).any(|window| window == name);
    assert!(has(b"vb.dll") && !has(b"va.dll"));
    // A `--whole-archive` import library's member defines the slot already;
    // the lazy scan of the same archive must not load that member again.
    gnu(&["-e", "entry", "-u", "g2", "o1.obj", "o2.obj", "-L.", "--whole-archive", "-lva", "--no-whole-archive"]);
}

/// GNU import libraries bald writes can be `--whole-archive`d together, as
/// GNU ld's can: their members define no external name in common.
#[test]
fn gnu_import_libraries_link_together_whole() {
    let dir = tempfile::tempdir().unwrap();
    let gnu = |args: &[&str]| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_bald-pe"));
        command.current_dir(dir.path()).args(["-m", "i386pep"]).args(args);
        let output = command.output().unwrap();
        assert!(output.status.success(), "{command:?}: {}", String::from_utf8_lossy(&output.stderr));
    };
    for name in ["fa", "fb"] {
        object(
            &dir.path().join(format!("{name}.obj")),
            0x8664,
            &[Section(".text", vec![0xc3], 0x60000020, vec![])],
            &[symbol(name, 0, 1)],
        );
        let (input, dll, implib) = (format!("{name}.obj"), format!("{name}.dll"), format!("lib{name}.a"));
        gnu(&["--shared", "-e", "0", &input, "-o", &dll, "--out-implib", &implib]);
    }
    // entry: call fa; call fb; ret. The symbols are untyped, so the DLLs
    // export data, which auto-import reaches through the MinGW runtime's
    // relocator.
    let code = vec![0xe8, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0, 0xc3, 0xc3];
    object(
        &dir.path().join("main.obj"),
        0x8664,
        &[Section(".text", code, 0x60000020, vec![(1, 1, 4), (6, 2, 4)])],
        &[symbol("entry", 0, 1), symbol("fa", 0, 0), symbol("fb", 0, 0), symbol("_pei386_runtime_relocator", 11, 1)],
    );
    gnu(&["-e", "entry", "main.obj", "-L.", "--whole-archive", "-lfa", "-lfb", "--no-whole-archive", "-o", "out.exe"]);
}

#[cfg(unix)]
#[test]
fn msvc_ltcg_honors_off_and_requires_fresh_codegen() {
    use std::os::unix::fs::PermissionsExt;

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let main = entry(root);
    let backend = root.join("test backend");
    let option = format!("--msvc-ltcg={}", backend.display());
    let flags = ["--flavor", "lld-link", &option];
    // The backend does not exist yet. Native links must skip it.
    let image = link(root, &[&main], &flags, false);
    let auto = link(root, &[&main], &["--flavor", "lld-link", "/ltcg"], false);
    assert_eq!(section(&image, b".text").1, section(&auto, b".text").1);
    let gl = root.join("with spaces.obj");
    std::fs::write(&gl, include_bytes!("../../bald/tests/pe_upstream/lld/fixtures/lld/test/COFF/Inputs/cl-gl.obj"))
        .unwrap();
    let fail = |flags: &[&str]| {
        let result = Command::new(env!("CARGO_BIN_EXE_bald-pe"))
            .current_dir(root)
            .args(["--flavor", "lld-link", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/out:bald.exe"])
            .args(flags)
            .arg(&gl)
            .output()
            .unwrap();
        assert!(!result.status.success());
        String::from_utf8_lossy(&result.stderr).into_owned()
    };
    // /LTCG:OFF compiles each /GL object on its own, which off Windows needs
    // the bald-c2.exe companion under Wine.
    assert!(fail(&["/ltcg:off"]).contains("requires the Windows bald-c2.exe beside Bald"));
    std::fs::write(
        &backend,
        r#"#!/bin/sh
set -eu
test "$(cat inputs.rsp)" = "0.obj"
cmp 0.obj "$(dirname "$0")/with spaces.obj"
cp "$(dirname "$0")/entry.obj" generated.iobj
"#,
    )
    .unwrap();
    std::fs::set_permissions(&backend, std::fs::Permissions::from_mode(0o755)).unwrap();
    let generated = link(root, &[&gl], &flags, false);
    assert_eq!(section(&image, b".text").1, section(&generated, b".text").1);
    assert!(!root.join("generated.iobj").exists());
    let direct = format!("--msvc-c2={}", backend.display());
    std::fs::write(
        &backend,
        r#"#!/bin/sh
set -eu
test "$#" = 1
test "$1" = "@inputs.c2"
test ! -e inputs.rsp
test ! -e 1.obj
test "$(head -c4 inputs.c2)" = BC25
od -An -tu1 -j7 -N1 inputs.c2 >"$(dirname "$0")/codegen"
cmp 0.obj "$(dirname "$0")/with spaces.obj"
cp "$(dirname "$0")/entry.obj" generated.iobj
"#,
    )
    .unwrap();
    let provider = root.join("provider.obj");
    object(&provider, 0x8664, &[], &[symbol("hook", 17, -1)]);
    let generated = link(root, &[&gl, &provider], &["--flavor", "lld-link", &direct], false);
    assert_eq!(section(&image, b".text").1, section(&generated, b".text").1);
    let mode = || std::fs::read_to_string(root.join("codegen")).unwrap();
    assert_eq!(mode().trim(), "0");
    link(root, &[&gl], &["--flavor", "lld-link", &direct, "/ltcg:incremental", "/incremental:no"], false);
    assert_eq!(mode().trim(), "2");
    // A late native definition can satisfy a name the helper marked as
    // requiring a strong definition. A weak record alone cannot.
    std::fs::write(
        &backend,
        r#"#!/bin/sh
set -eu
printf '\377\377\377\377\004\000\000\000hook' >selected.c2
cp "$(dirname "$0")/entry.obj" generated.iobj
"#,
    )
    .unwrap();
    assert!(fail(&[&direct]).contains("unresolved external symbol hook"));
    link(root, &[&gl, &provider], &["--flavor", "lld-link", &direct], false);
    std::fs::write(&backend, "#!/bin/sh\necho codegen-failure\nexit 1\n").unwrap();
    assert!(fail(&[&option]).contains("codegen-failure"));
    std::fs::write(&backend, "#!/bin/sh\nexit 1\n").unwrap();
    assert!(fail(&[&direct]).contains("all /GL inputs were built with the selected toolset"));
    std::fs::write(&backend, "#!/bin/sh\nexit 0\n").unwrap();
    assert!(fail(&[&option]).contains("did not produce generated.iobj"));
}

/// Windows loads an image only if each section starts where the one before it
/// ends, rounded up to the image's section alignment.
#[test]
fn a_section_aligned_past_the_page_size_leaves_no_gap() {
    let dir = tempfile::tempdir().unwrap();
    let main = entry(dir.path());
    let path = dir.path().join("aligned.obj");
    object(&path, 0x8664, &[Section(".data", vec![1; 8], 0xc0e0_0040, vec![])], &[symbol("value", 0, 1)]);
    for (flag, alignment) in [("/align:4096", 0x2000), ("/align:16384", 0x4000)] {
        let image = link(dir.path(), &[&main, &path], &["--flavor", "lld-link", flag], false);
        let pe = get32(&image, 60) as usize;
        assert_eq!(get32(&image, pe + 24 + 32), alignment, "{flag}");
        let mut next = get32(&image, pe + 24 + 60).next_multiple_of(alignment);
        for index in 0..get16(&image, pe + 6) as usize {
            let at = pe + 24 + get16(&image, pe + 20) as usize + 40 * index;
            assert_eq!(get32(&image, at + 12), next, "{flag}: section {index}");
            next = (next + get32(&image, at + 8)).next_multiple_of(alignment);
        }
        assert_eq!(get32(&image, pe + 24 + 56), next, "{flag}: the size of the image");
    }
}

/// Zero storage takes no room in the file, whatever else a link puts in `.data`.
#[test]
fn common_symbols_take_no_room_in_the_file() {
    let dir = tempfile::tempdir().unwrap();
    let library = dir.path().join("dep.lib");
    let make = ["/dll", "/export:entry", &format!("/implib:{}", library.display())];
    link(dir.path(), &[&entry(dir.path())], &make, true);
    let main = dir.path().join("main.obj");
    // main: call *__imp_entry(%rip); ret, and the helper that loads its DLL.
    object(
        &main,
        0x8664,
        &[Section(".text", vec![0xff, 0x15, 0, 0, 0, 0, 0xc3, 0xc3], 0x6000_0020, vec![(2, 1, 4)])],
        &[symbol("main", 0, 1), symbol("__imp_entry", 0, 0), symbol("__delayLoadHelper2", 7, 1)],
    );
    let path = dir.path().join("common.obj");
    let data = Section(".data", vec![1; 8], 0xc000_0040, vec![]);
    let constants = Section(".CRT", vec![2; 8], 0x4000_0040, vec![]);
    for sections in [&[data, constants][..], &[]] {
        object(&path, 0x8664, sections, &[symbol("array", 0x10_0000, 0)]);
        for flags in [&["/include:array"][..], &["/merge:.CRT=.data"], &["/delayload:reference.exe"]] {
            let flags = [&["--flavor", "lld-link", "/entry:main"], flags].concat();
            let image = link(dir.path(), &[&main, &path, &library], &flags, false);
            let reference = link(dir.path(), &[&main, &path, &library], &flags[2..], true);
            let sizes = (image.len(), reference.len());
            assert!(sizes.0 <= sizes.1 + 0x400, "{flags:?}: {} bytes, {} by LLD", sizes.0, sizes.1);
        }
    }
}

/// Zero storage goes after what later merges bring, as in lld-link. Between
/// the two it would take room in the file.
#[test]
fn zero_storage_stays_last_when_constants_merge_into_data() {
    let dir = tempfile::tempdir().unwrap();
    let main = entry(dir.path());
    let path = dir.path().join("zeros.obj");
    object(
        &path,
        0x8664,
        &[
            Section(".data", vec![1; 8], 0xc000_0040, vec![]),
            Section(".rdata", vec![2; 8], 0x4000_0040, vec![]),
            Section(".bss", vec![0; 0x10_0000], 0xc000_0080, vec![]),
        ],
        &[symbol("zeros", 0, 3)],
    );
    let image = link(dir.path(), &[&main, &path], &["--flavor", "lld-link", "/merge:.rdata=.data"], false);
    let reference = link(dir.path(), &[&main, &path], &["/merge:.rdata=.data"], true);
    assert!(image.len() <= reference.len(), "{} bytes, {} by LLD", image.len(), reference.len());
}

/// Both linkers name the merged section after the first rule by name, whose
/// permissions it keeps. A constant section would make writable data fault.
#[test]
fn writable_data_that_merges_beside_constants_stays_writable() {
    let dir = tempfile::tempdir().unwrap();
    let main = entry(dir.path());
    let path = dir.path().join("data.obj");
    object(
        &path,
        0x8664,
        &[
            Section(".counter", vec![1; 8], 0xc000_0040, vec![]),
            Section(".rdata", vec![2; 8], 0x4000_0040, vec![]),
            Section(".zeros", vec![0; 0x10_0000], 0xc000_0080, vec![]),
            Section(".bss", vec![0; 0x10_0000], 0xc000_0080, vec![]),
        ],
        &[symbol("counter", 0, 1)],
    );
    for merges in
        [&["/merge:.counter=.new", "/merge:.rdata=.new"][..], &["/merge:.zeros=.data", "/merge:.counter=.data"]]
    {
        let flags = [&["--flavor", "lld-link"], merges].concat();
        let image = link(dir.path(), &[&main, &path], &flags, false);
        let reference = link(dir.path(), &[&main, &path], merges, true);
        let sections = |image: &[u8]| -> Vec<_> {
            let pe = get32(image, 60) as usize;
            let table = pe + 24 + get16(image, pe + 20) as usize;
            let row = |index: usize| {
                let at = table + 40 * index;
                (image[at..at + 8].to_vec(), get32(image, at + 16), get32(image, at + 36))
            };
            (0..get16(image, pe + 6) as usize).map(row).collect()
        };
        assert_eq!(sections(&image), sections(&reference), "{merges:?}");
    }
}
