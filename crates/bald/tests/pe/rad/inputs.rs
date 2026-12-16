use std::fs;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_pe::pe::{P, assembler, pe_has_section, pe_section, pe_section_bytes, run, run_err, stderr};

use super::coff::{
    ADDR32NB, ARM64, CODE, DATA, REMOVE, Section, Symbol, X64, archive, console, directive, entry, link, link_image,
    object, write,
};

#[test]
fn machine_compat_check() {
    let t = P::new();
    let unknown = write(&t, "unknown.obj", 0, &[Section::new(".data", b"unknown", DATA)], &[]);
    let x64 = write(&t, "x64.obj", X64, &[Section::new(".data", b"x64", DATA)], &[]);
    let arm = write(&t, "arm64.obj", ARM64, &[Section::new(".data", b"arm64", DATA)], &[]);
    let main = entry(&t);
    let image = link_image(&t, "valid.exe", &[], &[&main, &unknown, &x64]);
    assert_eq!(pe_section_bytes(&image, b".data"), b"unknownx64");
    for order in [[&main, &arm], [&arm, &main]] {
        let error = run_err(console(&t, "wrong.exe").arg("/machine:x64").args(order));
        assert!(error.to_lowercase().contains("machine"), "{error}");
    }
    let error = run_err(console(&t, "mixed.exe").args([&main, &unknown, &x64, &arm]));
    assert!(error.to_lowercase().contains("machine"), "{error}");
}

pub fn reference(t: &P, symbol: &str) -> std::path::PathBuf {
    write(
        t,
        "reference.obj",
        X64,
        &[Section::new(".text", b"\x48\xc7\xc0\0\0\0\0\xc3", CODE).with_relocations(&[(3, 1, ADDR32NB)])],
        &[Symbol::external("entry", 1, 0), Symbol::external(symbol, 0, 0)],
    )
}

#[test]
fn out_of_bounds_section_number() {
    let t = P::new();
    let bad = write(&t, "bad.obj", X64, &[Section::new(".foo", b"foo", DATA)], &[Symbol::external("foo", 123, 0)]);
    let error = run_err(console(&t, "bad.exe").args([reference(&t, "foo"), bad]));
    assert!(error.contains("section") || error.contains("foo"), "{error}");
}

#[test]
fn link_undef() {
    let t = P::new();
    let undefined = write(&t, "undef.obj", X64, &[], &[Symbol::external("undef", 0, 0)]);
    let error = run_err(console(&t, "bad.exe").args([reference(&t, "undef"), undefined]));
    assert!(error.contains("undef"), "{error}");
}

#[test]
fn link_unref_undef() {
    let t = P::new();
    let undefined = write(&t, "undef.obj", X64, &[], &[Symbol::external("undef", 0, 0)]);
    let error = run_err(console(&t, "bad.exe").args([entry(&t), undefined]));
    assert!(error.contains("undef"), "{error}");
}

#[test]
fn empty_section() {
    // RAD rejects this reference. Bald keeps an address for zero-sized
    // definitions without emitting an empty section (LLVM issue #65855).
    let t = P::new();
    let definition = write(&t, "test.obj", X64, &[Section::new(".test", b"", CODE)], &[Symbol::external("TEST", 1, 0)]);
    let image = link_image(&t, "empty.exe", &[], &[&definition, &reference(&t, "TEST")]);
    let (text_rva, text) = pe_section(&image, b".text");
    assert!(!pe_has_section(&image, b".test"));
    assert_eq!(u64::from(Le::get_at::<u32>(&text, 3)), text_rva);
}

#[test]
fn removed_section() {
    let t = P::new();
    let definition =
        write(&t, "test.obj", X64, &[Section::new(".test", b"\xc3", CODE | REMOVE)], &[Symbol::external("TEST", 1, 0)]);
    let error = run_err(console(&t, "bad.exe").args([definition, reference(&t, "TEST")]));
    assert!(error.contains("TEST") || error.contains(".test"), "{error}");
}

#[test]
fn fail_if_mismatch() {
    let t = P::new();
    let root = entry(&t);
    let first = directive(&t, "a1.obj", "/FAILIFMISMATCH:a=1");
    let copy = directive(&t, "copy.obj", "/FAILIFMISMATCH:a=1");
    directive(&t, "a2.obj", "/FAILIFMISMATCH:a=2");
    directive(&t, "both.obj", "/FAILIFMISMATCH:a=1 /FAILIFMISMATCH:a=2");
    link_image(&t, "good.exe", &[], &[&root, &first, &copy]);
    for options in [vec!["a1.obj", "a2.obj"], vec!["both.obj"], vec!["a1.obj", "/FAILIFMISMATCH:a=2"]] {
        let error = run_err(console(&t, "bad.exe").arg(&root).args(options));
        assert!(error.contains("mismatch detected for 'a'"), "{error}");
    }
}

#[test]
fn guardsym_directive() {
    let t = P::new();
    let guardsym = directive(&t, "guardsym.obj", "/GUARDSYM:missing,S");
    let path = link_image(&t, "guardsym.exe", &[], &[&entry(&t), &guardsym]);
    assert_eq!(pe_section_bytes(&path, b".text"), b"\xc3");
}

#[test]
fn utf16_rsp() {
    let t = P::new();
    entry(&t);
    let mut args = vec![0xff, 0xfe];
    args.extend("/subsystem:console /entry:entry entry.obj\r\n".encode_utf16().flat_map(u16::to_le_bytes));
    fs::write(t.path("args.rsp"), args).unwrap();
    run(link(&t, "response.exe").arg("@args.rsp"));
    assert_eq!(pe_section_bytes(&t.path("response.exe"), b".text"), b"\xc3");
}

fn indexed_archive(second: bool) {
    let t = P::new();
    let names: Vec<_> = (1..=9).map(|i| i.to_string()).collect();
    let files: Vec<_> = names.iter().map(|name| format!("m{name}.obj")).collect();
    let objects: Vec<_> = names
        .iter()
        .map(|name| object(X64, &[Section::new(".test", name.as_bytes(), DATA)], &[Symbol::external(name, 1, 0)]))
        .collect();
    let symbols: Vec<_> = names.iter().map(|name| [name.as_str()]).collect();
    let members: Vec<_> = (0..names.len())
        .map(|index| (files[index].as_str(), objects[index].as_slice(), symbols[index].as_slice()))
        .collect();
    let library = archive(&t, "test.lib", &members, second);
    let root = entry(&t);
    let saved_lib = fs::read(&library).unwrap();
    let saved_entry = fs::read(&root).unwrap();
    run(console(&t, "indexed.exe").args([&library, &root]).args(names.iter().map(|name| format!("/include:{name}"))));
    let mut contents = pe_section_bytes(&t.path("indexed.exe"), b".test");
    contents.sort_unstable();
    assert_eq!(contents, b"123456789");
    assert_eq!(fs::read(&library).unwrap(), saved_lib);
    assert_eq!(fs::read(&root).unwrap(), saved_entry);
}

#[test]
fn first_member_header() {
    indexed_archive(false);
}

#[test]
fn second_member_header() {
    indexed_archive(true);
}

#[test]
fn simple_lib_test() {
    let t = P::new();
    let data = object(X64, &[Section::new(".data", b"test", DATA)], &[Symbol::external("provided", 1, 0)]);
    let archive = archive(&t, "test.lib", &[("data.obj", &data, &["provided"])], false);
    let image = link_image(&t, "library.exe", &[], &[&reference(&t, "provided"), &archive]);
    let (rva, payload) = pe_section(&image, b".data");
    assert_eq!(payload, b"test");
    assert_eq!(u64::from(Le::get_at::<u32>(&pe_section_bytes(&image, b".text"), 3)), rva);
}

#[test]
fn whole_archive() {
    let t = P::new();
    let main = entry(&t);
    let a = object(X64, &[Section::new(".a", b"a", DATA)], &[Symbol::external("a", 1, 0)]);
    let b = object(X64, &[Section::new(".b", b"b", DATA)], &[Symbol::external("b", 1, 0)]);
    let a = archive(&t, "a.lib", &[("a.obj", &a, &["a"])], false);
    let b = archive(&t, "b.lib", &[("b.obj", &b, &["b"])], false);
    for (option, have_a, have_b) in
        [("/wholearchive", true, true), ("/wholearchive:a.lib", true, false), ("/wholearchive:b.lib", false, true)]
    {
        let path = link_image(&t, "whole.exe", &[option], &[&main, &a, &b]);
        assert_eq!(pe_has_section(&path, b".a"), have_a, "{option}");
        assert_eq!(pe_has_section(&path, b".b"), have_b, "{option}");
    }
}

/// A whole archive loads every member, whatever its index says: a member
/// added to it reaches the relink's image, whether or not the index names
/// a symbol of it, as a fresh link's.
#[test]
fn incremental_relink_loads_members_added_to_a_whole_archive() {
    let Some(t) = P::with_llvm("llvm-lib") else { return };
    let assemble = |name: &str, source: &str| {
        let path = t.path(name);
        fs::write(t.path("source.s"), source).unwrap();
        run(assembler("x86_64-pc-windows-msvc").arg("-o").arg(&path).arg(t.path("source.s")));
        path
    };
    let main = assemble("main.obj", ".text\n.globl entry\nentry: ret\n");
    let a = assemble("a.obj", ".data\n.globl a\na: .ascii \"aaaa\"\n");
    let b = assemble("b.obj", ".data\n.globl b\nb: .ascii \"bbbb\"\n");
    let c = assemble("c.obj", ".data\nc: .ascii \"cccc\"\n");
    for replace in ["0", "1"] {
        let data = |members: &[&std::path::Path]| {
            let _ = fs::remove_file(t.path("members.lib"));
            let library = t.llvm_lib("members.lib", members);
            let mut command = console(&t, "whole.exe");
            command
                .arg("/incremental")
                .arg(format!("/wholearchive:{}", library.display()))
                .arg(&main)
                .env("BALD_CACHE", t.path(&format!("whole{replace}.cache")))
                .env("BALD_INTERNAL_TEST_PE_REPLACE", replace);
            run(&mut command);
            pe_section_bytes(&t.path("whole.exe"), b".data")
        };
        let has = |data: &[u8], bytes: &[u8]| data.windows(bytes.len()).any(|window| window == bytes);
        data(&[&a]);
        assert!(has(&data(&[&a, &b]), b"bbbb"), "replace {replace}");
        assert!(has(&data(&[&a, &b, &c]), b"cccc"), "replace {replace}");
        let data_ac = data(&[&a, &c]);
        assert!(has(&data_ac, b"cccc") && !has(&data_ac, b"bbbb"), "replace {replace}");
    }
}

#[test]
fn include() {
    let t = P::new();
    let foo = object(X64, &[Section::new(".foo", b"foo", DATA)], &[Symbol::external("foo", 1, 0)]);
    let library = archive(&t, "include.lib", &[("foo.obj", &foo, &["foo"])], false);
    let root = entry(&t);
    let selected = link_image(&t, "included.exe", &["/include:foo"], &[&root, &library]);
    assert_eq!(pe_section_bytes(&selected, b".foo"), b"foo");
    let control = link_image(&t, "unreferenced.exe", &[], &[&root, &library]);
    assert!(!pe_has_section(&control, b".foo"));
}

#[test]
fn default_lib_matches_explicit_path() {
    let t = P::new();
    for (dir, provider) in [("sdk libs", "first_provider"), ("other libs", "second_provider")] {
        fs::create_dir(t.path(dir)).unwrap();
        let member = object(X64, &[], &[Symbol::external(provider, -1, 1)]);
        archive(&t, &format!("{dir}/provider.lib"), &[("provider.obj", &member, &[provider])], true);
    }
    let root = entry(&t);
    let primary = t.path("sdk libs/provider.lib");
    let embedded = directive(&t, "default.obj", "/DEFAULTLIB:provider.lib");
    for path in ["sdk libs/provider.lib".as_ref(), primary.as_path()] {
        for default in ["provider.lib", "PROVIDER.LIB"] {
            let output = console(&t, "default.exe")
                .args(["/include:first_provider", &format!("/defaultlib:{default}")])
                .arg(&root)
                .arg(path)
                .output()
                .unwrap();
            let error = stderr(&output);
            assert!(output.status.success() && !error.contains("unable to find library"), "{default}: {error}");
        }
    }
    for extra in [embedded.as_path(), "other libs/provider.lib".as_ref()] {
        let mut cmd = console(&t, "default.exe");
        cmd.arg("/include:first_provider").args([&root, &primary]).arg(extra);
        if extra != embedded {
            cmd.arg("/include:second_provider");
        }
        let output = cmd.output().unwrap();
        let error = stderr(&output);
        assert!(output.status.success() && !error.contains("unable to find library"), "{error}");
    }
    let output = console(&t, "default.exe")
        .args(["/include:first_provider", "/defaultlib:missing_provider.lib"])
        .args([root, primary])
        .output()
        .unwrap();
    let error = stderr(&output);
    // Bald reports missing default libraries as errors.
    assert!(
        !output.status.success() && error.contains("cannot find default library `missing_provider.lib`"),
        "{error}"
    );
}

#[test]
fn coff_section_name_offsets() {
    use bald_coff::CoffObject;

    let prefix = object(X64, &[Section::new(".text$mn", b"\xc3", CODE)], &[]);
    let symbol_table = prefix.len() as u32;
    let expected = b".lcovfun$M";
    for (offset, base64) in [
        (4usize, "//AAAAAE"),
        (62, "//AAAAA+"),
        (63, "//AAAAA/"),
        (64, "//AAAABA"),
        (9_999_999, "//AAmJZ/"),
        (10_000_000, "//AAmJaA"),
        (13_169_462, "//AAyPM2"),
    ] {
        let mut bytes = prefix.clone();
        let table_size = offset + expected.len() + 1;
        bytes.resize(prefix.len() + table_size, 0);
        bytes[8..12].copy_from_slice(&symbol_table.to_le_bytes());
        bytes[prefix.len()..prefix.len() + 4].copy_from_slice(&(table_size as u32).to_le_bytes());
        bytes[prefix.len() + offset..prefix.len() + offset + expected.len()].copy_from_slice(expected);
        let decimal = format!("/{offset}");
        for name in [Some(base64), (offset <= 9_999_999).then_some(decimal.as_str())].into_iter().flatten() {
            bytes[20..28].fill(0);
            bytes[20..20 + name.len()].copy_from_slice(name.as_bytes());
            let object = CoffObject::parse("long-name.obj", &bytes).unwrap();
            assert_eq!(object.section_name_at(0), expected, "{name}");
        }
    }
    for invalid in ["//AAAAA!", "//", "////////", "//AAAAAE", "/9999999"] {
        let mut bytes = prefix.clone();
        bytes[8..12].copy_from_slice(&symbol_table.to_le_bytes());
        bytes.extend_from_slice(&4u32.to_le_bytes());
        bytes[20..28].fill(0);
        bytes[20..20 + invalid.len()].copy_from_slice(invalid.as_bytes());
        assert!(CoffObject::parse("invalid-name.obj", &bytes).is_err(), "{invalid}");
    }
    assert_eq!(CoffObject::parse("inline-name.obj", &prefix).unwrap().section_name_at(0), b".text$mn");
}

#[test]
fn long_section_name() {
    let t = P::new();
    let object = write(
        &t,
        "long.obj",
        X64,
        &[
            Section::new(".text", b"\xc3", CODE),
            Section::new(".debug_info", b"DEBUG_INFO", DATA),
            Section::new(".debug_abbrev", b"DEBUG_ABBREV", DATA),
        ],
        &[Symbol::external("entry", 1, 0)],
    );
    let image = link_image(&t, "long.exe", &["/debug:dwarf"], &[&object]);
    // RAD preserves the full names of these mapped sections.
    assert_eq!(pe_section_bytes(&image, b".debug_i"), b"DEBUG_INFO");
    assert_eq!(pe_section_bytes(&image, b".debug_a"), b"DEBUG_ABBREV");
}

#[test]
fn reloc_apply_off_out_of_bounds() {
    let t = P::new();
    let bad = write(
        &t,
        "bad.obj",
        X64,
        &[Section::new(".text", &[0; 4], CODE).with_relocations(&[(u32::MAX, 0, 2)])],
        &[Symbol::local("target", -1, 0), Symbol::external("entry", 1, 0)],
    );
    let error = run_err(console(&t, "bad.exe").arg(bad));
    assert!(error.contains("relocat"), "{error}");
}

#[test]
fn lib_member_reloc_apply_off_out_of_bounds() {
    let t = P::new();
    let bad = object(
        X64,
        &[Section::new(".data", &[0; 4], DATA).with_relocations(&[(u32::MAX, 0, 2)])],
        &[Symbol::local("target", -1, 0), Symbol::external("bad", 1, 0)],
    );
    let library = archive(&t, "bad.lib", &[("bad.obj", &bad, &["bad"])], true);
    let error = run_err(console(&t, "bad.exe").arg("/include:bad").args([entry(&t), library]));
    assert!(error.contains("relocat"), "{error}");
}

#[test]
fn input_with_long_path() {
    let t = P::new();
    let component = "f".repeat(100);
    let dir = t.dir.path().join(&component).join(&component);
    fs::create_dir_all(&dir).unwrap();
    let input = dir.join(format!("{component}.obj"));
    fs::copy(entry(&t), &input).unwrap();
    // Give the driver a plain absolute path longer than Windows MAX_PATH.
    let path = input.to_str().unwrap();
    let path = path.strip_prefix(r"\\?\").unwrap_or(path);
    assert!(path.len() > 260);
    run(link(&t, "long.dll").args(["/dll", "/entry:entry", path]));
    assert_eq!(pe_section_bytes(&t.path("long.dll"), b".text"), b"\xc3");
}
