use bald_test_support_drivers::uncached_in;
use std::fs;
use std::process::Command;
use std::time::Duration;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_base::bald_as;
use bald_test_support_pe::pe::{P, output_with_timeout, pe_section, pe_section_bytes, run_err};

use super::coff::{ADDR32NB, ADDR64, CODE, DATA, Section, Symbol, X64, archive, console, entry, link_image, write};
use super::image::section_header;
use super::inputs::reference;

const NO_LIBRARY: u32 = 1;
const SEARCH_LIBRARY: u32 = 2;
const ALIAS: u32 = 3;
const ANTI_DEPENDENCY: u32 = 4;
const ADDR32: u16 = 2;

#[test]
fn weak_search_precedence() {
    // Covers the upstream weak_{lib,nolib,alias,antidep}_vs_weak_* cases.
    // Bald follows lld-link's handling of conflicting weak fallbacks.
    let cases = [
        (NO_LIBRARY, NO_LIBRARY, None),
        (NO_LIBRARY, SEARCH_LIBRARY, None),
        (NO_LIBRARY, ALIAS, None),
        (NO_LIBRARY, ANTI_DEPENDENCY, Some(0x111)),
        (SEARCH_LIBRARY, NO_LIBRARY, None),
        (SEARCH_LIBRARY, SEARCH_LIBRARY, None),
        (SEARCH_LIBRARY, ALIAS, None),
        (SEARCH_LIBRARY, ANTI_DEPENDENCY, Some(0x111)),
        (ALIAS, NO_LIBRARY, None),
        (ALIAS, SEARCH_LIBRARY, None),
        (ALIAS, ALIAS, None),
        (ALIAS, ANTI_DEPENDENCY, Some(0x111)),
        (ANTI_DEPENDENCY, NO_LIBRARY, Some(0x222)),
        (ANTI_DEPENDENCY, SEARCH_LIBRARY, Some(0x222)),
        (ANTI_DEPENDENCY, ALIAS, Some(0x222)),
        (ANTI_DEPENDENCY, ANTI_DEPENDENCY, Some(0x111)),
    ];
    let t = P::new();
    let main = write(
        &t,
        "root.obj",
        X64,
        &[Section::new(".text", b"\x48\xc7\xc0\0\0\0\0\xc3", CODE).with_relocations(&[(3, 1, ADDR32)])],
        &[Symbol::external("entry", 1, 0), Symbol::external("w", 0, 0)],
    );
    for (first, second, value) in cases {
        for storage in [Symbol::external, Symbol::local] {
            let a = write(&t, "a.obj", X64, &[], &[storage("q", -1, 0x111), Symbol::weak("w", 0, first)]);
            let b = write(&t, "b.obj", X64, &[], &[storage("e", -1, 0x222), Symbol::weak("w", 0, second)]);
            if let Some(value) = value {
                let path = link_image(&t, "resolved.exe", &[], &[&main, &a, &b]);
                assert_eq!(
                    Le::get_at::<u32>(&pe_section_bytes(&path, b".text"), 3),
                    value,
                    "weak kinds {first}, {second}"
                );
            } else {
                let error = run_err(console(&t, "conflict.exe").args([&main, &a, &b]));
                assert!(error.contains("weak") || error.contains("duplicate"), "{first}, {second}: {error}");
            }
        }
    }
}

#[test]
fn abs_vs_weak() {
    let t = P::new();
    let absolute = write(&t, "abs.obj", X64, &[], &[Symbol::external("foo", -1, 0x123)]);
    let weak = write(
        &t,
        "weak.obj",
        X64,
        &[
            Section::new(".mydata", b"mydata", CODE),
            Section::new(".text", b"\x48\xb8\0\0\0\0\0\0\0\0\xc3", CODE).with_relocations(&[(2, 1, ADDR64)]),
        ],
        &[Symbol::external("mydata", 1, 0), Symbol::weak("foo", 0, NO_LIBRARY), Symbol::external("entry", 2, 0)],
    );
    for [first, second] in [[&absolute, &weak], [&weak, &absolute]] {
        let path = link_image(&t, "absolute.exe", &[], &[first, second]);
        assert_eq!(pe_section_bytes(&path, b".text"), b"\x48\xb8\x23\x01\0\0\0\0\0\0\xc3");
    }
}

#[test]
fn abs_vs_abs() {
    let t = P::new();
    let a = write(&t, "a.obj", X64, &[], &[Symbol::external("foo", -1, u32::from(b'a'))]);
    let b = write(&t, "b.obj", X64, &[], &[Symbol::external("foo", -1, u32::from(b'b'))]);
    let error = run_err(console(&t, "bad.exe").args([a, b, entry(&t)]));
    assert!(error.contains("foo"), "{error}");
}

#[test]
fn abs_vs_regular() {
    let t = P::new();
    let absolute = write(&t, "abs.obj", X64, &[], &[Symbol::external("foo", -1, 1)]);
    let regular =
        write(&t, "regular.obj", X64, &[Section::new(".data", b"foo", DATA)], &[Symbol::external("foo", 1, 0)]);
    let root = reference(&t, "foo");
    let native = bald_as(t.dir.path(), "bald-pe");
    for [first, second] in [[&absolute, &regular], [&regular, &absolute]] {
        // RAD diagnoses a duplicate. Bald's lld-link mode uses the regular definition.
        let image = link_image(&t, "regular.exe", &[], &[first, second, &root]);
        let (rva, data) = pe_section(&image, b".data");
        assert_eq!(data, b"foo");
        assert_eq!(u64::from(Le::get_at::<u32>(&pe_section_bytes(&image, b".text"), 3)), rva);

        let error = run_err(
            uncached_in(&native, t.dir.path())
                .env_remove("LIB")
                .args(["--no-fork", "--threads=1", "/entry:entry", "/subsystem:console", "/out:bad.exe"])
                .args([first, second, &root]),
        );
        assert!(error.contains("duplicate symbol `foo`"), "{error}");
    }
}

#[test]
fn weak_vs_common() {
    let t = P::new();
    let weak = write(
        &t,
        "weak.obj",
        X64,
        &[Section::new(".a", b"a", DATA)],
        &[Symbol::local("_a", 1, 0), Symbol::weak("w", 0, SEARCH_LIBRARY)],
    );
    let common = write(&t, "common.obj", X64, &[], &[Symbol::external("w", 0, 2)]);
    let root = reference(&t, "w");
    for [first, second] in [[&weak, &common], [&common, &weak]] {
        let path = link_image(&t, "common.exe", &[], &[first, second, &root]);
        // Bald puts common storage in the virtual tail of .data.
        let address = Le::get_at::<u32>(&pe_section_bytes(&path, b".text"), 3);
        let image = fs::read(&path).unwrap();
        let header = section_header(&image, b".data");
        assert_eq!(Le::get_at::<u32>(header, 12), address);
        assert_eq!(Le::get_at::<u32>(header, 16), 0);
        assert!(Le::get_at::<u32>(header, 8) >= 2);
    }
}

#[test]
fn undef_weak_search_alias() {
    let t = P::new();
    let weak = write(&t, "weak.obj", X64, &[], &[Symbol::external("ptr", 0, 0), Symbol::weak("foo", 0, ALIAS)]);
    let ptr = write(&t, "ptr.obj", X64, &[], &[Symbol::external("entry", 0, 0), Symbol::weak("ptr", 0, ALIAS)]);
    let path = link_image(&t, "alias.exe", &[], &[&weak, &reference(&t, "foo"), &ptr]);
    let (rva, code) = pe_section(&path, b".text");
    assert_eq!(u64::from(Le::get_at::<u32>(&code, 3)), rva);
}

#[test]
fn weak_cycle() {
    let t = P::new();
    let a = write(&t, "ab.obj", X64, &[], &[Symbol::external("B", 0, 0), Symbol::weak("A", 0, ALIAS)]);
    let b = write(&t, "ba.obj", X64, &[], &[Symbol::external("A", 0, 0), Symbol::weak("B", 0, ALIAS)]);
    let (output, timed_out) =
        output_with_timeout(console(&t, "cycle.exe").args([entry(&t), a, b]), Duration::from_secs(3));
    assert!(!timed_out, "linker hung on a weak alias cycle");
    assert!(output.status.code().is_some(), "{output:?}");
}

/// Each name's walk along a chain or a cycle of thousands of alternate names
/// was as long as that, and there was one for each name.
#[test]
fn long_alternate_name_chains_and_cycles() {
    const NAMES: usize = 6000;
    let t = P::new();
    let symbols: Vec<String> = (0..NAMES).map(|at| format!("a{at}")).collect();
    let uses: Vec<_> = symbols.iter().map(|name| Symbol::external(name, 0, 0)).collect();
    let relocations: Vec<_> = (0..NAMES as u32).map(|at| (at * 4, at, ADDR32NB)).collect();
    let data = Section::new(".uses", &[0; NAMES * 4], DATA).with_relocations(&relocations);
    let uses = write(&t, "uses.obj", X64, &[data], &uses);
    let member = super::imports::short_import("k.dll", "imported", 1, 0);
    let library = archive(&t, "k.lib", &[("k.dll", &member, &["imported", "__imp_imported"])], true);
    let chain = |name: &str, to: &dyn Fn(usize) -> String| {
        let options: String = (0..NAMES).map(|at| format!("/alternatename:a{at}={}\n", to(at))).collect();
        let path = t.path(name);
        fs::write(&path, options).unwrap();
        format!("@{}", path.display())
    };
    let last = |at: usize, end: &str| if at + 1 == NAMES { end.to_owned() } else { format!("a{}", at + 1) };
    for (name, file, defined) in [
        ("defined", chain("defined.rsp", &|at| last(at, "entry")), true),
        ("import", chain("import.rsp", &|at| last(at, "imported")), true),
        ("undefined", chain("undefined.rsp", &|at| last(at, "nowhere")), false),
        ("cycle", chain("cycle.rsp", &|at| last(at, "a0")), false),
        ("lasso", chain("lasso.rsp", &|at| last(at, "a5990")), false),
        ("self", chain("self.rsp", &|_| "a0".to_owned()), false),
    ] {
        for force in [false, true] {
            let mut linker = console(&t, &format!("{name}.exe"));
            if force {
                linker.arg("/force:unresolved");
            }
            let (output, timed_out) = output_with_timeout(
                linker.arg(&file).args([entry(&t), uses.clone(), library.clone()]),
                Duration::from_secs(20),
            );
            assert!(!timed_out, "{name} {force}");
            assert_eq!(output.status.success(), defined || force, "{name} {force}: {output:?}");
            let text = String::from_utf8_lossy(&output.stderr);
            assert_eq!(text.contains("undefined symbol"), !defined, "{name} {force}: {text}");
            if defined {
                // All lead to the same address.
                let uses = pe_section_bytes(&t.path(&format!("{name}.exe")), b".uses");
                assert!(uses[..4] != [0; 4] && uses[..NAMES * 4].chunks(4).all(|use_| use_ == &uses[..4]), "{name}");
            }
        }
    }
}

#[test]
fn weak_tag() {
    let t = P::new();
    let weak = write(
        &t,
        "weak.obj",
        X64,
        &[Section::new(".data", &[0; 4], DATA).with_relocations(&[(0, 3, ADDR32)])],
        &[
            Symbol::local("abs", -1, 0x1234_5678),
            Symbol::weak("strong_first", 0, ALIAS),
            Symbol::weak("strong_second", 1, ALIAS),
        ],
    );
    let path = link_image(&t, "tags.exe", &[], &[&weak, &entry(&t)]);
    assert_eq!(pe_section_bytes(&path, b".data"), 0x1234_5678u32.to_le_bytes());
}

#[test]
fn alt_name() {
    use super::coff::{archive, directive, object};

    let t = P::new();
    let main = reference(&t, "foo");
    let fallback =
        write(&t, "target.obj", X64, &[Section::new(".target", b"pad!TEST", DATA)], &[Symbol::external("test", 1, 4)]);
    let primary_obj = object(X64, &[Section::new(".primary", b"pad!REAL", DATA)], &[Symbol::external("foo", 1, 4)]);
    let primary = archive(&t, "primary.lib", &[("primary.obj", &primary_obj, &["foo"])], true);
    let alias = directive(&t, "alias.obj", "/alternatename:foo=test");
    let weak =
        write(&t, "alias-chain.obj", X64, &[], &[Symbol::external("test", 0, 0), Symbol::weak("altsym", 0, ALIAS)]);
    let from_command = link_image(&t, "command.exe", &["/alternatename:foo=test"], &[&main, &fallback]);
    let from_directive = link_image(&t, "directive.exe", &[], &[&main, &fallback, &alias]);
    let from_weak = link_image(&t, "chain.exe", &["/alternatename:foo=altsym"], &[&main, &fallback, &weak]);
    for path in [from_command, from_directive, from_weak] {
        let (target, bytes) = pe_section(&path, b".target");
        assert_eq!(&bytes[4..8], b"TEST");
        assert_eq!(u64::from(Le::get_at::<u32>(&pe_section_bytes(&path, b".text"), 3)), target + 4);
    }
    let winner = link_image(&t, "primary.exe", &[], &[&main, &fallback, &alias, &primary]);
    let (target, bytes) = pe_section(&winner, b".primary");
    assert_eq!(&bytes[4..8], b"REAL");
    assert_eq!(u64::from(Le::get_at::<u32>(&pe_section_bytes(&winner, b".text"), 3)), target + 4);
}

#[test]
fn abs_vs_common() {
    let t = P::new();
    let absolute = write(&t, "abs.obj", X64, &[], &[Symbol::external("foo", -1, 0x1234)]);
    let common = write(&t, "common.obj", X64, &[], &[Symbol::external("foo", 0, 321)]);
    let root = write(
        &t,
        "root.obj",
        X64,
        &[
            Section::new(".text", b"\xc3", CODE),
            Section::new(".ref", &[0; 8], DATA).with_relocations(&[(0, 1, ADDR64)]),
        ],
        &[Symbol::external("entry", 1, 0), Symbol::external("foo", 0, 0)],
    );
    let native = bald_as(t.dir.path(), "bald-pe");
    let link = |first, second| {
        let mut command = Command::new(&native);
        command.current_dir(t.dir.path()).env("BALD_CACHE", "0").env_remove("LIB");
        command.args(["--no-fork", "/entry:entry", "/subsystem:console", "/out:common.exe"]);
        command.args([first, second, &root]);
        command
    };
    bald_test_support_pe::pe::run(&mut link(&absolute, &common));
    assert_eq!(Le::get_at::<u64>(&pe_section_bytes(&t.path("common.exe"), b".ref"), 0), 0x1234);
    let error = run_err(&mut link(&common, &absolute));
    assert!(error.contains("duplicate symbol `foo`"), "{error}");
}

#[test]
fn undef_weak_lib() {
    let t = P::new();
    let weak = write(
        &t,
        "weak.obj",
        X64,
        &[],
        &[Symbol::external("b", -1, 0xc300_0000), Symbol::weak("a", 0, SEARCH_LIBRARY)],
    );
    let root = write(
        &t,
        "root.obj",
        X64,
        &[Section::new(".text", &[0; 4], CODE).with_relocations(&[(0, 0, super::coff::ADDR32NB)])],
        &[Symbol::external("a", 0, 0), Symbol::external("entry", 1, 0)],
    );
    // RAD reports the weak name as unresolved. Bald rejects its out-of-range absolute RVA.
    let error = run_err(console(&t, "bad.exe").args([&root, &weak]));
    assert!(error.contains("absolute ADDR32NB relocation value"), "{error}");
}

#[test]
fn opt_ref_weak_alias_comdat() {
    let t = P::new();
    let target = write(
        &t,
        "target.obj",
        X64,
        &[Section::new(".target", b"target", super::coff::READ_ONLY | super::coff::COMDAT)],
        &[
            Symbol::definition(".target", 1, 6, 2, 0),
            Symbol::external("target", 1, 0),
            Symbol::weak("weak_target", 2, ALIAS),
        ],
    );
    let path = link_image(&t, "ref.exe", &["/opt:ref"], &[&reference(&t, "weak_target"), &target]);
    let (rva, bytes) = pe_section(&path, b".target");
    assert_eq!(bytes, b"target");
    assert_eq!(u64::from(Le::get_at::<u32>(&pe_section_bytes(&path, b".text"), 3)), rva);
}

#[test]
fn weak_alias_comdat_duplicate_fallback() {
    let t = P::new();
    let member = |file, byte| {
        let names: Vec<_> = (0..64).map(|i| format!("{file}_dummy_{i}")).collect();
        let mut sections = vec![Section::new(".dummy", b"\xc3", CODE | super::coff::COMDAT); names.len()];
        let mut symbols: Vec<_> = names
            .iter()
            .enumerate()
            .flat_map(|(i, name)| {
                [Symbol::definition(".dummy", i as i16 + 1, 1, 2, 0), Symbol::external(name, i as i16 + 1, 0)]
            })
            .collect();
        let section = sections.len() as i16 + 1;
        let fallback = symbols.len() as u32 / 2 * 3 + 2;
        let target = [byte, 0xc3];
        sections.extend([
            Section::new(".target", &target, CODE | super::coff::COMDAT),
            Section::new(".xdata", &[1, 0, 0, 0], super::coff::READ_ONLY | super::coff::COMDAT),
        ]);
        symbols.extend([
            Symbol::definition(".target", section, 2, 2, 0),
            Symbol::external("fallback", section, 0).function(),
            Symbol::definition(".xdata", section + 1, 4, 5, section),
            Symbol::weak("alias", fallback, ALIAS),
        ]);
        write(&t, file, X64, &sections, &symbols)
    };
    let a = member("a.obj", 0x90);
    let b = member("b.obj", 0x91);
    let root = reference(&t, "alias");
    for (first, second, opcode) in [(&a, &b, 0x90), (&b, &a, 0x91)] {
        let path = link_image(&t, "alias.exe", &["/opt:ref,noicf"], &[first, second, &root]);
        let (target, bytes) = pe_section(&path, b".target");
        assert_eq!(bytes, [opcode, 0xc3]);
        assert_eq!(u64::from(Le::get_at::<u32>(&pe_section_bytes(&path, b".text"), 3)), target);
    }
}

/// RAD `export_alt_name`: compiler-rt's weak-interface export can be the only
/// reference to an /ALTERNATENAME source, from an object or an archive
/// member pulled in through an unrelated symbol. The export must bind the
/// fallback, with or without /OPT:REF.
#[test]
fn export_alt_name() {
    use super::coff::{COMDAT, archive, link, object};
    use bald_test_support_pe::pe::export_rva;

    let t = P::new();
    let directives = "/alternatename:__sanitizer_cov_trace_pc_guard=__sanitizer_cov_trace_pc_guard_default \
                      /export:__sanitizer_cov_trace_pc_guard_dll=__sanitizer_cov_trace_pc_guard";
    let runtime = object(
        X64,
        &[
            Section::new(".anchor", b"\xc3", CODE),
            Section::new(".target", b"\xcc\xcc\xcc\xcc\xc3", CODE | COMDAT),
            Section::new(".dead", b"\xcc", CODE | COMDAT),
            Section::new(".drectve", directives.as_bytes(), 0x0010_0a00),
        ],
        &[
            Symbol::external("coverage_anchor", 1, 0),
            Symbol::definition(".target", 2, 5, 2, 0),
            Symbol::external("coverage_target_key", 2, 0),
            Symbol::external("__sanitizer_cov_trace_pc_guard_default", 2, 4),
            Symbol::definition(".dead", 3, 1, 2, 0),
            Symbol::external("coverage_dead", 3, 0),
        ],
    );
    std::fs::write(t.path("runtime.obj"), &runtime).unwrap();
    let names: &[&str] =
        &["coverage_anchor", "coverage_target_key", "__sanitizer_cov_trace_pc_guard_default", "coverage_dead"];
    archive(&t, "clang_rt.ubsan_standalone.lib", &[("runtime.obj", &runtime, names)], true);
    for input in ["clang_rt.ubsan_standalone.lib", "runtime.obj"] {
        for opt in ["ref", "noref"] {
            let out = format!("{input}.{opt}.dll");
            bald_test_support_pe::pe::run(link(&t, &out).args([
                "/dll",
                "/noentry",
                "/machine:x64",
                "/nodefaultlib",
                &format!("/opt:{opt},noicf"),
                "/include:coverage_anchor",
                input,
            ]));
            let image = t.path(&out);
            let (target, _) = pe_section(&image, b".target");
            assert_eq!(export_rva(&image, "__sanitizer_cov_trace_pc_guard_dll"), target + 4, "{out}");
            let exports = bald_test_support_pe::pe::readobj(&["--coff-exports"], &image);
            assert_eq!(exports.matches("Export {").count(), 1, "{out}: {exports}");
            let dead = bald_test_support_pe::pe::readobj(&["--sections"], &image).contains("Name: .dead ");
            assert_eq!(dead, opt == "noref", "{out}");
        }
    }
}
