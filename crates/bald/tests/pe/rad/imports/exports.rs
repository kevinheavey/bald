use std::fmt::Write;
use std::fs;
use std::process::Command;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff_archive::{Archive, Member, parse_short_import};
use bald_test_support_base::bald_executable;
use bald_test_support_pe::pe::{P, assert_ok, has, pe_data_directory, pe_section, run, run_err, stderr};

use super::{at_rva, c_string, named_exports};
use crate::coff::{CODE, Section, Symbol, X64, archive, console, entry, link, write};
use crate::image::optional_header;

#[test]
fn overflow_export_ordinals() {
    let t = P::new();
    let names: Vec<_> = (0..=u16::MAX).map(|i| format!("foo_{i}")).collect();
    let symbols: Vec<_> = names.iter().map(|name| Symbol::external(name, 1, 0)).collect();
    let input = write(&t, "test.obj", X64, &[Section::new(".text", b"\xc3", CODE)], &symbols);
    // RAD starts with @0, which Bald rejects during parsing. Leave the last
    // export unnumbered so the linker must exhaust all 65535 usable ordinals.
    let mut rsp = String::new();
    for ordinal in 1..=u16::MAX {
        writeln!(rsp, "/export:foo_{ordinal},@{ordinal},NONAME").unwrap();
    }
    rsp.push_str("/export:foo_0\n");
    fs::write(t.path("exports.rsp"), rsp).unwrap();
    let error = run_err(link(&t, "overflow.dll").args(["/dll", "/noentry", "@exports.rsp"]).arg(input));
    assert!(error.contains("no PE export ordinals remain"), "{error}");
    assert!(!t.path("overflow.dll").exists());
}

#[test]
fn force_missing_export() {
    let t = P::new();
    let output =
        link(&t, "forced.dll").args(["/force", "/dll", "/noentry", "/export:foo"]).arg(entry(&t)).output().unwrap();
    assert_ok(&output);
    let warning = stderr(&output);
    assert!(warning.contains("warning: undefined symbol `foo`"), "{warning}");
    let dll = t.path("forced.dll");
    let bytes = fs::read(&dll).unwrap();
    let exports = named_exports(&bytes, at_rva(&bytes, pe_data_directory(&dll, 0).0));
    // /force resolves the missing symbol to VA zero. The EAT stores a 32-bit RVA.
    let base = Le::get_at::<u64>(&bytes, optional_header(&bytes) + 24);
    assert_eq!(exports[b"foo".as_slice()].wrapping_add(base as u32), 0);
}

#[test]
fn basic_librarian_test() {
    let t = P::new();
    let input = write(
        &t,
        "test.obj",
        X64,
        &[Section::new(".text", b"foobar", CODE)],
        &[Symbol::external("foobar", 1, 0).function()],
    );
    // /lib must be first. Bald directs callers to a separate librarian.
    let error = run_err(Command::new(bald_executable()).current_dir(t.dir.path()).args([
        "-flavor",
        "link",
        "/lib",
        "test.obj",
        "/out:test.lib",
    ]));
    assert!(error.contains("use llvm-lib"), "{error}");
    assert!(!t.path("test.lib").exists());
    if has("llvm-lib") {
        run(Command::new("llvm-lib").current_dir(t.dir.path()).args(["test.obj", "/out:test.lib"]));
    } else {
        archive(&t, "test.lib", &[("test.obj", &fs::read(input).unwrap(), &["foobar"])], true);
    }
    run(console(&t, "a.exe").args(["/include:foobar", "/export:foobar", "test.lib"]).arg(entry(&t)));
    let exe = t.path("a.exe");
    let bytes = fs::read(&exe).unwrap();
    let directory = at_rva(&bytes, pe_data_directory(&exe, 0).0);
    assert_eq!(Le::get_at::<u32>(directory, 20), 1);
    let exports = named_exports(&bytes, directory);
    assert_eq!(exports.len(), 1);
    assert_eq!(&at_rva(&bytes, exports[b"foobar".as_slice()])[..6], b"foobar");
}

#[test]
fn ambiguous_export() {
    let t = P::new();
    let input = write(
        &t,
        "test.obj",
        X64,
        &[Section::new(".exptest", b"\xc3\x90\xc3", CODE)],
        &[Symbol::external("foo", 1, 0), Symbol::external("bar", 1, 2)],
    );
    let command = |first: &str, second: &str| {
        let mut cmd = link(&t, "test.dll");
        cmd.arg(&input)
            .args(["/dll", "/noentry", "/nodefaultlib", "/opt:ref", "/opt:noicf", "/implib:test.lib"])
            .arg(format!("/export:{first}"))
            .arg(format!("/export:{second}"));
        cmd
    };
    // Bald checks ordinal collisions before merging duplicate command-line exports.
    for (first, second) in [
        ("foo,@3", "foo,@3"),
        ("foo,@3", "foo,@3,NONAME"),
        ("foo,@3,NONAME", "foo,@3"),
        ("foo,@3,NONAME", "foo,@3,NONAME"),
    ] {
        let error = run_err(&mut command(first, second));
        assert!(error.contains("requests ordinal 3 more than once"), "{error}");
    }
    let error = run_err(&mut command("foo", "foo,@0"));
    assert!(error.contains("ordinal must be from 1 through 65535"), "{error}");

    // A forwarder overrides a local definition. Distinct targets merge
    // silently, while conflicting flags on the same target produce a warning.
    let sleep = "foo=KERNEL32.Sleep";
    let load = "foo=KERNEL32.LoadModule";
    for (first, second, winner, warn) in [
        ("foo", "foo", "foo", false),
        ("foo", "foo=bar", "foo", false),
        ("foo=bar", "foo", "foo=bar", false),
        ("foo", sleep, sleep, false),
        (sleep, "foo", sleep, false),
        (sleep, load, sleep, false),
        (load, sleep, load, false),
        (sleep, sleep, sleep, false),
        ("foo", "foo,PRIVATE", "foo", true),
        ("foo,PRIVATE", "foo", "foo,PRIVATE", true),
        ("foo,PRIVATE", "foo,PRIVATE", "foo,PRIVATE", false),
        ("foo", "foo,DATA", "foo", true),
        ("foo,DATA", "foo", "foo,DATA", true),
        ("foo,DATA", "foo,DATA", "foo,DATA", false),
        ("foo", "foo,@3", "foo", true),
        ("foo,@3", "foo", "foo,@3", true),
        ("foo,@4", "foo,@3", "foo,@4", true),
        ("foo,@3", "foo,@4", "foo,@3", true),
        // Exercise a successful NONAME merge without repeating an ordinal.
        ("foo,@3,NONAME", "foo", "foo,@3,NONAME", true),
    ] {
        let output = command(first, second).output().unwrap();
        assert_ok(&output);
        let warnings = stderr(&output);
        assert_eq!(warnings.lines().count(), usize::from(warn), "{first} {second}: {warnings}");
        if warn {
            assert!(
                warnings.contains("export `foo` specified multiple times; using the first specification"),
                "{warnings}"
            );
        }
        let dll = t.path("test.dll");
        let bytes = fs::read(&dll).unwrap();
        let (rva, size) = pe_data_directory(&dll, 0);
        let dir = at_rva(&bytes, rva);
        let ordinal = match winner {
            "foo,@3" | "foo,@3,NONAME" => 3,
            "foo,@4" => 4,
            _ => 1,
        };
        assert_eq!(Le::get_at::<u32>(dir, 16), ordinal);
        assert_eq!(Le::get_at::<u32>(dir, 20), 1);
        let target = Le::get_at::<u32>(at_rva(&bytes, Le::get_at::<u32>(dir, 28)), 0);
        let noname = winner.ends_with(",NONAME");
        assert_eq!(Le::get_at::<u32>(dir, 24), u32::from(!noname));
        if !noname {
            assert_eq!(named_exports(&bytes, dir)[b"foo".as_slice()], target);
        }
        if let Some(forwarder) = winner.strip_prefix("foo=").filter(|s| s.contains('.')) {
            assert!((rva..rva + size).contains(&target));
            assert_eq!(c_string(at_rva(&bytes, target)), forwarder.as_bytes());
        } else {
            assert_eq!(u64::from(target), pe_section(&dll, b".exptest").0 + if winner == "foo=bar" { 2 } else { 0 });
        }

        let lib = fs::read(t.path("test.lib")).unwrap();
        let archive = Archive::parse_serial(&lib).unwrap();
        let imports: Vec<_> = archive
            .members
            .iter()
            .filter_map(|(_, member)| match member {
                Member::Import(data) => Some(parse_short_import(data).unwrap()),
                Member::Coff(_) | Member::Thin(_) | Member::Meta => None,
            })
            .collect();
        assert_eq!(imports.len(), usize::from(winner != "foo,PRIVATE"));
        if let Some(import) = imports.first() {
            assert_eq!(import.name, "foo");
            assert_eq!(import.machine, X64);
            assert_eq!(import.import_type, u16::from(winner == "foo,DATA"));
            assert_eq!(import.ordinal(), noname.then_some(ordinal as u16));
        }
    }
}
