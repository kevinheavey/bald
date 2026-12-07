//! i386 name decoration in order files and LTO exports, against lld-link.

use crate::lld_link_fixture::ARCHES;
use crate::lld_link_fixture::Arch;
use crate::lld_link_fixture::Fixture;
use crate::lld_link_fixture::LINKERS;
use crate::lld_link_fixture::available;

#[test]
fn order_file_diagnostics_use_the_same_i386_names_as_layout() {
    if !available(&[]) {
        return;
    }
    let f = Fixture::new();
    std::fs::write(f.path("order.txt"), "bar\nfoo\n@fast@4\n?cpp@@YAXXZ\nvec@@4\nabsent\n").unwrap();
    for arch in [Arch::I386, Arch::X64] {
        let prefix = arch.prefix();
        let names =
            [format!("{prefix}foo"), format!("{prefix}bar"), "@fast@4".into(), "?cpp@@YAXXZ".into(), "vec@@4".into()];
        let source: String = names
            .iter()
            .enumerate()
            .map(|(i, name)| {
                format!(
                    ".section .text,\"xr\",discard,\"{name}\"\n.globl \"{name}\"\n\"{name}\":mov ${},%eax\nret\n",
                    i + 10
                )
            })
            .collect();
        let entry = f.entry(arch, &source);
        for mingw in [&[][..], &["/lldmingw"]] {
            for linker in LINKERS {
                let flags = [&["/opt:noref,noicf", "/order:@order.txt"][..], mingw].concat();
                let (image, stderr) = f.link(linker, "ordered", &[&entry], &flags);
                assert_eq!(&image.section(b".text")[..6], b"\xb8\x0b\0\0\0\xc3", "{arch:?} {linker:?} {mingw:?}");
                assert_eq!(stderr.to_lowercase().matches("lnk4037").count(), 1, "{stderr}");
                assert!(stderr.contains("absent"), "{stderr}");
            }
        }
    }
}

fn bitcode(f: &Fixture, name: &str, source: &str, arch: Arch, mode: &str) -> std::path::PathBuf {
    let path = f.path(name);
    std::fs::write(&path, source).unwrap();
    let object = path.with_extension("bc");
    let target = format!("{}-pc-windows-msvc", arch.name());
    let (path, object_arg) = (path.to_str().unwrap(), object.to_str().unwrap());
    f.tool("clang", &["-target", &target, mode, "-O2", "-c", path, "-o", object_arg]);
    object
}

#[test]
fn lto_exports_keep_decorated_definitions() {
    if !available(&[]) {
        return;
    }
    let f = Fixture::new();
    std::fs::write(f.path("exports.def"), "EXPORTS\n  foo\n").unwrap();
    for arch in ARCHES {
        let entry = f.entry(arch, "");
        let conventions: &[&str] =
            if arch == Arch::I386 { &["", "__stdcall", "__fastcall", "__vectorcall"] } else { &[""] };
        let expected: &[u8] =
            if arch == Arch::Arm64 { b"\xa0\x04\x80\x52\xc0\x03\x5f\xd6" } else { b"\xb8\x25\0\0\0\xc3" };
        for mode in ["-flto", "-flto=thin"] {
            for &convention in conventions {
                // A .drectve export already names its COFF symbol.
                let target = match convention {
                    "" => "?foo@@YAHXZ",
                    "__stdcall" => "_foo@0",
                    "__fastcall" => "@foo@0",
                    _ => "foo@@0",
                };
                let name = if convention.is_empty() { "exported.cpp" } else { "exported.c" };
                for route in ["command", "def", "directive", "archive"] {
                    let pragma = if route == "directive" {
                        format!("#pragma comment(linker,\"/export:{target}\")\n")
                    } else {
                        String::new()
                    };
                    let mut input =
                        bitcode(&f, name, &format!("{pragma}int {convention} foo(void){{return 37;}}"), arch, mode);
                    let flags: &[&str] = match route {
                        "def" => &["/def:exports.def"],
                        "directive" => &[],
                        _ => &["/export:foo"],
                    };
                    if route == "archive" {
                        let library = f.path("exported.lib");
                        let _ = std::fs::remove_file(&library);
                        f.tool("llvm-ar", &[std::path::Path::new("rcs"), &library, &input]);
                        input = library;
                    }
                    for linker in LINKERS {
                        let (image, _) = f.link(linker, "export-ir", &[&entry, &input], flags);
                        assert_eq!(
                            image.exported_code(expected.len()),
                            expected,
                            "{arch:?} {mode} {convention} {route} {linker:?}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn lto_force_multiple_keeps_the_first_strong_definition() {
    if !available(&[]) {
        return;
    }
    let f = Fixture::new();
    for arch in [Arch::I386, Arch::X64] {
        let entry = f.entry(arch, "");
        for mode in ["-flto", "-flto=thin"] {
            let providers = [31, 73].map(|value| {
                bitcode(&f, &format!("provider-{value}.c"), &format!("int foo(void){{return {value};}}"), arch, mode)
            });
            for linker in LINKERS {
                let stderr =
                    f.link_fails(linker, "duplicate-ir", &[&entry, &providers[0], &providers[1]], &["/export:foo"]);
                assert!(stderr.contains("duplicate"), "{stderr}");
                for (order, value) in [([0, 1], 31u32), ([1, 0], 73)] {
                    let inputs = [&entry, &providers[order[0]], &providers[order[1]]];
                    let (image, stderr) = f.link(linker, "duplicate-ir", &inputs, &["/export:foo", "/force:multiple"]);
                    assert!(stderr.contains("duplicate"), "{stderr}");
                    let expected = [&[0xb8][..], &value.to_le_bytes(), &[0xc3]].concat();
                    assert_eq!(image.exported_code(6), expected, "{arch:?} {mode} {linker:?} {value}");
                }
            }
        }
    }
}

/// lld-link's findMangle(): an x64 `/entry` with no plain definition takes a
/// C++ function of its name, from the command line or a library's index.
/// Among several, lld-link takes its symbol table's hash order; Bald the
/// command line's first, then the library's.
#[test]
fn entry_takes_a_cpp_function_of_its_name() {
    if !available(&[]) {
        return;
    }
    let f = Fixture::new();
    let function = |name: &str, value: u8| {
        format!(
            ".globl \"{name}\"
\"{name}\":
movl ${value}, %eax
ret
"
        )
    };
    let first = f.cc(
        "first",
        &format!(
            ".text
{}{}",
            function("?start@@YAHXZ", 1),
            function("?both@@YAHXZ", 4)
        ),
        Arch::X64,
    );
    let member = f.cc(
        "member",
        &format!(
            ".text
{}{}",
            function("?only@@YAHXZ", 3),
            function("?both@@YAXXZ", 5)
        ),
        Arch::X64,
    );
    let library = f.path("member.lib");
    f.tool("llvm-ar", &[std::path::Path::new("rcs"), &library, &member]);
    let entered = |linker, entry: &str| {
        let out = f.path(&format!("{entry}-{linker:?}.exe"));
        let output = f
            .command(linker)
            .args([format!("/entry:{entry}"), "/subsystem:console".into(), "/nodefaultlib".into()])
            .arg(format!("/out:{}", out.display()))
            .args([&first, &library])
            .output()
            .unwrap();
        assert!(output.status.success(), "{linker:?} {entry}: {}", String::from_utf8_lossy(&output.stderr));
        let image = crate::lld_link_fixture::Image::read(&out);
        image.bytes(image.entry, 5)[1]
    };
    for linker in LINKERS {
        assert_eq!(entered(linker, "start"), 1, "{linker:?}");
        assert_eq!(entered(linker, "only"), 3, "{linker:?}");
    }
    assert_eq!(entered(crate::lld_link_fixture::Linker::Bald, "both"), 4);
}
