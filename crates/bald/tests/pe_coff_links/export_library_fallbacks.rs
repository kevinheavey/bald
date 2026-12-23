//! Exports of names that libraries define weakly, or offer as fallbacks,
//! load what lld-link loads, with and without LTO.
use crate::lld_link_discard_and_export_all::{compile, lld_link};
use crate::lld_link_fixture::{ARCHES, Arch, Fixture, Image, LINKERS, Linker};
use std::path::PathBuf;

fn object(f: &Fixture, name: &str, source: &str, arch: Arch, flags: &[&str]) -> PathBuf {
    let target = format!("{}-pc-windows-msvc", arch.name());
    compile(f, name, source, &target, &[&["-fno-builtin"], flags].concat())
}

fn link(f: &Fixture, linker: Linker, inputs: &[&PathBuf], flags: &[&str]) -> Image {
    let output = lld_link(f, linker, inputs, &[&["/dll", "/noentry"], flags].concat());
    assert!(output.status.success(), "{linker:?} {flags:?}: {}", String::from_utf8_lossy(&output.stderr));
    Image::read(&f.path("out.exe"))
}

fn library(f: &Fixture, object: PathBuf) -> PathBuf {
    let library = object.with_extension("lib");
    f.tool("llvm-ar", &["rcs".as_ref(), library.as_os_str(), object.as_os_str()]);
    library
}

/// `mov eax, 42` or `mov w0, #42`.
fn strong(arch: Arch) -> &'static [u8] {
    if arch == Arch::Arm64 { &[0x40, 0x05, 0x80, 0x52] } else { &[0xb8, 42, 0, 0, 0] }
}

/// A native library member kept from before code generation is not part of
/// the link until something selects it again: its weak names do not satisfy an
/// export. Bald compiled the bitcode forever, or took a weak definition where
/// another library has a strong one.
#[test]
fn weak_library_exports_settle_with_lto() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    for arch in ARCHES {
        let c = |name: &str, source: &str, flags: &[&str]| object(&f, name, source, arch, flags);
        let bitcode = c("ir", "int start(void) { return 0; }\n", &["-flto"]);
        let weak = c("weak", "__attribute__((weak)) int wk(void) { return 4; }\n", &[]);
        let weak = library(&f, weak);
        let api = "int fallback(void) { return 7; }
            __attribute__((weak, alias(\"fallback\"))) int hook(void); int api(void) { return hook(); }\n";
        let api = library(&f, c("api", api, &[]));
        let hook = library(&f, c("hook", "int hook(void) { return 42; }\n", &[]));
        for linker in LINKERS {
            let dll = ["/export:wk"];
            link(&f, linker, &[&bitcode, &weak], &dll);
            let dll = ["/export:api", "/export:hook"];
            let image = link(&f, linker, &[&bitcode, &hook, &api], &dll);
            let strong = strong(arch);
            let text = image.section(b".text");
            assert!(text.windows(strong.len()).any(|code| code == strong), "{linker:?} {arch:?}");
        }
    }
}

#[test]
fn exported_fallbacks_load_from_libraries_only_if_needed() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    for arch in ARCHES {
        let prefix = arch.prefix();
        let c = |name: &str, source: &str| object(&f, name, source, arch, &[]);
        let main = c("main", "int extra(void) { return 1; }\n");
        let fallback = library(&f, c("fallback", "int fallback(void) { return 50; }\n"));
        let real = library(&f, c("real", "int real(void) { return 3; }\n"));
        let unused = c("unused", "int extra(void) { return 9; } int unused(void) { return 0; }\n");
        let unused = library(&f, unused);
        for linker in LINKERS {
            let alias = format!("/alternatename:{prefix}zz={prefix}fallback");
            link(&f, linker, &[&main, &fallback], &["/export:zz", &alias]);
            // The library's own definition wins, so the fallback, which
            // defines `extra` again, stays out.
            let alias = format!("/alternatename:{prefix}real={prefix}unused");
            link(&f, linker, &[&main, &real, &unused], &["/export:real", &alias]);
        }
    }
}

/// The library members of `image`'s map, in the order their code lies.
fn members(f: &Fixture) -> Vec<String> {
    let map = std::fs::read_to_string(f.path("out.map")).unwrap();
    let mut members: Vec<String> = map
        .lines()
        .filter(|line| line.starts_with(" 0001:"))
        .filter_map(|line| line.rsplit_once(' ')?.1.rsplit_once(':')?.1.strip_suffix(".o").map(str::to_owned))
        .collect();
    members.dedup();
    members
}

/// An export or entry point that /includeoptional names too keeps its place.
#[test]
fn optional_names_that_are_also_roots_load_in_the_roots_order() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    let c = |name: &str, source: &str| object(&f, name, source, Arch::X64, &[]);
    let main = c("main", "__declspec(dllexport) int main_export(void) { return 1; }\n");
    let first = library(&f, c("first", "int first(void) { return 2; }\n"));
    let second = library(&f, c("second", "int second(void) { return 3; }\n"));
    for linker in LINKERS {
        let flags = ["/export:first", "/export:second", "/includeoptional:first", "/map:out.map", "/opt:noref"];
        link(&f, linker, &[&main, &second, &first], &flags);
        assert_eq!(members(&f), ["first", "second"], "{linker:?}");
        let flags = ["/entry:second", "/export:first", "/includeoptional:second", "/map:out.map", "/opt:noref"];
        let output = lld_link(&f, linker, &[&main, &first, &second], &[&flags[..], &["/dll"]].concat());
        assert!(output.status.success(), "{linker:?}: {}", String::from_utf8_lossy(&output.stderr));
        assert_eq!(members(&f), ["second", "first"], "{linker:?}");
    }
}

/// Members loaded before code generation stay in the link in their order,
/// even if LTO removes the only reference to one, or refers to them in
/// another order: their initializers still run.
#[test]
fn members_loaded_before_lto_stay_in_order() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    let native = |name: &str| {
        let source = format!(
            "int log_{name}; static void run(void) {{ log_{name} = 1; }}\n#pragma section(\".CRT$XCU\", long, read)\n\
             __declspec(allocate(\".CRT$XCU\")) void (*init_{name})(void) = run; int {name}(void) {{ return 0; }}\n"
        );
        library(&f, object(&f, name, &source, Arch::X64, &[]))
    };
    let main = object(&f, "main", "int user(void); int start(void) { return user(); }\n", Arch::X64, &[]);
    let (one, two) = (native("one"), native("two"));
    let user = [
        // The reference to `one` goes at LTO time.
        "int never(void); int one(void); int two(void); int user(void) { return never() ? one() : two(); }\n",
        // The exports load in another order than the generated code refers to them.
        "int never(void); int one(void); int two(void); __declspec(noinline) int more(int a) { return a + two(); }\n\
         int user(void) { return one() + more(never() + 3); }\n",
    ];
    for lto in ["-flto", "-flto=thin"] {
        let never = library(&f, object(&f, "never", "int never(void) { return 0; }\n", Arch::X64, &[lto]));
        for (case, source) in user.iter().enumerate() {
            let user = library(&f, object(&f, "user", source, Arch::X64, &[lto]));
            let [bald, lld] = LINKERS.map(|linker| {
                let flags = ["/entry:start", "/subsystem:console", "/export:two", "/map:out.map"];
                let inputs = [&main, &user, &never, &one, &two];
                let output = lld_link(&f, linker, &inputs, &flags);
                assert!(output.status.success(), "{linker:?}: {}", String::from_utf8_lossy(&output.stderr));
                let table = Image::read(&f.path("out.exe")).section(b".CRT").len();
                (table, members(&f))
            });
            assert_eq!(bald, lld, "{lto} {case}");
            assert!(bald.0 >= 16, "both initializers stay: {lto} {case}");
        }
    }
}

/// An export is looked up with the entry point, before the entry point's
/// member shows that it has a weak definition of the name.
#[test]
fn exports_find_a_strong_definition_beside_the_entry_points_weak_one() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    for arch in ARCHES {
        let c = |name: &str, source: &str| object(&f, name, source, arch, &[]);
        let main = c("main", "int unrelated(void) { return 1; }\n");
        let entry = "int start(void) { return 0; } __attribute__((weak)) int hook(void) { return 7; }\n";
        let entry = library(&f, c("entry", entry));
        let hook = library(&f, c("hook", "int hook(void) { return 42; }\n"));
        for linker in LINKERS {
            let flags = ["/entry:start", "/subsystem:console", "/export:hook", "/opt:noref"];
            let output = lld_link(&f, linker, &[&main, &hook, &entry], &flags);
            assert!(output.status.success(), "{linker:?}: {}", String::from_utf8_lossy(&output.stderr));
            let image = Image::read(&f.path("out.exe"));
            assert_eq!(image.exported_code(strong(arch).len()), strong(arch), "{linker:?} {arch:?}");
        }
    }
}
