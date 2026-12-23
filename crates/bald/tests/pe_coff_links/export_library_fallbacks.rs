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
            // `mov eax, 42` or `mov w0, #42`.
            let strong: &[u8] = if arch == Arch::Arm64 { &[0x40, 0x05, 0x80, 0x52] } else { &[0xb8, 42, 0, 0, 0] };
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
