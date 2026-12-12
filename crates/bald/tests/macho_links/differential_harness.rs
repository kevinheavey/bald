#![cfg(any(target_os = "linux", windows))]
use crate::support::{macos11_compiler, system_tbd};
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::uncached;
use bald_test_support_lld::{Flavor, reference_lld_path};
use bald_test_support_macho::image::{read_at_vmaddr, section, symbol_table};
use bald_test_support_macho::macho::{Md, have_tools};
use bald_test_support_macho::tbd::TARGETS;
use std::path::{Path, PathBuf};
use std::process::Command;

pub(super) const HOST: &str = "int s[1] = {900};\nint main(void) { return 0; }\n";
pub(super) const ENTRY: &str = "extern int s[];\nint entry(void) { return s[0]; }\n";

pub(super) fn ld64_fixture() -> Option<(Md, PathBuf, PathBuf)> {
    let reference = reference_lld_path(Flavor::Ld64Lld);
    if !have_tools() || !reference.is_file() {
        return bald_test_support_base::skip("clang/llvm tools or ld64.lld 23 missing");
    }
    let t = Md::new();
    let system = system_tbd(&t);
    Some((t, reference, system))
}

/// A one-library TAPI v4 stub exporting `_s`, strongly or as a weak definition.
pub(super) fn tbd_exporting_s(t: &Md, name: &str, weak: bool) -> PathBuf {
    let path = t.path(&format!("lib{name}.tbd"));
    let key = if weak { "weak-symbols" } else { "symbols" };
    std::fs::write(
        &path,
        format!(
            "--- !tapi-tbd\ntbd-version: 4\ntargets: {TARGETS}\ninstall-name: '@rpath/lib{name}.dylib'\n\
             exports:\n  - targets: {TARGETS}\n    {key}: [ _s ]\n...\n"
        ),
    )
    .unwrap();
    path
}

/// Links `inputs` for `arch` with `linker` into `out`, panicking on failure.
pub(super) fn link(
    linker: &Path,
    arch: &str,
    platform: &str,
    out: &Path,
    inputs: &[&Path],
    extra: &[&str],
    what: &str,
) {
    uncached(linker)
        .args(["-arch", arch, "-platform_version", "macos", platform, platform])
        .args(extra)
        .arg("-o")
        .arg(out)
        .args(inputs)
        .checked_as(what);
}

/// ld64.lld (LLD 18 and 23, `config->emitInitOffsets = emitChainedFixups ||
/// -init_offsets`) and Apple's ld64 store an image's initializers as
/// `__TEXT,__init_offsets` (32-bit offsets, no fixups) whenever the image uses
/// chained fixups: with `-fixup_chains`, or by default for a macOS 13 arm64 or
/// x86-64 target.
#[test]
fn ld64_chained_fixups_store_initializers_as_init_offsets() {
    let Some((t, reference, system)) = ld64_fixture() else { return };
    let src = "int printf(const char *, ...);\nint s[1] = {101};\n\
               __attribute__((constructor)) static void ctor1(void) { printf(\"C1 %d\\n\", s[0]); }\n\
               int main(void) { return s[0]; }\n";
    let bald = bald_executable();
    let mut wrong = Vec::new();
    for arch in ["arm64", "x86_64"] {
        let cc = macos11_compiler(&t, arch);
        let obj = cc(&format!("main-{arch}.c"), src, &["-O1"]);
        for (label, platform, extra) in
            [("-fixup_chains", "11.0", &["-fixup_chains"][..]), ("macos 13 default", "13.0", &[][..])]
        {
            let mut seen = Vec::new();
            for (who, linker) in [("lld", &reference), ("bald", &bald)] {
                let out = t.path(&format!("{arch}-{platform}.{who}"));
                link(linker, arch, platform, &out, &[&obj, &system], extra, &format!("{who} {arch} {label}"));
                let image = std::fs::read(&out).unwrap();
                seen.push((section(&image, "__init_offsets").is_some(), section(&image, "__mod_init_func").is_some()));
            }
            assert_eq!(seen[0], (true, false), "ld64.lld 23 {arch} {label} no longer writes __init_offsets");
            if seen[1] != seen[0] {
                wrong.push(format!("{arch} {label}: __init_offsets={} __mod_init_func={}", seen[1].0, seen[1].1));
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "bald keeps a __mod_init_func pointer table in chained-fixup images:\n{}",
        wrong.join("\n")
    );
}

/// ld64.lld (LLD 18 and 23) reads the `-bundle_loader` executable as a
/// dylib-like input that clang's driver passes before the objects and
/// libraries, so the host's export satisfies the bundle's reference to `_s` and
/// the archive member is never loaded: the bundle binds `_s` to the main
/// executable (ordinal -1) and shares the host's variable.
#[test]
fn ld64_bundle_loader_definition_is_not_replaced_by_an_archive_member() {
    let Some((t, reference, system)) = ld64_fixture() else { return };
    let bald = bald_executable();
    let mut wrong = Vec::new();
    for arch in ["arm64", "x86_64"] {
        let cc = macos11_compiler(&t, arch);
        let host_o = cc(&format!("host-{arch}.c"), HOST, &["-O1"]);
        let plugin = cc(&format!("plugin-{arch}.c"), ENTRY, &["-O1"]);
        let member = cc(&format!("helper-{arch}.c"), "int s[1] = {101};\n", &["-O1"]);
        let archive = t.path(&format!("libhelper-{arch}.a"));
        Command::new("llvm-ar").arg("rcs").arg(&archive).arg(&member).checked_output();
        let host = t.path(&format!("host-{arch}"));
        link(&reference, arch, "11.0", &host, &[&host_o, &system], &[], "lld host");
        let host_arg = host.to_str().unwrap();
        let mut defines = Vec::new();
        for (who, linker) in [("lld", &reference), ("bald", &bald)] {
            let out = t.path(&format!("plugin-{arch}.{who}"));
            link(
                linker,
                arch,
                "11.0",
                &out,
                &[&plugin, &archive, &system],
                &["-bundle", "-bundle_loader", host_arg],
                &format!("{who} {arch}"),
            );
            let image = std::fs::read(&out).unwrap();
            defines.push(symbol_table(&image).iter().any(|s| s.name == "_s" && s.n_type & 0x0e == 0x0e));
        }
        assert!(!defines[0], "ld64.lld 23 {arch} now loads the archive member");
        if defines[1] {
            wrong.push(arch);
        }
    }
    assert!(wrong.is_empty(), "bald defines _s from the archive instead of binding to the bundle loader: {wrong:?}");
}

/// ld64.lld (18 and 23) loads archives in command-line order: when it reaches
/// `libhelper.a`, `_s` is still undefined (only main.o has been read), so the member
/// defining `_s = 101` (and its initializer) is loaded; the later object's weak `_s =
/// 202` then loses to the member's strong definition. Same with a later COMMON (`int
/// s[1];` with -fcommon), which then zero-fills `_s`.
#[test]
fn ld64_archive_member_is_extracted_before_a_later_bitcode_definition() {
    let Some((t, reference, system)) = ld64_fixture() else { return };
    let bald = bald_executable();
    let strong = 101u32.to_le_bytes();
    let mut wrong = Vec::new();
    for arch in ["arm64", "x86_64"] {
        let cc = macos11_compiler(&t, arch);
        let main_src = "extern int s[];\nint main(void) { return s[0]; }\n";
        let main = cc(&format!("main-{arch}.c"), main_src, &["-O1"]);
        let thin_main = cc(&format!("thinmain-{arch}.c"), main_src, &["-O1", "-flto=thin"]);
        for (main_mode, member_mode, later_mode) in
            [("", "", "-flto"), ("", "", "-flto=thin"), ("", "-flto=thin", ""), ("-flto=thin", "", "")]
        {
            let label = format!("{arch} main{main_mode} member{member_mode} later{later_mode}");
            let tag = label.replace([' ', '='], "_");
            let main = if main_mode.is_empty() { &main } else { &thin_main };
            let mut flags = vec!["-O1"];
            if !member_mode.is_empty() {
                flags.push(member_mode);
            }
            let member = cc(&format!("helper{tag}.c"), "int s[1] = {101};\n", &flags);
            let archive = t.path(&format!("libhelper{tag}.a"));
            Command::new("llvm-ar").arg("rcs").arg(&archive).arg(&member).checked_output();
            let mut flags = vec!["-O1"];
            if !later_mode.is_empty() {
                flags.push(later_mode);
            }
            let later = cc(&format!("later{tag}.c"), "__attribute__((weak)) int s[1] = {202};\n", &flags);
            let mut values = Vec::new();
            for (who, linker) in [("lld", &reference), ("bald", &bald)] {
                let out = t.path(&format!("{tag}.{who}"));
                link(linker, arch, "11.0", &out, &[main, &archive, &later, &system], &[], &format!("{who} {label}"));
                let image = std::fs::read(&out).unwrap();
                let sym = symbol_table(&image).into_iter().find(|s| s.name == "_s" && s.n_type & 0x0e == 0x0e);
                let value = sym.and_then(|s| read_at_vmaddr(&image, s.n_value, 4));
                values.push(value.is_some_and(|v| v == strong));
            }
            assert!(values[0], "ld64.lld 23 {label} no longer takes the archive member's _s");
            if !values[1] {
                wrong.push(label);
            }
        }
    }
    assert!(wrong.is_empty(), "bald keeps the archive member out for a later definition:\n{}", wrong.join("\n"));
}

/// ld64.lld 23 binds `_s` to the first dylib (strong) and re-exports it from
/// there with a plain `EXPORT_SYMBOL_FLAGS_REEXPORT` entry; the image has no
/// weak definitions, so no `MH_WEAK_DEFINES`/`MH_BINDS_TO_WEAK`.
#[test]
fn ld64_reexported_export_list_symbol_takes_weakness_from_the_dylib_it_binds_to() {
    let Some((t, reference, system)) = ld64_fixture() else { return };
    let first = tbd_exporting_s(&t, "first", false);
    let second = tbd_exporting_s(&t, "second", true);
    let bald = bald_executable();
    let mut wrong = Vec::new();
    for arch in ["arm64", "x86_64"] {
        let cc = macos11_compiler(&t, arch);
        let main = cc(&format!("entry-{arch}.c"), ENTRY, &["-O1"]);
        let mut flags = Vec::new();
        for (who, linker) in [("lld", &reference), ("bald", &bald)] {
            let out = t.path(&format!("libout-{arch}.{who}.dylib"));
            let extra = [
                "-dylib",
                "-install_name",
                "@rpath/libout.dylib",
                "-exported_symbol",
                "_s",
                "-exported_symbol",
                "_entry",
            ];
            link(linker, arch, "11.0", &out, &[&main, &first, &second, &system], &extra, &format!("{who} {arch}"));
            let image = std::fs::read(&out).unwrap();
            flags.push(u32::from_le_bytes(image[24..28].try_into().unwrap()) & 0x18000);
        }
        assert_eq!(flags[0], 0, "ld64.lld 23 {arch} now marks the image MH_WEAK_DEFINES/MH_BINDS_TO_WEAK");
        if flags[1] != 0 {
            wrong.push(format!("{arch}: flags {:#x}", flags[1]));
        }
    }
    assert!(
        wrong.is_empty(),
        "bald marks the strong re-export weak (MH_WEAK_DEFINES 0x8000 / MH_BINDS_TO_WEAK 0x10000):\n{}",
        wrong.join("\n")
    );
}

#[test]
fn ld64_weak_hidden_native_copy_does_not_hide_a_bitcode_default_copy() {
    let Some((t, reference, system)) = ld64_fixture() else { return };
    let bald = bald_executable();
    let mut wrong = Vec::new();
    for arch in ["arm64", "x86_64"] {
        let cc = macos11_compiler(&t, arch);
        let user = cc(&format!("user-{arch}.c"), ENTRY, &["-O1"]);
        let hidden = cc(
            &format!("hidden-{arch}.c"),
            "__attribute__((weak, visibility(\"hidden\"))) int s[1] = {1};\nint hidden_user(void) { return s[0]; }\n",
            &["-O1"],
        );
        for mode in ["-flto", "-flto=thin"] {
            let label = format!("{arch}{mode}");
            let tag = label.replace('=', "_");
            let visible = cc(
                &format!("visible{tag}.c"),
                "__attribute__((weak)) int s[1] = {2};\nint visible_user(void) { return s[0]; }\n",
                &["-O1", mode],
            );
            let mut exported = Vec::new();
            for (who, linker) in [("lld", &reference), ("bald", &bald)] {
                let out = t.path(&format!("lib{tag}.{who}.dylib"));
                link(
                    linker,
                    arch,
                    "11.0",
                    &out,
                    &[&user, &hidden, &visible, &system],
                    &["-dylib", "-install_name", "@rpath/libout.dylib"],
                    &format!("{who} {label}"),
                );
                let image = std::fs::read(&out).unwrap();
                exported.push(
                    symbol_table(&image)
                        .iter()
                        .any(|s| s.name == "_s" && s.n_type & 0x0e == 0x0e && s.n_type & 0x11 == 0x01),
                );
            }
            assert!(exported[0], "ld64.lld 23 {label} no longer exports the coalesced weak _s");
            if !exported[1] {
                wrong.push(label);
            }
        }
    }
    assert!(wrong.is_empty(), "bald makes the coalesced weak _s private_extern: {wrong:?}");
}
