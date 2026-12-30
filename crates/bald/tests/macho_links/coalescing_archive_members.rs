#![cfg(any(target_os = "linux", windows))]
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use bald_test_support_base::bald_executable;
use bald_test_support_lld::{Flavor, reference_lld_path};
use bald_test_support_macho::image::{read_at_vmaddr, section, symbol_table};
use bald_test_support_macho::macho::{Md, assert_success};

fn link(program: &Path, arch: &str, root: &Path, out: &Path, inputs: &[&str], cache: bool) -> Output {
    Command::new(program)
        .env("BALD_CACHE", if cache { root.join("link-cache") } else { PathBuf::from("0") })
        .args(["-arch", arch, "-platform_version", "macos", "11.0", "13.0", "-syslibroot"])
        .arg(root)
        .arg("-lSystem")
        .arg("-o")
        .arg(out)
        .args(inputs)
        .output()
        .unwrap()
}

/// What a test observes in an image: the functions `__mod_init_func` lists,
/// in the order dyld runs them (no chained fixups, so each slot holds an
/// address), and the value of the coalesced weak `_pick`.
fn observe(image: &Path) -> (Vec<String>, u32) {
    let data = std::fs::read(image).unwrap();
    let symbols = symbol_table(&data);
    let inits = section(&data, "__mod_init_func").expect("an initializer table");
    let start = inits.file_offset as usize;
    let order = data[start..start + inits.size as usize]
        .as_chunks::<8>()
        .0
        .iter()
        .map(|&slot| {
            let address = u64::from_le_bytes(slot);
            (symbols.iter())
                .find(|s| s.n_type & 0x0e == 0x0e && s.n_value == address)
                .map_or_else(|| format!("{address:#x}"), |s| s.name.clone())
        })
        .collect();
    let pick = symbols.iter().find(|s| s.name == "_pick").expect("_pick is defined");
    let value = read_at_vmaddr(&data, pick.n_value, 4).expect("_pick has contents");
    (order, u32::from_le_bytes(value.try_into().unwrap()))
}

/// ld64.lld 23 loads an archive member as soon as it reaches the archive on the
/// command line, when a name the member defines is already undefined
/// (`ArchiveFile::fetch` from `addLazyArchive`), so the member's sections and
/// definitions come before those of every later input. With `main.o liba.a b.o`
/// (and with `main.o liba.a -force_load libb.a`), where `main.o` calls `use_a`
/// from `liba.a(a.o)` and `use_b` from `b.o`, and both `a.o` and `b.o` have a
/// constructor and a weak definition of `int pick` (1 and 2), ld64.lld runs
/// `ctor_a` before `ctor_b` and keeps `a.o`'s `pick = 1` (`-t` lists `main.o,
/// liba.a(a.o), b.o`).
#[test]
fn lazily_loaded_archive_member_precedes_later_inputs() {
    let Some(t) = Md::with_tools() else { return };
    let root = crate::support::puts_sdk(&t);
    let mut failures = Vec::new();
    for arch in ["arm64", "x86_64"] {
        let target = format!("{arch}-apple-macos11");
        let cc = |name: &str, src: &str| {
            t.compile(&["clang", "-target", &target], &format!("{name}_{arch}.c"), src, &["-O1"])
        };
        cc("main", "int use_a(void), use_b(void);\nint main(void) { return use_a() + use_b(); }\n");
        for side in ["a", "b"] {
            let value = if side == "a" { 1 } else { 2 };
            let object = cc(
                side,
                &format!(
                    "int puts(const char *);\n__attribute__((weak)) int pick = {value};\n\
                     __attribute__((constructor)) void ctor_{side}(void) {{ puts(\"{side}\"); }}\n\
                     int use_{side}(void) {{ return pick; }}\n"
                ),
            );
            t.archive(&format!("lib{side}_{arch}.a"), &[&object]);
        }
        let main = format!("main_{arch}.o");
        let liba = format!("liba_{arch}.a");
        let b = format!("b_{arch}.o");
        let libb = format!("libb_{arch}.a");
        let dir = t.path("");
        for (tag, inputs, a_first, pick) in [
            ("object", vec![main.as_str(), liba.as_str(), b.as_str()], true, 1),
            ("force_load", vec![main.as_str(), liba.as_str(), "-force_load", libb.as_str()], true, 1),
            ("archive_before_requester", vec![liba.as_str(), main.as_str(), b.as_str()], true, 1),
            ("eager_definition_before_requester", vec![liba.as_str(), b.as_str(), main.as_str()], true, 2),
            ("archive_last", vec![main.as_str(), b.as_str(), liba.as_str()], false, 2),
        ] {
            let inputs: Vec<String> = (inputs.iter())
                .map(|i| if i.starts_with('-') { i.to_string() } else { dir.join(i).display().to_string() })
                .collect();
            let inputs: Vec<&str> = inputs.iter().map(String::as_str).collect();
            let reference = t.path(&format!("ref_{tag}_{arch}"));
            let out = link(&reference_lld_path(Flavor::Ld64Lld), arch, &root, &reference, &inputs, false);
            assert_success(&out, "reference ld64.lld");
            let expected = observe(&reference);
            let order = if a_first { ["_ctor_a", "_ctor_b"] } else { ["_ctor_b", "_ctor_a"] };
            assert_eq!(expected, (order.map(str::to_owned).to_vec(), pick), "{arch} {tag}: reference");
            // Different output paths prevent a whole-link cache hit from
            // hiding mistakes in the retained archive-selection plan.
            for (attempt, cache) in [false, true, true].into_iter().enumerate() {
                let ours = t.path(&format!("bald_{tag}_{arch}_{attempt}"));
                let out = link(&bald_executable(), arch, &root, &ours, &inputs, cache);
                assert_success(&out, "bald");
                let got = observe(&ours);
                if got != expected {
                    failures
                        .push(format!("{arch} {tag} attempt {attempt}: initializers {:?}, pick = {}", got.0, got.1));
                }
            }
        }
    }
    assert!(
        failures.is_empty(),
        "ld64.lld 23 loads liba.a(a.o) when it reaches liba.a, before b.o, so ctor_a runs first and a.o's weak \
         `pick = 1` is kept; bald placed the lazily loaded member after the later input: {failures:?}"
    );
}

/// `-u _a` loads `m3.o`, whose references load `m1.o`, whose reference loads
/// `m2.o`. ld64 and ld64.lld keep the first weak copy that they read, so `_b` is
/// `m3.o`'s and `_c` is `m1.o`'s, although ld64.lld places the members in the opposite order.
#[test]
fn the_first_member_read_supplies_a_weak_definition() {
    let Some(t) = Md::with_tools() else { return };
    let root = crate::support::puts_sdk(&t);
    for arch in ["arm64", "x86_64"] {
        let target = format!("{arch}-apple-macos11");
        let weak = |name: &str, value: u32| {
            format!(".globl {name}\n.weak_definition {name}\n.p2align 2\n{name}: .long {value}\n")
        };
        let members = [
            ("m1", [weak("_b", 11), weak("_c", 12), ".globl _m1\n_m1: .quad _f\n".into()]),
            ("m2", [weak("_c", 22), weak("_f", 23), String::new()]),
            ("m3", [weak("_a", 30), weak("_b", 31), ".globl _m3\n_m3: .quad _c\n".into()]),
        ]
        .map(|(name, parts)| {
            let source = format!(".data\n{}.subsections_via_symbols\n", parts.concat());
            t.compile(&["clang", "-target", &target], &format!("{name}_{arch}.s"), &source, &[])
        });
        // GNU ar writes no symbol index for Mach-O, and ld64.lld then loads every member.
        let archive = t.path(&format!("libm_{arch}.a"));
        crate::support::llvm_archive(&archive, &members.each_ref().map(|m| m.as_path()));
        let observed = [reference_lld_path(Flavor::Ld64Lld), bald_executable()].map(|linker| {
            let out = t.path(&format!("weak_{arch}.dylib"));
            let inputs = ["-dylib", "-u", "_a", archive.to_str().unwrap()];
            assert_success(&link(&linker, arch, &root, &out, &inputs, false), "link");
            let data = std::fs::read(&out).unwrap();
            let symbols = symbol_table(&data);
            let data = &data;
            let mut found: Vec<_> = (symbols.iter())
                .filter(|s| ["_a", "_b", "_c", "_f"].contains(&s.name.as_str()))
                .map(|s| {
                    let bytes = read_at_vmaddr(data, s.n_value, 4).expect("the definition has contents");
                    (s.n_value, s.name.clone(), u32::from_le_bytes(bytes.try_into().unwrap()))
                })
                .collect();
            found.sort();
            found.into_iter().map(|(_, name, value)| (name, value)).collect::<Vec<_>>()
        });
        let expected = [("_f", 23), ("_c", 12), ("_a", 30), ("_b", 31)].map(|(n, v)| (n.to_owned(), v)).to_vec();
        assert_eq!(observed, [expected.clone(), expected], "{arch}: ld64.lld, then Bald");
    }
}

/// ld64.lld leaves out a member that has data for a name which is only
/// tentative storage. Apple's linkers load it, and the new one places all files
/// as on the command line, whichever loads which. Initializers run in that order.
#[test]
fn a_member_loaded_for_a_tentative_name_has_its_place_on_the_command_line() {
    let Some(t) = Md::with_tools() else { return };
    let root = crate::support::puts_sdk(&t);
    for arch in ["arm64", "x86_64"] {
        let target = format!("{arch}-apple-macos11");
        let cc = |name: &str, src: &str| {
            let source = format!(
                "int puts(const char *);\n__attribute__((constructor)) void ctor_{name}(void) {{ puts(\"{name}\"); }}\n{src}"
            );
            t.compile(&["clang", "-target", &target], &format!("{name}_{arch}.c"), &source, &["-O1", "-fcommon"])
        };
        let main = cc("main", "__attribute__((weak)) int pick = 1;\nint value;\nint main(void) { return value; }\n");
        let members = [
            ("data", cc("data", "int need(void);\nint value = 5;\nint (*use)(void) = need;\n")),
            ("need", cc("need", "int more(void);\nint need(void) { return more(); }\n")),
            ("more", cc("more", "int more(void) { return 3; }\n")),
        ];
        for (tag, archives) in [
            ("needed_last", vec![vec![0, 1, 2]]),
            ("needed_first", vec![vec![2, 1, 0]]),
            ("mixed", vec![vec![1, 0, 2]]),
            ("two", vec![vec![0], vec![2, 1]]),
            ("three", vec![vec![1], vec![0], vec![2]]),
        ] {
            let mut inputs = vec![main.display().to_string()];
            for (at, archive) in archives.iter().enumerate() {
                let objects: Vec<_> = archive.iter().map(|&member: &usize| members[member].1.as_path()).collect();
                inputs.push(t.archive(&format!("lib{tag}{at}_{arch}.a"), &objects).display().to_string());
            }
            let inputs: Vec<&str> = inputs.iter().map(String::as_str).collect();
            let reference = t.path(&format!("ref_{tag}_{arch}"));
            let out = link(&reference_lld_path(Flavor::Ld64Lld), arch, &root, &reference, &inputs, false);
            assert_success(&out, "reference ld64.lld");
            assert_eq!(observe(&reference).0, ["_ctor_main"], "{arch} {tag}");
            let expected: Vec<_> = std::iter::once("main")
                .chain(archives.iter().flatten().map(|&member| members[member].0))
                .map(|name| format!("_ctor_{name}"))
                .collect();
            let bald = t.path(&format!("bald_{tag}_{arch}"));
            for relink in [false, true] {
                let out = link(&bald_executable(), arch, &root, &bald, &inputs, true);
                assert_success(&out, "bald");
                assert_eq!(observe(&bald).0, expected, "{arch} {tag}, relink: {relink}");
            }
        }
    }
}
