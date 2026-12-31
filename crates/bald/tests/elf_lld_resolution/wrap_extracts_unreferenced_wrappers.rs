//! `--wrap` extraction of an archive's `__wrap_` member that nothing
//! references, compared with LLD 23 and with bald's GNU personality.

use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_lld::{Flavor, reference_lld_path};
use std::path::Path;

fn names(t: &AsmLinks) -> Vec<String> {
    let table = readelf_stdout(&["-sW"], &t.path("image"));
    table.lines().filter_map(|row| row.split_whitespace().nth(7)).map(str::to_owned).collect()
}

/// Extraction does not turn the wrapper into a GC root, and a missing
/// wrapper is not made into an unresolved error.
#[test]
fn lld_wrap_extracts_an_unreferenced_wrapper_member() {
    let Some(t) = AsmLinks::with_tools(&["clang", "ar"]) else { return };
    let main = t.obj("main", ".text\n.globl _start\n_start: ret\n");
    let wrapper = t.obj("wrapper", ".text\n.globl __wrap_foo\n__wrap_foo: ret\n");
    let original = t.obj("original", ".text\n.globl foo\nfoo: ret\n");
    let both = t.archive("wrapper", &[&original, &wrapper]);
    let alone = t.archive("wrapper-only", &[&wrapper]);
    let lld = [reference_lld_path(Flavor::LdLld), t.bald("ld.lld")];
    let has_wrapper = |linker: &Path, args: &[&str]| {
        t.link_to_ok(linker, "image", args, false);
        names(&t).iter().any(|name| name == "__wrap_foo")
    };
    let gnu = t.bald("ld.bfd");
    for partial in [&[][..], &["-r"]] {
        for (linker, retained) in [(&lld[0], true), (&lld[1], true), (&gnu, false)] {
            let args = [partial, &["--wrap=foo", &main, &both]].concat();
            assert_eq!(has_wrapper(linker, &args), retained, "{} {partial:?}", linker.display());
        }
    }
    for linker in &lld {
        let why = linker.display();
        assert!(!has_wrapper(linker, &["--wrap=foo", &main, &alone]), "{why}");
        assert!(has_wrapper(linker, &["--wrap=foo", &main, &original, &alone]), "{why}");
        assert!(has_wrapper(linker, &["--gc-sections", "-u", "foo", "--wrap=foo", &main, &both]), "{why}");
        assert!(!names(&t).iter().any(|name| name == "foo"), "{why}");
        for (root, kept) in [("foo", "__wrap_foo"), ("__real_foo", "foo")] {
            t.link_to_ok(linker, "image", &["--gc-sections", "-u", root, "--wrap=foo", &main, &both], false);
            assert!(names(&t).iter().any(|name| name == kept), "{why} -u {root}");
        }
        assert!(has_wrapper(linker, &["--gc-sections", "-u", "foo", "--wrap=foo", &main, &alone]), "{why}");
    }
    assert!(!has_wrapper(&lld[1], &["--gc-sections", "--wrap=foo", &main, &both]));
    t.link_to_ok(&lld[1], "image", &["--wrap=absent", &main], false);
}

/// No member is loaded for a wrapper that an object defines. How Bald walks
/// the references depends on the host: this failed only where a core runs
/// two threads.
#[test]
fn lld_wrap_leaves_the_wrapper_member_if_an_object_has_the_wrapper() {
    let Some(t) = AsmLinks::with_tools(&["clang", "ar"]) else { return };
    let main = t.obj("main", ".text\n.globl _start\n_start: call foo\n");
    let wrapper = t.obj("wrapper", ".text\n.globl __wrap_foo\n__wrap_foo: ret\n");
    let other = t.obj("other", ".text\n.globl marker\nmarker:\n.weak __wrap_foo\n__wrap_foo: ret\n");
    let archive = t.archive("other", &[&other]);
    for linker in [reference_lld_path(Flavor::LdLld), t.bald("ld.lld")] {
        for inputs in [[&main, &wrapper, &archive], [&main, &archive, &wrapper]] {
            t.link_to_ok(&linker, "image", &[&["--wrap=foo"][..], &inputs.map(String::as_str)].concat(), false);
            assert!(!names(&t).iter().any(|name| name == "marker"), "{} {inputs:?}", linker.display());
        }
    }
}

/// LLD looks for an implicit wrapper after it reads the inputs. A direct
/// reference to the wrapper itself extracts it at the archive instead.
#[test]
fn lld_wrap_places_the_member_at_the_same_point_with_or_without_a_report() {
    let Some(t) = AsmLinks::with_tools(&["clang", "ar"]) else { return };
    let wrapper = t.obj("wrapper", ".text\n.globl __wrap_foo\n__wrap_foo: ret\n.section plugins,\"a\"\n.long 23\n");
    let archive = t.archive("wrapper", &[&wrapper]);
    let other = t.obj("other", ".section plugins,\"a\"\n.long 17\n");
    for (name, order) in [("foo", "11000000 17000000"), ("__wrap_foo", "17000000 11000000")] {
        let main = t.obj("start", &format!(".text\n.globl _start\n_start: call {name}\n"));
        for linker in [reference_lld_path(Flavor::LdLld), t.bald("ld.lld")] {
            let inputs = ["--wrap=foo", &main, &archive, &other];
            t.link_to_ok(&linker, "image", &inputs, false);
            let image = t.path("image");
            let plugins = readelf_stdout(&["-x", "plugins"], &image);
            assert!(plugins.contains(order), "{} {name}: {plugins}", linker.display());
            let bytes = std::fs::read(&image).unwrap();
            let with_report = [&inputs[..], &["--why-extract=report"]].concat();
            t.link_to_ok(&linker, "image", &with_report, false);
            assert_eq!(std::fs::read(&image).unwrap(), bytes, "{} {name}", linker.display());
        }
    }
}
