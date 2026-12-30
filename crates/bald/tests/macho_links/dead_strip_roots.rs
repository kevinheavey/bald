//! What `-dead_strip` keeps although nothing refers to it.

use crate::dylib_link_fixture::{ARCHES, DylibLinks};
use bald_test_support_macho::lld_pairs::Image;

/// dyld replaces functions by a table of the type S_INTERPOSING, and runs
/// S_THREAD_LOCAL_INIT_FUNCTION_POINTERS, whatever their names are. Both of
/// Apple's linkers keep the tables of an object without subsections, but of
/// another one only what is pinned. ld64.lld drops all that isn't pinned.
#[test]
fn tables_that_dyld_finds_by_type_stay_without_subsections() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        for (kind, name) in [("interposing", "__swap"), ("thread_local_init_function_pointers", "__begin")] {
            for (subsections, pin, kept) in [
                ("", "", true),
                (".subsections_via_symbols\n", "", false),
                (".subsections_via_symbols\n", ".no_dead_strip _table\n", true),
            ] {
                let used = t.cc(arch, ".data\n.globl _entry\n_entry:.quad 1\n.subsections_via_symbols\n");
                let table = t.cc(
                    arch,
                    &format!(
                        ".section __DATA,{name},{kind}\n.p2align 3\n{pin}_table:.quad _ours\n.quad _ours\n{subsections}"
                    ),
                );
                let target = t.cc(
                    arch,
                    ".data\n.private_extern _ours\n.globl _ours\n_ours:.quad 2\n.private_extern _unused\n.globl _unused\n_unused:.quad 3\n.subsections_via_symbols\n",
                );
                let flags = ["-dead_strip", "-exported_symbol", "_entry"];
                let image = Image::read(&t.link(arch, &[&used, &table, &target], &flags, false, false));
                let size = image.section("__DATA", name).map(|section| section.size);
                assert_eq!(size, kept.then_some(16), "{arch} {kind} {subsections:?} {pin:?}");
                assert_eq!(image.has("_ours"), kept, "{arch} {kind} {subsections:?} {pin:?}");
                assert!(!image.has("_unused"), "{arch} {kind} {subsections:?} {pin:?}");
            }
        }
    }
}

/// Where another file's copy of an exported or pinned weak definition counts,
/// data with a second name stays: that name is its own. Without one it goes.
#[test]
fn a_losing_copy_with_a_second_name_stays() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let copy = |more: &str, value: &str| {
            t.cc(
                arch,
                &format!(
                    ".data\n.globl _shared\n.weak_definition _shared\n{more}_shared:.quad {value}\n.subsections_via_symbols\n"
                ),
            )
        };
        let first = copy(".globl _entry\n_entry:\n", "1");
        let target =
            t.cc(arch, ".data\n.private_extern _held\n.globl _held\n_held:.quad 2\n.subsections_via_symbols\n");
        let second = ".private_extern _second\n.globl _second\n_second:\n";
        for (pin, exported) in [("", "_shared"), (".no_dead_strip _shared\n", "_entry"), ("", "_entry")] {
            for name in [second, ""] {
                let other = copy(&format!("{pin}{name}"), "_held");
                let flags = ["-dead_strip", "-exported_symbol", exported];
                let image = Image::read(&t.link(arch, &[&first, &other, &target], &flags, false, false));
                let kept = !name.is_empty() && (exported == "_shared" || !pin.is_empty());
                assert_eq!(image.has("_held"), kept, "{arch} {exported} {pin:?} {name:?}");
            }
        }
    }
}

/// `.desc` with REFERENCED_DYNAMICALLY pins local data as `.no_dead_strip`
/// does. Apple's classic linker does so; its new one and ld64.lld pin only globals.
#[test]
fn local_data_that_is_referenced_dynamically_stays() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        for (desc, kept) in [(0x10, true), (0x20, true), (0, false)] {
            let object = t.cc(
                arch,
                &format!(
                    ".data\n.globl _entry\n_entry:.quad 1\n_local:.quad _held\n.desc _local, {desc}\n.private_extern _held\n.globl _held\n_held:.quad 2\n.subsections_via_symbols\n"
                ),
            );
            let flags = ["-dead_strip", "-exported_symbol", "_entry"];
            let image = Image::read(&t.link(arch, &[&object], &flags, false, false));
            assert_eq!(image.has("_held"), kept, "{arch} {desc:#x}");
        }
    }
}
