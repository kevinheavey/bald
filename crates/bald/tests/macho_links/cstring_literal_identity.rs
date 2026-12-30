//! C-string literals keep their bytes, interior and empty strings, aliases
//! and cross-section merging through dead stripping, folding, renames,
//! `-r` and retained relinks, as in ld64.lld.

use crate::dylib_link_fixture::{ARCHES, DylibLinks};
use bald_test_support_macho::lld_pairs::Image;
use std::path::Path;

/// The address `pointer` holds, after checking `expected` is there.
fn string_at(image: &Image, pointer: &str, expected: &[u8]) -> u64 {
    let address = image.u64(image.value(pointer));
    assert_eq!(image.bytes(address, expected.len()), expected, "{pointer}");
    address
}

/// Whether `_other`'s identical string in another section shares `_p`'s.
fn strings_merged(path: &Path) -> bool {
    let image = Image::read(path);
    let p = string_at(&image, "_p", b"prefix-suffix\0");
    assert_eq!(string_at(&image, "_q", b"suffix\0"), p + 7);
    string_at(&image, "_empty", b"\0");
    string_at(&image, "_other", b"prefix-suffix\0") == p
}

#[test]
fn interior_and_empty_strings_and_cross_section_merging_match_reference() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let objects = [
            t.cc(
                arch,
                ".section __TEXT,__cstring,cstring_literals\nLstr:.asciz \"prefix-suffix\"\n.asciz \"\"\n\
                 .data\n.globl _p,_q,_empty\n_p:.quad Lstr\n_q:.quad Lstr+7\n_empty:.quad Lstr+13\n\
                 .subsections_via_symbols\n",
            ),
            t.cc(
                arch,
                ".section __TEXT,__other,cstring_literals\nLstr:.asciz \"prefix-suffix\"\n\
                 .data\n.globl _other\n_other:.quad Lstr\n.subsections_via_symbols\n",
            ),
        ];
        let objects: Vec<&Path> = objects.iter().map(|p| p.as_path()).collect();
        let mut expected = false;
        for flags in [&[][..], &["-dead_strip"], &["--icf=all"]] {
            expected = strings_merged(&t.link(arch, &objects, flags, true, false));
            assert_eq!(strings_merged(&t.link(arch, &objects, flags, false, false)), expected, "{arch} {flags:?}");
        }
        for _ in 0..2 {
            assert_eq!(strings_merged(&t.link(arch, &objects, &[], false, true)), expected, "{arch}");
        }
        let extra = t.cc(arch, ".data\n.globl _new\n_new:.space 8192\n");
        let grown = [&[extra.as_path()][..], &objects].concat();
        assert_eq!(strings_merged(&t.link(arch, &grown, &[], false, true)), expected, "{arch}");
    }
}

#[test]
fn string_aliases_survive_renames_merges_and_edits() {
    let Some(t) = DylibLinks::with_tools() else { return };
    let renames: [&[&str]; 3] = [
        &[],
        &["-rename_section", "__TEXT", "__other", "__TEXT", "__cstring"],
        &["-rename_section", "__TEXT", "__cstring", "__TEXT", "__literal"],
    ];
    for arch in ARCHES {
        for word in ["prefix-suffix", "prefix-other!", "prefix-suffix"] {
            let texts = [word, "prefix-suffix"];
            let inputs: Vec<_> = [(0, "__cstring"), (1, "__other")]
                .map(|(i, section)| {
                    t.cc_named(
                        arch,
                        &format!("string-{i}"),
                        &format!(
                            ".section __TEXT,{section},cstring_literals\n.globl _str{i},_alias{i}\n_str{i}:\n\
                             _alias{i}:.asciz \"{}\"\n.data\n.globl _ptr{i},_inner{i}\n_ptr{i}:.quad _alias{i}\n\
                             _inner{i}:.quad _str{i}+7\n.subsections_via_symbols\n",
                            texts[i]
                        ),
                    )
                })
                .into();
            let inputs: Vec<&Path> = inputs.iter().map(|p| p.as_path()).collect();
            for rename in renames {
                for partial in [false, true] {
                    let combined = partial.then(|| t.partial(arch, &inputs, "strings-partial.o"));
                    let objects = combined.as_deref().map_or(inputs.clone(), |p| vec![p]);
                    for (reference, cached) in [(true, false), (false, false), (false, true)] {
                        let flags = [&["-dead_strip"][..], rename].concat();
                        let image = Image::read(&t.link(arch, &objects, &flags, reference, cached));
                        let what = (arch, word, rename, partial, reference, cached);
                        for (i, text) in texts.iter().enumerate() {
                            let full = image.u64(image.value(&format!("_ptr{i}")));
                            let inner = image.u64(image.value(&format!("_inner{i}")));
                            assert_eq!(
                                image.bytes(full, text.len() + 1),
                                [text.as_bytes(), b"\0"].concat(),
                                "{what:?}"
                            );
                            assert_eq!(inner, full + 7, "{what:?}");
                            assert_eq!(
                                image.value(&format!("_str{i}")),
                                image.value(&format!("_alias{i}")),
                                "{what:?}"
                            );
                        }
                    }
                }
                if rename.is_empty() {
                    // A missing terminator must fail promptly even during
                    // retained graph reuse, rather than reuse old atoms.
                    let bad = t.cc(arch, ".section __TEXT,__cstring,cstring_literals\n.ascii \"bad\"\n");
                    t.link_expecting(arch, &[&inputs[..], &[&bad]].concat(), &[], false, true, false);
                }
            }
        }
    }
}

/// A relative pointer `_sa + 6 - .` whose C-string minuend plus its addend
/// reaches the next string resolves through the atom that holds the byte, as
/// a plain pointer does. Bald added the addend to `_sa`'s own atom, so when
/// the next string was folded into an earlier object's copy, the relative
/// pointer landed on unrelated bytes.
#[test]
fn relative_pointers_past_a_string_follow_the_folded_next_string() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let earlier = t.cc(
            arch,
            ".section __TEXT,__cstring,cstring_literals\nLz:.asciz \"zzzzzzzz\"\nLh:.asciz \"hello\"\n\
             .data\n.globl _bb\n_bb:.quad Lz, Lh\n.subsections_via_symbols\n",
        );
        let relative = t.cc(
            arch,
            ".section __TEXT,__cstring,cstring_literals\n_sa:.asciz \"abc\"\n_sb:.asciz \"hello\"\n\
             .section __TEXT,__const\n.globl _rel\n.p2align 2\n_rel:.long _sa + 6 - .\n\
             .data\n.globl _abs\n.p2align 3\n_abs:.quad _sa + 6\n.subsections_via_symbols\n",
        );
        let image = Image::read(&t.link(arch, &[earlier.as_path(), relative.as_path()], &[], false, false));
        let rel = image.value("_rel");
        let target = rel.wrapping_add_signed(i64::from(image.u32(rel) as i32));
        assert_eq!(image.bytes(image.u64(image.value("_abs")), 1), b"l", "{arch}: absolute pointer");
        assert_eq!(target, image.u64(image.value("_abs")), "{arch}: the relative pointer missed the folded string");
    }
}

/// A pointer one past the end of a string is the end of that string, as C
/// has it (`"abc" + sizeof "abc"`), even where another string follows that
/// is placed elsewhere. It came out as the start of that one.
#[test]
fn the_end_of_a_string_stays_with_it() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let copies = t.cc(
            arch,
            ".section __TEXT,__cstring,cstring_literals\nl_next:.asciz \"XYZ\"\nl_pad:.asciz \"padding\"\nl_abc:.asciz \"abc\"\n\
             .data\n.globl _copies\n_copies:.quad l_next, l_pad, l_abc\n.subsections_via_symbols\n",
        );
        for name in ["l_base", "_global"] {
            let globl = if name == "_global" { ".globl _global\n" } else { "" };
            let source = |more: &str| {
                format!(
                    ".section __TEXT,__cstring,cstring_literals\n{globl}{name}: .asciz \"abc\"\n.asciz \"XYZ\"\nl_last: .asciz \"def\"\n\
                     .data\n.globl _start, _end, _ends\n_start: .quad {name}\n_end: .quad {name}+4\n\
                     _ends: .quad l_last, l_last+4, {name}+3{more}\n.globl _apart\n.p2align 3\n\
                     _apart: .quad {name}+4 - _apart, {name} - _apart\n.subsections_via_symbols\n"
                )
            };
            let user = t.cc(arch, &source(""));
            let objects = [copies.as_path(), user.as_path()];
            let check = |path: &Path, what: &str| {
                let image = Image::read(path);
                let word = |name: &str, index: u64| image.u64(image.value(name) + 8 * index);
                assert_eq!(string_at(&image, "_start", b"abc\0") + 4, word("_end", 0), "{arch} {name} {what}");
                assert_eq!(word("_ends", 0) + 4, word("_ends", 1), "{arch} {name} {what}: the last string");
                assert_eq!(word("_ends", 2) + 1, word("_end", 0), "{arch} {name} {what}: the NUL");
                assert_eq!(word("_apart", 1) + 4, word("_apart", 0), "{arch} {name} {what}: relative");
            };
            for flags in [&[][..], &["-dead_strip"]] {
                check(&t.link(arch, &objects, flags, true, false), "LLD");
                check(&t.link(arch, &objects, flags, false, false), "Bald");
            }
            check(&t.link(arch, &objects, &[], false, true), "first");
            let edited = t.cc(arch, &source(", 1"));
            check(&t.link(arch, &[copies.as_path(), edited.as_path()], &[], false, true), "relinked");
        }
    }
}

/// A distance to a string without a symbol of its own, which went into
/// another file's copy. `name+8 - .` holds the offset from the last symbol
/// before the field, and `name+8 - _before` all of it. LLD takes both for
/// offsets from `name` in the output. Bald did so for the first one if
/// another string was between them in the same piece, for the second one if
/// its symbol was in the same piece, and lost the string with `-dead_strip`.
/// `_here` is far enough from its fields that neither can mean the end of
/// `one` counted from there.
#[test]
fn differences_find_strings_without_symbols() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let copies = t.cc(arch, ".cstring\n.asciz \"pad\"\nl_copy: .asciz \"shared\"\n.data\n.globl _copy\n_copy: .quad l_copy\n.subsections_via_symbols\n");
        let source = |more: &str| {
            format!(
                ".cstring\nl_one: .asciz \"one\"\n.asciz \"two\"\n.asciz \"shared\"\n.asciz \"tail\"\n\
                 .data\n.p2align 2\n.globl _here, _before, _after\n_here: .long 0, 0, 0, l_one+8 - ., l_one+5 - .\n\
                 _before: .long 0\n_after: .long 0, l_one+8 - _before, l_one+15 - _before{more}\n.subsections_via_symbols\n"
            )
        };
        let user = t.cc(arch, &source(""));
        let check = |path: &Path, what: &str| {
            let image = Image::read(path);
            let text = |from: u64, field: u64, expected: &[u8]| {
                let distance = i64::from(image.u32(field).cast_signed());
                let at = from.wrapping_add_signed(distance);
                assert_eq!(image.bytes(at, expected.len()), expected, "{arch} {what} {field:#x}");
            };
            let (here, before, after) = (image.value("_here"), image.value("_before"), image.value("_after"));
            text(here + 12, here + 12, b"shared\0");
            text(here + 16, here + 16, b"wo\0");
            text(before, after + 4, b"shared\0");
            text(before, after + 8, b"tail\0");
        };
        check(&t.link(arch, &[&copies, &user], &[], false, false), "fresh");
        check(&t.link(arch, &[&copies, &user], &["-dead_strip"], false, false), "-dead_strip");
        check(&t.link(arch, &[&copies, &user], &[], false, true), "first");
        let edited = t.cc(arch, &source(", 1"));
        check(&t.link(arch, &[&copies, &edited], &[], false, true), "relinked");
    }
}

/// A relative pointer to a C string from inside its atom (a Swift type
/// descriptor's name, `.long l_name - .` at offset 8): the field holds the
/// string's addend less the place's offset, which names no other string.
/// An explicit `l_name - _desc2` there stores the same symbols with no such
/// offset, and stays relative to `_desc2`.
#[test]
fn relative_pointers_from_inside_an_atom_name_their_string() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let other =
            t.cc(arch, ".section __TEXT,__cstring,cstring_literals\nLs:.asciz \"Beta\"\n.subsections_via_symbols\n");
        let descriptor = t.cc(
            arch,
            ".section __TEXT,__cstring,cstring_literals\nl_a:.asciz \"AlphaType\"\nl_b:.asciz \"Beta\"\n\
             l_c:.asciz \"GammaGamma\"\n\
             .section __TEXT,__const\n.globl _desc\n.p2align 2\n_desc:.long 0x51\n.long 0\n.long l_b - .\n.long 0\n\
             .globl _desc2\n_desc2:.long 0x51\n.long 0\n.long l_b - _desc2\n.long 0\n\
             .subsections_via_symbols\n",
        );
        let image = Image::read(&t.link(arch, &[other.as_path(), descriptor.as_path()], &[], false, false));
        let field = image.value("_desc") + 8;
        let target = field.wrapping_add_signed(i64::from(image.u32(field) as i32));
        assert_eq!(image.bytes(target, 5), b"Beta\0", "{arch}: the relative pointer missed its string");
        let base = image.value("_desc2");
        let target = base.wrapping_add_signed(i64::from(image.u32(base + 8) as i32));
        assert_eq!(image.bytes(target, 5), b"Beta\0", "{arch}: the descriptor-relative pointer missed its string");
    }
}
