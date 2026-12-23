use crate::support::{Ld64Pairs, MACOS13, header_section, section_bytes};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_macho::image::chained_imports;
use bald_test_support_macho::lld_pairs::Image;

#[test]
fn created_pieces_append_to_one_output_section() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let obj = t.asm(
        ".text\n.globl _entry\n_entry:ret\n.data\n.globl _d\n_d:.byte 1,2,3,4\n.zerofill __DATA,__bss,_z,4,2\n\
         .section __TEXT,__info_plist\n.asciz \"obj\"\n",
    );
    t.write("eight", "ABCDEFGH");
    t.write("two", "xy");
    let plist = ("__TEXT", "__info_plist");
    for (flags, (segment, name), expected) in [
        (&["-sectcreate", "__TEXT", "__info_plist", "eight"][..], plist, &b"obj\0ABCDEFGH"[..]),
        (
            &["-sectcreate", "__TEXT", "__info_plist", "eight", "-sectcreate", "__TEXT", "__info_plist", "two"],
            plist,
            b"obj\0ABCDEFGHxy",
        ),
        (&["-sectcreate", "__DATA", "__data", "eight"], ("__DATA", "__data"), b"\x01\x02\x03\x04ABCDEFGH"),
        (&["-add_empty_section", "__TEXT", "__info_plist"], plist, b"obj\0"),
    ] {
        for reference in [false, true] {
            let image = t.link(reference, &[&obj], &[&["-dylib"], flags].concat());
            let count = image.sections().iter().filter(|s| s.segment == segment && s.name == name).count();
            assert_eq!(count, 1, "{flags:?} reference={reference}");
            assert_eq!(section_bytes(&image, segment, name), expected, "{flags:?} reference={reference}");
        }
        // Fixed byte pieces stay exact even when ordinary atoms reserve space.
        let image = t.link(false, &[&obj], &[&["-dylib", "--incremental"], flags].concat());
        assert_eq!(section_bytes(&image, segment, name), expected, "{flags:?} --incremental");
    }
    // Bytes created into a zero-fill section would never reach the file:
    // ld64.lld grows the section and drops them; bald refuses.
    let common = t.asm(".comm _common,4,2\n");
    for (input, name) in [(&obj, "__bss"), (&common, "__common")] {
        let flags = ["-dylib", "-sectcreate", "__DATA", name, "eight"];
        let out = t.link_as(true, "arm64", MACOS13, &[input], &flags, true);
        let section = header_section(&Image::read(&out), "__DATA", name).unwrap();
        assert_eq!((section.size, section.flags), (12, 1), "{name}");
        t.link_as(false, "arm64", MACOS13, &[input], &flags, false);
        let empty = ["-dylib", "-add_empty_section", "__DATA", name];
        t.link_as(false, "arm64", MACOS13, &[input], &empty, true);
    }
    let pieces: Vec<String> = (0..16).map(|i| format!("__piece{i}")).collect();
    let mut flags: Vec<&str> = pieces.iter().flat_map(|p| ["-sectcreate", "__DATA", p, "two"]).collect();
    flags.extend(["-sectcreate", "__DATA", "__piece0", "eight", "-dylib"]);
    for reference in [false, true] {
        let image = t.link(reference, &[&obj], &flags);
        assert_eq!(section_bytes(&image, "__DATA", "__piece0"), b"xyABCDEFGH", "reference={reference}");
        for piece in &pieces[1..] {
            assert_eq!(section_bytes(&image, "__DATA", piece), b"xy", "{piece} reference={reference}");
        }
    }
}

#[test]
fn renames_apply_to_input_and_synthetic_sections_in_order() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let obj = t.c("arm64", "extern int ext; int *const cp=&ext; int d=7; int main(void){return *cp+d;}", &[]);
    for (flags, expected) in [
        (
            &["-rename_segment", "__DATA", "__MYD"][..],
            [("__MYD", "__data"), ("__DATA_CONST", "__const"), ("__DATA_CONST", "__got")],
        ),
        (&["-rename_segment", "__DATA_CONST", "__RO"], [("__DATA", "__data"), ("__RO", "__const"), ("__RO", "__got")]),
        (
            &["-rename_section", "__DATA", "__const", "__DATA", "__cx"],
            [("__DATA", "__data"), ("__DATA", "__cx"), ("__DATA_CONST", "__got")],
        ),
        (
            &["-rename_segment", "__DATA", "__MYD", "-rename_segment", "__DATA_CONST", "__RO"],
            [("__MYD", "__data"), ("__RO", "__const"), ("__RO", "__got")],
        ),
    ] {
        for reference in [false, true] {
            let all = [&["-undefined", "dynamic_lookup"], flags].concat();
            let out = t.link_as(reference, "arm64", MACOS13, &[&obj], &all, true);
            let image = Image::read(&out);
            for (segment, name) in expected {
                assert!(
                    header_section(&image, segment, name).is_some(),
                    "{flags:?} {segment},{name} reference={reference}"
                );
            }
            let imports = chained_imports(&image.data);
            assert!(imports.iter().any(|(name, _)| name == "_ext"), "{flags:?} reference={reference}: {imports:?}");
        }
    }
    for reference in [false, true] {
        let flags = ["-undefined", "dynamic_lookup", "-rename_section", "__DATA", "__data", "__DATA_CONST", "__got"];
        t.fails(reference, &[&obj], &flags);
    }
}

#[test]
fn renamed_pieces_merge_and_relocations_follow_them() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let obj = t.asm(
        ".text\n.globl _main\n_main: ret\n.data\n.globl _dd\n_dd: .long 8\n.section __DATA,__mydata\n.globl _md\n\
         _md: .long 7\n.section CUSTOM,__custom\n.globl _custom\n_custom: .long 9\n.section __DATA,__ptr\n\
         .globl _pointer\n_pointer: .quad _md\n.section __TEXT,__cstring,cstring_literals\n.globl _string\n\
         _string: .asciz \"rename\"\n",
    );
    let renames = [
        "-rename_section",
        "__DATA",
        "__mydata",
        "__DATA",
        "__data",
        "-rename_segment",
        "CUSTOM",
        "__DATA",
        "-rename_section",
        "__TEXT",
        "__cstring",
        "__DATA",
        "__cs",
    ];
    for reference in [false, true] {
        let image = t.link(reference, &[&obj], &[&["-no_fixup_chains"], &renames[..]].concat());
        let data = header_section(&image, "__DATA", "__data").unwrap();
        assert_eq!(data.size, 8, "reference={reference}");
        let bytes = section_bytes(&image, "__DATA", "__data");
        for (name, value) in [("_dd", 8), ("_md", 7)] {
            let offset = (image.value(name) - data.address) as usize;
            assert_eq!(bytes[offset..offset + 4], u32::to_le_bytes(value), "{name} reference={reference}");
        }
        assert_eq!(section_bytes(&image, "__DATA", "__custom"), 9u32.to_le_bytes(), "reference={reference}");
        let mask = (1 << 36) - 1;
        let pointer = Le::get_at::<u64>(&section_bytes(&image, "__DATA", "__ptr"), 0);
        assert_eq!(pointer & mask, image.value("_md") & mask, "reference={reference}");
        assert_eq!(section_bytes(&image, "__DATA", "__cs"), b"rename\0", "reference={reference}");
        assert!(header_section(&image, "__DATA", "__mydata").is_none(), "reference={reference}");
        assert!(header_section(&image, "CUSTOM", "__data").is_none(), "reference={reference}");
    }
    t.fails(false, &[&obj], &["-rename_segment", "__TEXT", "MOVED"]);
    t.write("extra", "END!");
    let flags = [
        "--incremental",
        "-rename_section",
        "__DATA",
        "__mydata",
        "__DATA",
        "__data",
        "-sectcreate",
        "__DATA",
        "__mydata",
        "extra",
        "-no_fixup_chains",
    ];
    let image = t.link(false, &[&obj], &flags);
    assert_eq!(section_bytes(&image, "__DATA", "__data"), b"\x08\0\0\0\x07\0\0\0END!");
}

/// `section$start$__DATA$__const` names the section `__DATA,__const` inputs
/// went to, `__DATA_CONST,__const`, and a `-rename_section` source names its
/// destination. Matching the raw name added an empty section beside the real
/// one and gave both bounds its address, so the range came out empty.
#[test]
fn section_bounds_name_the_routed_section() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    for (sectname, flags, routed) in [
        ("__const", &[][..], ("__DATA_CONST", "__const")),
        ("__mine", &["-rename_section", "__DATA", "__mine", "__DATA", "__yours"][..], ("__DATA", "__yours")),
    ] {
        let attribute = if sectname == "__const" {
            String::new()
        } else {
            format!("__attribute__((section(\"__DATA,{sectname}\"))) ")
        };
        let obj = t.c(
            "arm64",
            &format!(
                "extern char b0[] __asm(\"section$start$__DATA${sectname}\");\n\
                 extern char b1[] __asm(\"section$end$__DATA${sectname}\");\n\
                 {attribute}void *const bounds[2] = {{b0, b1}};\n"
            ),
            &[],
        );
        for reference in [false, true] {
            let image = Image::read(&t.link_as(
                reference,
                "arm64",
                MACOS13,
                &[&obj],
                &[&["-dylib", "-no_fixup_chains"], flags].concat(),
                true,
            ));
            let named: Vec<_> =
                image.sections().into_iter().filter(|s| s.name == routed.1 || s.name == sectname).collect();
            assert_eq!(named.len(), 1, "{sectname} reference={reference}: {named:?}");
            let section = header_section(&image, routed.0, routed.1).unwrap();
            let bounds = image.value("_bounds");
            assert_eq!(
                (image.u64(bounds), image.u64(bounds + 8)),
                (section.address, section.address + section.size),
                "{sectname} reference={reference}"
            );
        }
    }
}

/// A thread-local descriptor renamed into `__TEXT` still needs its thunk
/// bound to `__tlv_bootstrap`. Dropping that bind left the thunk 0, so the
/// first access called null; like any other text pointer it is refused.
#[test]
fn thread_local_descriptors_renamed_into_text_are_refused() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let obj = t.c("arm64", "__thread int tv = 3; int main(void){ return tv; }", &[]);
    for renames in [
        &["-rename_segment", "__DATA", "__TEXT"][..],
        &["-rename_section", "__DATA", "__thread_vars", "__TEXT", "__thread_vars"],
    ] {
        t.fails(false, &[&obj], &[&["-undefined", "dynamic_lookup", "-no_fixup_chains"], renames].concat());
    }
}

/// The `(start, end)` a `bounds` array of two pointers holds.
fn bounds(image: &Image) -> (u64, u64) {
    let at = image.value("_bounds");
    (image.u64(at), image.u64(at + 8))
}

/// Bounds of the section of thread-local descriptors are addresses like any
/// other. The start is also the first variable's address, so that the check
/// for thread-locals used as plain data refused the link.
#[test]
fn section_bounds_may_be_where_a_thread_local_is() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let obj = t.c(
        "arm64",
        "extern char b0[] __asm(\"section$start$__DATA$__thread_vars\");\n\
         extern char b1[] __asm(\"section$end$__DATA$__thread_vars\");\n\
         __thread int variable = 3;\nvoid *const bounds[2] = {b0, b1};\nchar *first(void) { return b0; }\n",
        &[],
    );
    for reference in [false, true] {
        let image = t.link(reference, &[&obj], &["-dylib", "-no_fixup_chains", "-undefined", "dynamic_lookup"]);
        let section = image.sections().into_iter().find(|s| s.name == "__thread_vars").unwrap();
        assert_eq!(bounds(&image), (section.address, section.address + section.size), "reference={reference}");
    }
}

/// Bounds of the synthetic GOT, by its pre-`__DATA_CONST` name, are the GOT
/// itself. Matching that name against routed output names never succeeded:
/// each bound added its own empty `__got`, and the range came out empty.
#[test]
fn section_bounds_of_the_synthetic_got_are_the_got() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let obj = t.c(
        "arm64",
        "extern char b0[] __asm(\"section$start$__DATA$__got\");\n\
         extern char b1[] __asm(\"section$end$__DATA$__got\");\n\
         extern int imported;\nvoid *const bounds[2] = {b0, b1};\n\
         int *get(void) { return &imported; }\n",
        &[],
    );
    let image = t.link(false, &[&obj], &["-dylib", "-no_fixup_chains", "-undefined", "dynamic_lookup"]);
    let gots: Vec<_> = image.sections().into_iter().filter(|s| s.name == "__got").collect();
    assert_eq!(gots.len(), 1, "{gots:?}");
    assert_eq!(bounds(&image), (gots[0].address, gots[0].address + gots[0].size));
}

/// `section$start..end$__DATA$__const` holds only its inputs, as in a full
/// link, also under incremental layout: its bound is routed to
/// `__DATA_CONST,__const` before layout decides which sections get room to
/// grow, so a registry walked between the bounds reads no zero gaps.
#[test]
fn incremental_layout_leaves_no_room_inside_routed_bounds() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let table = |name: &str| {
        let words: String = (1..=600).map(|i| format!(".quad {i}\n")).collect();
        t.asm(&format!(".section __DATA,__const\n.globl _{name}\n.p2align 3\n_{name}:\n{words}"))
    };
    let (first, second) = (table("first"), table("second"));
    let obj = t.c(
        "arm64",
        "extern char b0[] __asm(\"section$start$__DATA$__const\");\n\
         extern char b1[] __asm(\"section$end$__DATA$__const\");\n\
         void *const bounds[2] = {b0, b1};\n",
        &[],
    );
    let flags = ["-dylib", "-no_fixup_chains"];
    let full = bounds(&t.link(false, &[&first, &second, &obj], &flags));
    let incremental = bounds(&t.link(false, &[&first, &second, &obj], &[&flags[..], &["--incremental"]].concat()));
    assert_eq!(incremental.1 - incremental.0, full.1 - full.0, "full {full:x?}, incremental {incremental:x?}");
}

/// `segment$start$__DATA` under `-rename_segment __DATA __D2` names `__D2`,
/// as `section$` bounds follow renames; it named an empty `__DATA` segment
/// emitted for it.
#[test]
fn segment_bounds_follow_segment_renames() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let obj = t.c(
        "arm64",
        "extern char b0[] __asm(\"segment$start$__DATA\");\n\
         extern char b1[] __asm(\"segment$end$__DATA\");\n\
         int x = 42;\nvoid *bounds[2] = {b0, b1};\n",
        &[],
    );
    let flags = ["-dylib", "-no_fixup_chains", "-rename_segment", "__DATA", "__D2"];
    for reference in [false, true] {
        let image = t.link(reference, &[&obj], &flags);
        let segments = image.segments();
        assert!(!segments.iter().any(|s| s.name == "__DATA"), "reference={reference}: {segments:?}");
        let renamed = segments.iter().find(|s| s.name == "__D2").unwrap();
        assert_eq!(bounds(&image), (renamed.vmaddr, renamed.vmaddr + renamed.vmsize), "reference={reference}");
    }
}

/// dyld writes fixups only in writable segments, and in `SG_READ_ONLY` ones
/// it unprotects meanwhile: a pointer in a `__DATA` that `-segprot` maps
/// read-only, the object's or a linker-made GOT slot, is refused rather than
/// faulting at load.
#[test]
fn fixups_in_a_segment_made_read_only_are_refused() {
    let Some(t) = Ld64Pairs::with_tools() else { return };
    let pointer = t.asm(".data\n.globl _p\n.p2align 3\n_p: .quad _p\n");
    let got = t.asm(".text\n.globl _f\n_f: adrp x0, _ext@GOTPAGE\nldr x0, [x0, _ext@GOTPAGEOFF]\nret\n");
    for (input, extra) in [(&pointer, &[][..]), (&got, &["-no_data_const", "-undefined", "dynamic_lookup"])] {
        for (protection, success) in [("rw", true), ("r", false)] {
            let flags = [&["-dylib", "-segprot", "__DATA", protection, protection][..], extra].concat();
            t.link_as(false, "arm64", MACOS13, &[input], &flags, success);
        }
    }
}
