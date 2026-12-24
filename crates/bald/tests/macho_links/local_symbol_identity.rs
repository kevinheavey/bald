//! Local definitions keep their object's identity: a local name never
//! binds to another object's global, private commons can be stripped, and
//! equally named local personalities keep separate GOT slots, as in
//! ld64.lld.

use crate::dylib_link_fixture::{ARCHES, DylibLinks};
use bald_test_support_macho::lld_pairs::Image;
use bald_test_support_macho::macho::objdump;
use bald_test_support_macho_decode::unwind;

fn got(image: &Image) -> (u64, u64) {
    let got = image.section("__DATA_CONST", "__got").unwrap();
    (got.address, got.size)
}

#[test]
fn local_symbol_name_does_not_reach_another_objects_global() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let local = t.cc(arch, ".data\n.globl _entry\n_entry:.quad _same\n_same:.quad 123\n.subsections_via_symbols\n");
        let global = t.cc(arch, ".data\n.globl _same\n_same:.quad _missing\n.subsections_via_symbols\n");
        for reference in [true, false] {
            let flags = ["-dead_strip", "-exported_symbol", "_entry"];
            let image = Image::read(&t.link(arch, &[&local, &global], &flags, reference, false));
            assert_eq!(image.u64(image.u64(image.value("_entry"))), 123, "{arch} reference={reference}");
        }
    }
}

#[test]
fn local_function_call_does_not_take_a_same_named_weak_globals_stub() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let (call, ret) = if arch == "arm64" { ("bl", "ret") } else { ("callq", "retq") };
        let body = |value| {
            if arch == "arm64" { format!("mov w0, #{value}\n{ret}") } else { format!("movl ${value}, %eax\n{ret}") }
        };
        let local = t.cc(
            arch,
            &format!(
                ".text\n_helper:\n{}\n.globl _a_call\n_a_call:\n{call} _helper\n{ret}\n.subsections_via_symbols\n",
                body(1)
            ),
        );
        let weak = t.cc(
            arch,
            &format!(
                ".text\n.globl _helper\n.weak_definition _helper\n_helper:\n{}\n.globl _b_call\n_b_call:\n{call} _helper\n{ret}\n.subsections_via_symbols\n",
                body(2)
            ),
        );
        for reference in [true, false] {
            let image = Image::read(&t.link(arch, &[&local, &weak], &[], reference, false));
            let site = image.value("_a_call");
            let destination = if arch == "arm64" {
                let offset = ((image.u32(site) << 6) as i32 >> 4) as i64;
                site.wrapping_add_signed(offset)
            } else {
                let offset = image.u32(site + 1) as i32 as i64;
                (site + 5).wrapping_add_signed(offset)
            };
            let first = image.bytes(destination, 4).to_vec();
            let expected: &[u8] = if arch == "arm64" { &0x5280_0020u32.to_le_bytes() } else { &[0xb8, 1, 0, 0] };
            assert_eq!(first, expected, "{arch} reference={reference}: _a_call reaches {destination:#x}");
        }
    }
}

/// A pointer to a local symbol is rebased to that symbol even where another
/// object exports a weak definition of the same name, which dyld coalesces
/// and only that object's own pointer binds to.
#[test]
fn pointer_to_a_local_symbol_does_not_weak_bind_a_same_named_global() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let local = t.cc(arch, ".data\n_helper:.quad 1\n.globl _pa\n_pa:.quad _helper\n.subsections_via_symbols\n");
        let weak = t.cc(
            arch,
            ".data\n.globl _helper\n.weak_definition _helper\n_helper:.quad 2\n\
             .globl _pb\n_pb:.quad _helper\n.subsections_via_symbols\n",
        );
        for reference in [true, false] {
            let image = t.link(arch, &[&local, &weak], &[], reference, false);
            let binds = objdump(&["--macho", "--bind", "--weak-bind"], &image);
            assert_eq!(binds.lines().filter(|line| line.contains("_helper")).count(), 1, "{arch} {reference}: {binds}");
        }
    }
}

/// A call to a local function needs no stub where another object exports a
/// weak definition of the name: the slot of an unused one was bound by name.
#[test]
fn a_local_functions_call_does_not_import_a_weak_global() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let (call, ret) = if arch == "arm64" { ("bl", "ret") } else { ("callq", "retq") };
        let end = ".subsections_via_symbols\n";
        let local = t.cc(arch, &format!(".text\n.globl _f\n_f:\n{call} _helper\n{ret}\n_helper: {ret}\n{end}"));
        let weak = t.cc(arch, &format!(".text\n.globl _helper\n.weak_definition _helper\n_helper: {ret}\n{end}"));
        for reference in [true, false] {
            let image = t.link(arch, &[&local, &weak], &["-dead_strip"], reference, false);
            let binds = objdump(&["--macho", "--bind", "--weak-bind", "--lazy-bind"], &image);
            assert!(!binds.contains("_helper"), "{arch} reference={reference}: {binds}");
        }
    }
}

/// A personality the link allocates as a common is defined in the image:
/// its slot holds the common's address rather than binding the name, and a
/// direct call to it does not look for an import stub.
#[test]
fn personality_defined_as_a_common_is_not_imported() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let call = if arch == "arm64" { "bl" } else { "callq" };
        let personality = t.cc(
            arch,
            &format!(
                ".text\n.globl _f\n_f:\n.cfi_startproc\n.cfi_personality 155, ___gxx_personality_v0\n\
                 {call} ___gxx_personality_v0\nret\n.cfi_endproc\n.subsections_via_symbols\n"
            ),
        );
        let common = t.cc(arch, ".comm ___gxx_personality_v0,8,3\n");
        let flags = ["-undefined", "dynamic_lookup"];
        let image = t.link(arch, &[&personality, &common], &flags, false, false);
        let binds = objdump(&["--macho", "--bind", "--weak-bind", "--lazy-bind"], &image);
        assert!(!binds.contains("___gxx_personality_v0"), "{arch}: {binds}");
    }
}

#[test]
fn private_common_can_be_dead_stripped_from_a_dylib() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let obj = t.cc(arch, ".text\n.globl _f\n_f:ret\n.private_extern _hidden\n.comm _hidden,4096,4\n");
        for reference in [true, false] {
            let image = Image::read(&t.link(arch, &[&obj], &["-dead_strip"], reference, false));
            assert!(!image.has("_hidden"), "{arch} reference={reference}");
            assert!(image.section("__DATA", "__common").is_none(), "{arch} {reference}");
        }
        let image = Image::read(&t.link(arch, &[&obj], &["-dead_strip", "-u", "_hidden"], false, false));
        assert!(image.has("_hidden"), "{arch}");
    }
}

#[test]
fn local_personalities_keep_their_object_identity() {
    let Some(t) = DylibLinks::with_tools() else { return };
    let flags = ["-dead_strip", "-exported_symbol", "_f", "-exported_symbol", "_g"];
    for arch in ARCHES {
        let source = |name: &str, body: &str| {
            t.cc_named(
                arch,
                &format!("{arch}-personality{name}"),
                &format!(
                    ".text\n.globl {name}\n{name}:\n.cfi_startproc\n.cfi_personality 155, _personality\n{body}\
                     .cfi_endproc\n_personality:ret\n.subsections_via_symbols\n"
                ),
            )
        };
        let objects = [source("_f", "ret\n"), source("_g", "ret\n")];
        let inputs = [objects[0].as_path(), &objects[1]];
        for reference in [true, false] {
            let image = Image::read(&t.link(arch, &inputs, &flags, reference, false));
            let (got, size) = got(&image);
            assert_eq!(size, 16, "{arch} reference={reference}");
            let (first, second) = (image.u64(got), image.u64(got + 8));
            assert!(first > 0 && second > 0 && first != second, "{arch} reference={reference}: {first:#x} {second:#x}");
            // Each compact-unwind personality array entry names its own slot.
            let unwind = image.section("__TEXT", "__unwind_info").unwrap().address;
            let offset = u64::from(image.u32(unwind + 12));
            let count = u64::from(image.u32(unwind + 16));
            if arch == "arm64" || count != 0 {
                assert_eq!(count, 2, "{arch} reference={reference}");
                let entries: Vec<u64> = (0..count).map(|i| u64::from(image.u32(unwind + offset + i * 4))).collect();
                assert!(entries.contains(&got) && entries.contains(&(got + 8)), "{arch} {reference}: {entries:x?}");
            } else {
                // x86 CFI personalities may stay encoded in __eh_frame;
                // their GOT pointers above must still remain distinct.
                assert!(image.section("__TEXT", "__eh_frame").is_some(), "{arch}");
            }
        }
        t.link(arch, &inputs, &flags, false, true);
        source("_f", "nop\nnop\nret\n");
        let image = Image::read(&t.link(arch, &inputs, &flags, false, true));
        let (got, _) = got(&image);
        let slots = [image.u64(got), image.u64(got + 8)];
        assert_ne!(slots[0], slots[1], "{arch}");
        let ret: &[u8] = if arch == "arm64" { &[0xc0, 0x03, 0x5f, 0xd6] } else { &[0xc3] };
        for address in slots {
            assert_eq!(image.bytes(address, ret.len()), ret, "{arch} {address:#x}");
        }
    }
}

/// A compact-unwind record may name an exception table another object
/// defines; the entry keeps its LSDA, as in ld64.lld.
#[test]
fn compact_unwind_lsda_defined_in_another_object_is_kept() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let function = t.cc(
            arch,
            ".text\n.globl _f\n.p2align 2\n_f:ret\n.section __LD,__compact_unwind,regular,debug\n\
             .quad _f\n.long 1\n.long 0x02000000\n.quad ___gxx_personality_v0\n.quad _table\n\
             .subsections_via_symbols\n",
        );
        let table = t.cc(arch, ".section __TEXT,__gcc_except_tab\n.globl _table\n_table: .long 0xff, 0\n");
        let flags = ["-undefined", "dynamic_lookup"];
        for reference in [true, false] {
            let path = t.link(arch, &[&function, &table], &flags, reference, false);
            let image = Image::read(&path);
            let (function, table) = (image.value("_f") as u32, image.value("_table") as u32);
            let entries = unwind::entries(&std::fs::read(&path).unwrap()).unwrap();
            let entry = entries.iter().find(|entry| entry.function == function).unwrap();
            assert_eq!(entry.lsda, Some(table), "{arch} reference={reference}: {entries:?}");
            assert!(entry.personality.is_some(), "{arch} reference={reference}: {entries:?}");
            // ld64.lld writes the descriptor but keeps the input's encoding.
            assert!(reference || entry.has_lsda(), "{arch}: {entries:?}");
        }
    }
}

/// An assembler writes a 4-byte LSDA encoding's field at that size, leaving
/// 28-byte records that a 32-byte stride would misread; the section is refused.
#[test]
fn compact_unwind_with_short_records_is_refused() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let short = t.cc(
            arch,
            ".text\n.globl _f\n.p2align 2\n_f:ret\n.section __LD,__compact_unwind,regular,debug\n\
             .quad _f\n.long 1\n.long 0x02000000\n.quad 0\n.long 0\n",
        );
        t.link_expecting(arch, &[&short], &[], false, false, false);
    }
}
