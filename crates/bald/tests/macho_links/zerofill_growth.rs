#![cfg(target_os = "linux")]
//! Growing zerofill, common and thread-local zerofill storage adds no file
//! payload: the bytes still read as zero and the neighbouring data keeps
//! its values, fresh, retained and by ld64.lld.

use crate::dylib_link_fixture::{ARCHES, DylibLinks};
use crate::elf_carrier::run_carrier;
use bald_test_support_macho::image::segments;
use bald_test_support_macho::lld_pairs::Image;

/// A probe that exits 42 when `_zero`'s first and last bytes and
/// `_common`'s first are zero.
fn zero_probe(arch: &str, amount: u64) -> String {
    let last = amount - 1;
    if arch == "x86_64" {
        format!(
            "cmpb $0,_zero(%rip)\njne 1f\ncmpb $0,_zero+{last}(%rip)\njne 1f\ncmpb $0,_common(%rip)\njne 1f\n\
             mov $42,%edi\njmp 2f\n1:mov $99,%edi\n2:mov $60,%eax\nsyscall\n"
        )
    } else {
        format!(
            "adrp x0,_zero@PAGE\nadd x0,x0,_zero@PAGEOFF\nldrb w1,[x0]\ncbnz w1,1f\nmov x2,#{last}\nldrb w1,[x0,x2]\n\
             cbnz w1,1f\nadrp x0,_common@PAGE\nadd x0,x0,_common@PAGEOFF\nldrb w1,[x0]\ncbnz w1,1f\nmov x0,#42\n\
             b 2f\n1:mov x0,#99\n2:mov x8,#93\nsvc #0\n"
        )
    }
}

#[test]
fn zerofill_growth_has_no_file_payload() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let mut previous = None;
        for amount in [16u64, 131_072, 8] {
            let obj = t.cc_named(
                arch,
                "zerofill",
                &format!(
                    ".text\n.globl _f\n_f:ret\n.data\n.globl _value\n_value:.quad 0x12345678\n.text\n.globl _probe\n\
                     _probe:\n{}.zerofill __DATA,__bss,_zero,{amount},4\n.comm _common,{amount},5\n\
                     .tbss _tls,{amount},4\n.section __LATER,__payload,regular\n.globl _later\n_later:.quad 0xabcdef\n",
                    zero_probe(arch, amount)
                ),
            );
            for (reference, cache) in [(true, false), (false, false), (false, true)] {
                let what = (arch, amount, reference, cache);
                let path = t.link(arch, &[&obj], &[], reference, cache);
                run_carrier(&path, "_probe", arch, t.md.dir.path());
                let image = Image::read(&path);
                assert_eq!(image.u64(image.value("_value")), 0x1234_5678, "{what:?}");
                assert_eq!(image.u64(image.value("_later")), 0xab_cdef, "{what:?}");
                let bss = image.section("__DATA", "__bss").unwrap();
                let (zero, size, offset) = (bss.address, bss.size, bss.file_offset);
                assert!(size >= amount, "{what:?}");
                assert_eq!(offset, 0, "{what:?}");
                let mut payloads = Vec::new();
                for segment in segments(&image.data) {
                    assert!(segment.filesize <= segment.vmsize, "{what:?} {segment:?}");
                    assert!(segment.fileoff + segment.filesize <= image.data.len() as u64, "{what:?} {segment:?}");
                    if segment.name == "__DATA" {
                        assert!(segment.vmaddr + segment.vmsize >= zero + size, "{what:?} {segment:?}");
                        assert!(
                            segment.vmaddr + segment.filesize <= zero.next_multiple_of(16384),
                            "{what:?} {segment:?}"
                        );
                    }
                    if segment.filesize != 0 {
                        payloads.push((segment.fileoff, segment.fileoff + segment.filesize));
                    }
                }
                payloads.sort();
                assert!(payloads.windows(2).all(|pair| pair[0].1 <= pair[1].0), "{what:?} {payloads:?}");
                if !reference && !cache {
                    let length = image.data.len();
                    if let Some(previous) = previous {
                        assert!(length.abs_diff(previous) < 4096, "{what:?}: {previous} -> {length}");
                    }
                    previous = Some(length);
                }
            }
        }
    }
}

/// An `S_GB_ZEROFILL` (type 0xc) input section has no file contents, like
/// `S_ZEROFILL`: ld64 and ld64.lld lay it out as zerofill. Neither clang
/// nor llvm-mc can name the type, so the object's `__DATA,__gbz` header is
/// patched from `S_ZEROFILL`. Read as file-backed, the section was refused
/// (its bytes lie past the end of the object) or copied the object's own
/// header into the image.
#[test]
fn gb_zerofill_sections_have_no_file_payload() {
    let Some(t) = DylibLinks::with_tools() else { return };
    let amount = 1u64 << 20;
    for arch in ARCHES {
        let obj = t.cc_named(
            arch,
            "gb_zerofill",
            &format!(
                ".text\n.globl _f\n_f:ret\n.data\n.globl _value\n_value:.quad 0x12345678\n\
                 .zerofill __DATA,__gbz,_big,{amount},4\n"
            ),
        );
        let mut bytes = std::fs::read(&obj).unwrap();
        // section_64: sectname[16], segname[16], addr, size, offset, align,
        // reloff, nreloc, then flags at byte 64.
        let header =
            bytes.windows(32).position(|w| w.starts_with(b"__gbz\0") && w[16..].starts_with(b"__DATA\0")).unwrap();
        let flags = header + 64;
        assert_eq!(bytes[flags], 0x1, "{arch}: __gbz is not S_ZEROFILL");
        bytes[flags] = 0xc;
        std::fs::write(&obj, bytes).unwrap();
        for cache in [false, true] {
            let what = (arch, cache);
            let path = t.link(arch, &[&obj], &[], false, cache);
            let image = Image::read(&path);
            assert_eq!(image.u64(image.value("_value")), 0x1234_5678, "{what:?}");
            let gbz = image.section("__DATA", "__gbz").unwrap();
            assert!(gbz.size >= amount, "{what:?}");
            assert_eq!(gbz.file_offset, 0, "{what:?}");
            assert!((image.data.len() as u64) < amount, "{what:?}: {} bytes", image.data.len());
            let data = segments(&image.data).into_iter().find(|s| s.name == "__DATA").unwrap();
            assert!(data.vmaddr + data.filesize <= gbz.address.next_multiple_of(16384), "{what:?} {data:?}");
        }
    }
}
