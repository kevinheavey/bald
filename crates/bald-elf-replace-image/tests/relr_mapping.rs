//! Check pointer identity and exercise the full parser alongside the
//! extracted ELF64 byte and offset proofs in verification/aeneas.
use bald_elf_replace_elf::{Dyn, Elf, Segment, span, u64_at};
use bald_elf_replace_image::Dynamic;
use bald_elf_types::{DT_RELR, DT_RELRSZ, PT_LOAD};

fn load(offset: u64, vaddr: u64) -> Segment {
    Segment { kind: PT_LOAD, flags: 6, offset, vaddr, filesz: 16, memsz: 24, align: 8 }
}

fn headers(a: Segment, b: Segment) -> [u8; 216] {
    let mut file = [0; 216];
    file[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    file[16] = 3;
    file[18] = 62;
    file[20] = 1;
    file[32] = 64;
    file[52] = 64;
    file[54] = 56;
    file[56] = 2;
    file[64..120].copy_from_slice(&a.encode());
    file[120..176].copy_from_slice(&b.encode());
    file
}

#[test]
fn first_loaded_byte_selects_the_original_file_slice() {
    let a = load(176, 0x1000);
    let b = load(200, 0x2000);
    let image = headers(a, b);
    let elf = Elf::parse(&image).unwrap();
    assert_eq!(elf.segments, [a, b]);
    assert_eq!(u64_at(&image, 64 + 24), Some(a.vaddr));
    assert_eq!(u64_at(&image, 120 + 24), Some(b.vaddr));
    let read = |vaddr, len| elf.offset_of(vaddr).and_then(|at| span(elf.data, at, len));
    for seg in [a, b] {
        for i in 0..seg.filesz {
            let at = (seg.offset + i) as usize;
            for len in [0, 1, 8, seg.filesz - i, u64::MAX] {
                let got = read(seg.vaddr + i, len);
                if len <= (image.len() - at) as u64 {
                    let view = got.unwrap();
                    assert_eq!(view.len() as u64, len);
                    assert_eq!(view.as_ptr(), image[at..].as_ptr());
                } else {
                    assert!(got.is_none());
                }
            }
        }
        for i in seg.filesz..seg.memsz {
            assert!(read(seg.vaddr + i, 0).is_none());
        }
    }
}

#[test]
fn overlapping_loads_and_saturated_end() {
    let a = load(176, u64::MAX - 8);
    let image = headers(a, load(200, a.vaddr));
    let elf = Elf::parse(&image).unwrap();
    assert_eq!(elf.offset_of(a.vaddr), Some(176));
    assert_eq!(elf.offset_of(u64::MAX - 1), Some(183));
    assert_eq!(elf.offset_of(u64::MAX), None);
}

#[test]
fn repeated_tags_keep_the_first_destination_above_four_gib() {
    for (first, last) in [(DT_RELR, DT_RELRSZ), (DT_RELRSZ, DT_RELR)] {
        let start = u64::MAX - 48;
        let row = |tag, value| Dyn { tag, value };
        let first = first as u64;
        let last = last as u64;
        let d = Dynamic {
            entries: vec![(start, row(first, 1)), (start + 16, row(first, 2)), (start + 32, row(last, 3))],
        };
        assert_eq!(d.get(first), Some((start, 1)));
        assert_eq!(d.get(last), Some((start + 32, 3)));
    }
}
