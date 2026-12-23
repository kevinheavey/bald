//! Every relocation type on every instruction it can patch: random addends,
//! registers and targets must give the bytes lld-link writes.

use crate::lld_link_fixture::{ARCHES, Arch, Fixture, Image, LINKERS};
use bald_test_support_pe::coff_object::{RawSymbol, TEXT, section, sym};
use bald_test_support_relink_rng::Rng;

/// `.data`, 16-byte aligned.
const DATA: u32 = 0xc050_0040;
/// Past what a section-relative low 12 bits hold.
const DATA_SIZE: u32 = 0x3000;
const LABELS: u32 = 16;

/// The ARM64 unsigned-immediate loads and stores (and PRFM), with the
/// base-two logarithm of the access each scales its offset by.
fn arm64_accesses() -> impl Iterator<Item = (u32, u32)> {
    (0..32).filter_map(|bits: u32| {
        let (size, vector, opcode) = (bits >> 3, bits >> 2 & 1, bits & 3);
        let word = size << 30 | 0x3900_0000 | vector << 26 | opcode << 22;
        match (vector, size, opcode) {
            (0, 2 | 3, 3) => None,
            (1, 0, 2 | 3) => Some((word, 4)),
            (1, _, 2 | 3) => None,
            _ => Some((word, size)),
        }
    })
}

/// What a site's field may refer to.
#[derive(Clone, Copy)]
enum Target {
    Code,
    /// Data at a multiple of this many bytes.
    Data(u32),
}

/// The relocation type, field bytes and target of a random site.
fn site(arch: Arch, rng: &mut Rng) -> (u16, Vec<u8>, Target) {
    let immediate = rng.range(0, 1 << 12);
    let small = i64::from(rng.range(0, 0x2000)) - 0x1000;
    let kinds: &[u16] = match arch {
        Arch::X64 => &[1, 2, 3, 4, 5, 6, 7, 8, 9, 0xa, 0xb],
        Arch::I386 => &[6, 7, 0xa, 0xb, 0x14],
        // Without ADDR32, for which only Bald writes a base relocation.
        Arch::Arm64 => &[2, 3, 4, 5, 6, 7, 7, 7, 8, 9, 0xa, 0xb, 0xb, 0xb, 0xd, 0xe, 0xf, 0x10, 0x11],
    };
    let kind = *rng.pick(kinds);
    let registers = rng.range(0, 1 << 10);
    let word = match (arch, kind) {
        (Arch::X64, 1) | (Arch::Arm64, 0xe) => return (kind, small.to_le_bytes().to_vec(), Target::Data(1)),
        (Arch::X64 | Arch::I386, 0xa) | (Arch::Arm64, 0xd) => return (kind, vec![0; 2], Target::Data(1)),
        (Arch::X64 | Arch::I386, _) | (Arch::Arm64, 2 | 8 | 0x11) => small as u32,
        // Not with addends: LLD ors the distance into a branch's field.
        (_, 3) => 0x1400_0000 | rng.range(0, 2) << 31,
        (_, 0xf) => [0x5400_0000, 0x3400_0000, 0xb500_0000][rng.below(3)] | registers & 15,
        (_, 0x10) => 0x3600_0000 | rng.range(0, 64) << 19 | registers & 31,
        (_, 4 | 5) => {
            let page = u32::from(kind == 4);
            let immediate = (immediate & 63).wrapping_sub(32);
            page << 31 | 0x1000_0000 | (immediate & 3) << 29 | (immediate >> 2 & 0x7_ffff) << 5 | registers & 31
        }
        (_, 6 | 9) => 0x9100_0000 | immediate << 10 | registers,
        (_, 0xa) => 0x9140_0000 | immediate << 10 | registers,
        _ => {
            let accesses: Vec<_> = arm64_accesses().collect();
            let (word, scale) = *rng.pick(&accesses);
            let word = word | immediate << 10 | registers;
            return (kind, word.to_le_bytes().to_vec(), Target::Data(1 << scale));
        }
    };
    let target = if arch == Arch::Arm64 && matches!(kind, 3 | 0xf | 0x10) { Target::Code } else { Target::Data(1) };
    (kind, word.to_le_bytes().to_vec(), target)
}

#[test]
fn relocated_fields_match_lld_link() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    for (seed, arch) in (0..).zip(ARCHES) {
        let rng = &mut Rng::new(seed);
        let mut code = [0xd65f_03c0u32.to_le_bytes(), [0xc3; 4]][usize::from(arch != Arch::Arm64)].to_vec();
        let entry = format!("{}entry", arch.prefix());
        let mut symbols: Vec<RawSymbol> = vec![sym(&entry, 0, 1, 2)];
        symbols.extend((0..LABELS).map(|label| sym(&format!("c{label}"), label * 4, 1, 2)));
        // One label for each multiple of 1, 2, 4, 8 and 16 bytes, and more.
        let data = symbols.len() as u32;
        let offsets: Vec<u32> = (0..64).map(|i| rng.range(0, DATA_SIZE >> (i % 5)) << (i % 5)).collect();
        symbols.extend((0..).zip(&offsets).map(|(label, &offset)| sym(&format!("d{label}"), offset, 2, 2)));
        let mut relocations = Vec::new();
        for _ in 0..4000 {
            if arch == Arch::Arm64 {
                code.resize(code.len().next_multiple_of(4), 0);
            }
            let (kind, field, target) = site(arch, rng);
            let symbol = match target {
                Target::Code => 1 + rng.range(0, LABELS),
                Target::Data(align) => loop {
                    let label = rng.range(0, offsets.len() as u32);
                    if offsets[label as usize].is_multiple_of(align) {
                        break data + label;
                    }
                },
            };
            relocations.push((code.len() as u32, symbol, kind));
            code.extend(field);
        }
        let sections =
            [section(".text", &code, TEXT, &relocations), section(".data", &[0; DATA_SIZE as usize], DATA, &[])];
        let machine = [0x8664, 0x14c, 0xaa64][seed as usize];
        let object = f.object("fields", &sections, &symbols, machine);
        // Below 4 GiB, where a 32-bit address fits.
        let [bald, lld] = LINKERS.map(|linker| f.raw(linker, &[&object], &["/base:0x10000"]));
        assert_eq!(
            bald.sections.iter().map(|s| (&s.name, s.rva, s.size)).collect::<Vec<_>>(),
            lld.sections.iter().map(|s| (&s.name, s.rva, s.size)).collect::<Vec<_>>()
        );
        let text = |image: &Image| image.section(b".text").to_vec();
        let (ours, theirs) = (text(&bald), text(&lld));
        for &(at, symbol, kind) in &relocations {
            let at = at as usize;
            assert_eq!(
                ours[at..at + 2],
                theirs[at..at + 2],
                "{arch:?} type {kind:#x} at {at:#x} to {}, input {:02x?}: {:02x?} is not {:02x?}",
                symbols[symbol as usize].name,
                &code[at..(at + 8).min(code.len())],
                &ours[at..(at + 8).min(ours.len())],
                &theirs[at..(at + 8).min(theirs.len())],
            );
        }
        assert!(ours == theirs, "{arch:?}: .text differs");
        assert!(bald.section(b".reloc") == lld.section(b".reloc"), "{arch:?}: base relocations differ");
    }
}

/// An access of 2 bytes or more scales its offset, so a target at half its
/// size cannot be encoded, and one at its size can.
#[test]
fn misaligned_arm64_accesses_are_refused_like_lld_link() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    for (word, scale) in arm64_accesses().filter(|&(_, scale)| scale > 0) {
        for kind in [7, 0xb] {
            for (offset, links) in [(1 << scale, true), (1 << (scale - 1), false)] {
                let code = [0xd65f_03c0, word].map(u32::to_le_bytes).concat();
                let sections = [section(".text", &code, TEXT, &[(4, 1, kind)]), section(".data", &[0; 32], DATA, &[])];
                let symbols = [sym("entry", 0, 1, 2), sym("target", offset, 2, 2)];
                let object = f.object("access", &sections, &symbols, 0xaa64);
                let [bald, lld] = LINKERS.map(|linker| {
                    let image = f.raw_link(linker, &[&object], &[], links).0;
                    image.map(|image| image.section(b".text").to_vec())
                });
                assert_eq!(bald, lld, "{word:#x} type {kind:#x} offset {offset}");
            }
        }
    }
}
