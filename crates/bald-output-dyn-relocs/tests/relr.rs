#![cfg_attr(kani, feature(allocator_api, vec_push_within_capacity))]

use bald_address_domains::FileOffset;
use bald_elf_relr::{WordSize, encode};
use bald_elf_types::{Arch, SHF_ALLOC, SHT_RELR};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_records::relr::{EntrySize, RelrPass, ReservedTable, settle};
use bald_output_dyn_records::context::{RelocationInfo, RelocationLayout};
use bald_output_dyn_relocs::write_relr;
use bald_test_support_output_section::section;

fn emit(arch: Arch, words: &[u64], offset: u64, len: u64, out: &mut [u8]) -> anyhow::Result<()> {
    let size = EntrySize::of(arch);
    let width = size.bytes();
    let mut sec = section(b".relr.dyn", SHF_ALLOC, SHT_RELR, len, width, 0);
    sec.offset = FileOffset::new(offset);
    let layout = RelocationLayout {
        compare_reused: false,
        cet: None,
        arch,
        lld: true,
        outsecs: &[sec],
        placements: &[],
        got: &Default::default(),
        got_addr: 0,
        got_sec: None,
        iplt_resolvers: &[],
        iplt: &Default::default(),
        ifunc_sections: None,
        eh: None,
        abs64_sites: &[],
        auth_data_sites: None,
        global_flags: &[],
        merge: &[],
        values: &[],
        tls_base: 0,
        pie: true,
        shared: false,
        addends: &Default::default(),
        deletions: &Default::default(),
    };
    let info = RelocationInfo {
        tlsdesc: None,
        memtag: None,
        auth_relr: false,
        rela_dyn_sec: None,
        relr_dyn_sec: Some(OutputSectionId::from_u32(0)),
        rela_plt_sec: None,
        relacount: 0,
        plt_symbol_count: 0,
        glob_dat: &[],
        copies: &[],
        copy_aliases: &[],
        preemptible: &Default::default(),
        unaligned_base: None,
        dynsym_map: &Default::default(),
        loader: true,
    };
    // Vary the final section independently so even a settled encoding
    // must pass the writer's bounds and alignment checks.
    let reservation = ReservedTable { bytes: width * words.len() as u64, words };
    let RelrPass::Ready(table) = settle(&mut 0, Some(reservation), size, true) else { unreachable!() };
    write_relr(out, layout, info, table)
}

// Include one word on each side so an incorrect start or stride is observable.
fn write(arch: Arch, words: &[u64], slots: usize) -> Option<[u8; 48]> {
    let width = arch.word_size() as usize;
    let len = slots * width;
    let mut out = [0xa5; 48];
    if emit(arch, words, 8, len as u64, &mut out).is_err() {
        assert_eq!(out, [0xa5; 48]);
        return None;
    }
    #[cfg(not(kani))]
    {
        assert_eq!(out[..8], [0xa5; 8]);
        assert_eq!(out[len + 8..], [0xa5; 48][len + 8..]);
    }
    // A symbolic byte checks the entire complement without unrolling memcmp.
    #[cfg(kani)]
    {
        let i = usize::from(kani::any::<u8>());
        if i < out.len() && !(8..8 + len).contains(&i) {
            assert_eq!(out[i], 0xa5);
        }
    }
    Some(out)
}

fn entry(bytes: &[u8], width: usize, i: usize) -> u64 {
    let start = 8 + i * width;
    if width == 4 {
        u64::from(u32::from_le_bytes(bytes[start..start + 4].try_into().unwrap()))
    } else {
        u64::from_le_bytes(bytes[start..start + 8].try_into().unwrap())
    }
}

// Compare each application in order. A set comparison could hide double relocation.
// The cursor can legitimately leave the target address space after the last bit.
fn check(arch: Arch, size: WordSize, sites: &mut [u64], expected: &[u64], pad: bool) {
    let width = arch.word_size() as usize;
    let words = encode(sites, size);
    let count = words.len() + usize::from(pad);
    let out = write(arch, &words, count).unwrap();
    let mut next = 0;
    let mut cursor = 0u128;
    for i in 0..count {
        let w = entry(&out, width, i);
        if i == words.len() {
            assert_eq!(w, 1);
        } else {
            assert_eq!(w, words[i]);
        }
        if w & 1 == 0 {
            assert_eq!(expected[next], w);
            next += 1;
            cursor = u128::from(w) + width as u128;
        } else {
            let mut bits = w >> 1;
            while bits != 0 {
                let address = cursor + u128::from(bits.trailing_zeros()) * width as u128;
                assert_eq!(u128::from(expected[next]), address);
                next += 1;
                bits &= bits - 1;
            }
            cursor += (8 * width - 1) as u128 * width as u128;
        }
    }
    assert_eq!(next, expected.len());
}

#[cfg(kani)]
mod proofs {
    use super::check;
    use bald_elf_relr::WordSize;
    use bald_elf_types::Arch;

    #[allow(dead_code, reason = "called through kani::stub")]
    fn unexpected_error(_: &mut anyhow::Error) {
        panic!("writing a section with enough capacity must succeed")
    }

    #[allow(dead_code, reason = "called through kani::stub")]
    fn unexpected_trace(_: &std::backtrace::Backtrace, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        panic!("unexpected diagnostic")
    }

    #[allow(dead_code, reason = "called through kani::stub")]
    fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
        panic!("unexpected diagnostic")
    }

    // Exclude allocator growth in the encoder. Check that the bound suffices.
    #[allow(dead_code, reason = "called through kani::stub")]
    fn empty<T>() -> Vec<T> {
        Vec::with_capacity(3)
    }

    #[allow(dead_code, reason = "called through kani::stub")]
    fn reserved_push<T, A: std::alloc::Allocator>(words: &mut Vec<T, A>, word: T) {
        assert!(words.push_within_capacity(word).is_ok());
    }

    #[kani::proof]
    #[kani::stub(std::fmt::format, unexpected_format)]
    #[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
    #[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error)]
    #[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
    #[kani::stub(std::vec::Vec::new, empty)]
    #[kani::stub(std::vec::Vec::push, reserved_push)]
    #[kani::unwind(4)]
    fn elf64_pairs() {
        let (a, b, pad): (u64, u64, bool) = kani::any();
        kani::assume((a | b) & 1 == 0);
        let expected = [a.min(b), a.max(b)];
        check(Arch::X86_64, WordSize::Eight, &mut [a, b], &expected[..if a == b { 1 } else { 2 }], pad);
        kani::cover!(a == b && pad, "duplicate and padding");
        kani::cover!(a > b && a - b == 504, "last bitmap slot after sorting");
        kani::cover!(a < b && b - a == 2, "distinct residues");
    }

    #[kani::proof]
    #[kani::stub(std::fmt::format, unexpected_format)]
    #[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
    #[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error)]
    #[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
    #[kani::stub(std::vec::Vec::new, empty)]
    #[kani::stub(std::vec::Vec::push, reserved_push)]
    #[kani::unwind(4)]
    fn elf32_pairs() {
        let (a, b, pad): (u32, u32, bool) = kani::any();
        let (a, b) = (u64::from(a), u64::from(b));
        kani::assume((a | b) & 1 == 0);
        let expected = [a.min(b), a.max(b)];
        check(Arch::X86, WordSize::Four, &mut [a, b], &expected[..if a == b { 1 } else { 2 }], pad);
        kani::cover!(a == b && pad, "duplicate and padding");
        kani::cover!(a > b && a - b == 124, "last bitmap slot after sorting");
        kani::cover!(a < b && b - a == 2, "distinct residues");
    }
}

#[test]
fn emitted_sites_and_short_sections() {
    for (arch, size, maximum) in
        [(Arch::X86, WordSize::Four, u64::from(u32::MAX)), (Arch::X86_64, WordSize::Eight, u64::MAX)]
    {
        let w = arch.word_size();
        let n = w * 8 - 1;
        let base = 0x1000;
        let alphabet = [
            base,
            base + 2,
            base + w,
            base + 2 * w,
            base + (n - 1) * w,
            base + n * w,
            base + (n + 1) * w,
            base + 2 * n * w,
            maximum - w + 1,
        ];
        for count in 0..=3 {
            for mut choice in 0..alphabet.len().pow(count) {
                let sites: Vec<_> = (0..count)
                    .map(|_| {
                        let site = alphabet[choice % alphabet.len()];
                        choice /= alphabet.len();
                        site
                    })
                    .collect();
                let mut expected = sites.clone();
                expected.sort();
                expected.dedup();
                for pad in [false, true] {
                    check(arch, size, &mut sites.clone(), &expected, pad);
                }
                let words = encode(&mut sites.clone(), size);
                if !words.is_empty() {
                    assert!(write(arch, &words, words.len() - 1).is_none());
                }
            }
        }
    }
}

#[test]
fn moving_a_site_preserves_size_but_changes_the_bitmap() {
    let image = |second| {
        let words = encode(&mut [0x1000, second], WordSize::Eight);
        assert_eq!(words.len(), 2);
        write(Arch::X86_64, &words, 2).unwrap()
    };
    assert_eq!(entry(&image(0x1008), 8, 1), 3);
    assert_eq!(entry(&image(0x1010), 8, 1), 5);
}

#[test]
fn malformed_reservations_leave_the_file_untouched() {
    for arch in [Arch::X86, Arch::X86_64] {
        let width = arch.word_size();
        for (offset, len) in [
            (8, width),
            (8, 2 * width + 1),
            (8, 3 * width - 1),
            (33 - 2 * width, 2 * width),
            (u64::MAX - width, 2 * width),
        ] {
            let mut out = [0xa5; 32];
            assert!(emit(arch, &[0x1000, 3], offset, len, &mut out).is_err());
            assert_eq!(out, [0xa5; 32]);
        }
    }
}

#[cfg(not(kani))]
#[test]
#[allow(clippy::disallowed_methods, reason = "test entry point for the parallel byte swap")]
fn every_slot_of_a_long_table_matches_the_payload_and_padding() {
    for (arch, class) in [(Arch::X86, WordSize::Four), (Arch::X86_64, WordSize::Eight)] {
        let width = arch.word_size();
        let mut sites: Vec<_> = (1..=32_769).flat_map(|i| [i * 4096, i * 4096 + width]).collect();
        let words = encode(&mut sites, class);
        assert_eq!(words.len(), 65_538);
        let size = width as usize;
        // Cross the parallel swap threshold at both widths and leave
        // three padding words in the final partial chunk.
        let len = (1 << 20) + 3 * size;
        let mut out = vec![0xa5; len + 16];
        emit(arch, &words, 8, len as u64, &mut out).unwrap();
        for i in 0..len / size {
            let expected = if i >= words.len() {
                1
            } else if i.is_multiple_of(2) {
                (i as u64 / 2 + 1) * 4096
            } else {
                3
            };
            assert_eq!(entry(&out, size, i), expected);
        }
        let section = &mut out[8..8 + len];
        bald_par::Par::enter(|par| bald_elf_byteorder::swap_words(par, section, size));
        for (i, bytes) in section.chunks_exact(size).enumerate() {
            let expected = words.get(i).copied().unwrap_or(1).to_be_bytes();
            assert_eq!(bytes, &expected[8 - size..], "big-endian slot {i}");
        }
        assert_eq!(out[..8], [0xa5; 8]);
        assert_eq!(out[8 + len..], [0xa5; 8]);
    }
}
