use super::{DynsymTables, Par, order};
use bald_dso_gnu_hash::{GnuHash, Lookup};
use bald_elf_abi::Sym;
use bald_elf_hash::GnuHashShape;
use bald_elf_types::{Arch, STB_GLOBAL, STB_WEAK, VERSYM_HIDDEN};
use bald_input_types::{DynamicSymbolId, GlobalId};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_types::{DynStringOffset, DynamicSymbolHash, DynsymMap};
use bald_output_dyn_meta::{HashLayout, write_hash_tables};
use bald_test_support_output_section::section;

// Input rows supply the spelling, binding and version. Carry the original
// identity as st_value so a wrong definition with the right name fails.
fn check<const N: usize>(par: &Par, names: &[u8; N], mask: u8, cached: bool, elf32: bool, query: u8) -> Option<usize> {
    let mut ids = Vec::with_capacity(N);
    let mut map = DynsymMap::default();
    map.make_dense(N);
    let mut offsets = Vec::with_capacity(N);
    let mut hashes = Vec::with_capacity(N);
    let mut strings = vec![0; 2 * N + 1];
    let mut versions = vec![0; N + 1];
    let mut weak = [false; N];
    let mut expected = None;
    let mut a = 0;
    for (i, &name) in names.iter().enumerate() {
        let global = GlobalId::from_usize_unchecked(i);
        ids.push(global);
        map.insert(global, DynamicSymbolId::from_usize_unchecked(i + 1));
        offsets.push(DynStringOffset::from_usize_unchecked(2 * i + 1));
        strings[2 * i + 1] = name;
        if cached {
            hashes.push(DynamicSymbolHash::from((0, 5381 * 33 + u32::from(name))));
        }
        let hidden = name == b'A' && mask & (8 << a) != 0;
        weak[i] = name == b'A' && mask & (1 << a) != 0;
        a += usize::from(name == b'A');
        versions[i + 1] = if hidden { 2 | VERSYM_HIDDEN } else { 2 };
        // Independent linear scan before any table moves.
        if name == query && !hidden && expected.is_none_or(|old: usize| weak[old] && !weak[i]) {
            expected = Some(i);
        }
    }
    let original = versions.clone();
    let symoffset = DynamicSymbolId::from_u32(1);
    order(
        par,
        DynsymTables {
            dynstr: &strings,
            dynsyms: &mut ids,
            name_offsets: &mut offsets,
            hashes: &mut hashes,
            map: &mut map,
            aliases: &mut [],
            versym: &mut versions,
            symoffset,
        },
        true,
        false,
    );

    let null = Sym { st_name: 0, st_info: 0, st_other: 0, st_shndx: 0, st_value: 0, st_size: 0 };
    let mut symbols = vec![null; N + 1];
    assert_eq!(ids.len(), N);
    assert_eq!(versions.len(), N + 1);
    assert_eq!(offsets.len(), N);
    for k in 0..N {
        let global = ids[k];
        let i = global.index();
        assert_eq!(map.index(global).index(), k + 1);
        assert_eq!(offsets[k].index(), 2 * i + 1);
        symbols[k + 1] = Sym {
            st_name: offsets[k].get(),
            st_info: (if weak[i] { STB_WEAK } else { STB_GLOBAL }) << 4,
            st_shndx: 1,
            st_value: i as u64,
            ..null
        };
    }
    // Keep the exact length visible to the verifier after the parallel gather.
    // With two buckets, order computes any hashes missing on entry.
    let hash_count = if cached || N == 8 { N } else { 0 };
    assert_eq!(hashes.len(), hash_count);
    let arch = if elf32 { Arch::X86 } else { Arch::X86_64 };
    let word = arch.word_size();
    let shape = GnuHashShape::new(N as u32, word as u32 * 8);
    let size = shape.table_size(N as u32, word);
    let sections = [section(b"", 0, 1, size, 8, 0)];
    let layout = HashLayout {
        arch,
        outsecs: &sections,
        dynstr: &strings,
        dynsym_hashes: &hashes[..hash_count],
        hash_sec: None,
        gnu_hash_sec: Some(OutputSectionId::from_u32(0)),
        gnu_hash_symoffset: symoffset,
        gnu_hash_nexports: N as u32,
    };
    let mut storage = [u64::MAX; 10];
    let bytes = &mut bytemuck::cast_slice_mut(&mut storage)[..size as usize];
    assert!(write_hash_tables(bytes, layout, &symbols).is_ok());
    #[cfg(kani)]
    let bytes = checked_table(bytes, elf32);
    let table = GnuHash::parse(bytes, symbols.len(), elf32).unwrap();
    let lookup = Lookup::new(&symbols, &strings, Some(&versions), &[], 1, 0, Some(table));
    assert!(lookup.hashed());
    let found = lookup.find(&[query]).map(|index| symbols[index].st_value as usize);
    assert!(found == expected);
    for k in 0..N {
        assert_eq!(versions[k + 1], original[ids[k].index() + 1]);
    }
    found
}

// A concrete intermediate value keeps the reader's loop bounds independent
// of the writer's allocations. Compare every emitted word before parsing it.
// In both cases hash(A) = 5381 * 33 + 65 = 177638. The ELF32 bloom sets
// bits 0, 6, 7 of word 1. ELF64 sets bits 0 and 38..=43 of word 1.
// The low bit ends each chain, including the run of five even hashes.
#[cfg(kani)]
fn checked_table(bytes: &[u8], elf32: bool) -> &'static [u8] {
    #[repr(align(8))]
    struct Words<const N: usize>([u32; N]);
    static SMALL: Words<11> = Words([1, 1, 2, 26, 0, 0xc1, 1, 177638, 177638, 177638, 177639]);
    static LARGE: Words<18> =
        Words([2, 1, 2, 26, 0, 0, 1, 0xfc0, 1, 6, 177638, 177640, 177638, 177642, 177639, 177638, 177640, 177643]);
    let expected: &[u32] = if elf32 { &SMALL.0 } else { &LARGE.0 };
    let actual: &[u32] = bytemuck::cast_slice(bytes);
    assert_eq!(actual.len(), expected.len());
    for i in 0..expected.len() {
        assert_eq!(actual[i], expected[i]);
    }
    bytemuck::cast_slice(expected)
}

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn one_worker() -> usize {
    1
}

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_error(_: &mut anyhow::Error) {
    panic!("valid export table rejected")
}

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_trace(_: &std::backtrace::Backtrace, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    panic!("unexpected diagnostic")
}

#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected diagnostic")
}

// A symbolic string-table offset otherwise makes CBMC expand the long-name
// block loop at every site. Check the exact domain again at every call.
#[cfg(kani)]
fn short_hash(bytes: &[u8]) -> u32 {
    assert!((2..=16).contains(&bytes.len()) && bytes[0] != 0 && bytes[1] == 0);
    5381 * 33 + u32::from(bytes[0])
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(18)]
fn one_byte_hash_with_arbitrary_suffix() {
    let mut bytes: [u8; 16] = kani::any();
    kani::assume(bytes[0] != 0);
    bytes[1] = 0;
    let n = kani::any_where(|n: &usize| (2..=16).contains(n));
    let name = &bytes[..n];
    assert_eq!(bald_elf_hash::gnu_hash_cstr(name), short_hash(name));
    kani::cover!(n == 16, "full block");
    kani::cover!(n == 2, "last string");
}

// A and B differ only in the bit reused for chain termination. At four
// exports they share a bucket. At eight, they fall into different buckets
// and the input forces the real scatter and all four gathers.
#[cfg(kani)]
#[kani::proof]
#[kani::stub(rayon::current_num_threads, one_worker)]
#[kani::stub(bald_elf_hash::gnu_hash_cstr, short_hash)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
#[kani::unwind(20)]
fn reordered_exports_resolve_to_original_definitions() {
    let query = kani::any();
    let found = check(&Par, b"BACADEFA", kani::any(), true, false, query);
    kani::cover!(query == b'A' && found == Some(7), "last A wins after permutation");
    kani::cover!(query == b'A' && found.is_none(), "all A versions hidden");
    kani::cover!(query == b'B' && found == Some(0), "second bucket points back to first input");
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(rayon::current_num_threads, one_worker)]
#[kani::stub(bald_elf_hash::gnu_hash_cstr, short_hash)]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
#[kani::unwind(12)]
fn colliding_exports_resolve_to_original_definitions() {
    let query = kani::any();
    let cached = false;
    let elf32 = true;
    let found = check(&Par, b"ABAA", kani::any(), cached, elf32, query);
    kani::cover!(query == b'A' && found == Some(3), "uncached ELF32 late winner");
    kani::cover!(query == b'B' && found == Some(1), "ELF32 collision");
    kani::cover!(query == b'Z' && found.is_none(), "absent name");
}

#[cfg(not(kani))]
#[test]
fn lookup_through_emitted_hash_tables() {
    bald_test_support_par::par(|par| {
        for mask in 0..64 {
            for cached in [false, true] {
                for elf32 in [false, true] {
                    for &query in b"ABCDEFZ" {
                        check(par, b"BACADEFA", mask, cached, elf32, query);
                        check(par, b"ABAA", mask, cached, elf32, query);
                    }
                }
            }
        }
    });
}
