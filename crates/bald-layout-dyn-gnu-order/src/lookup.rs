use super::{DynsymTables, Par, order};
use bald_address_domains::FileOffset;
use bald_dso_gnu_hash::{GnuHash, Lookup};
use bald_elf_abi::Sym;
use bald_elf_hash::GnuHashShape;
use bald_elf_types::{Arch, STB_GLOBAL, STB_WEAK, STT_OBJECT, VERSYM_HIDDEN};
use bald_input_types::{DynamicSymbolId, GlobalId};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_types::{DynStringOffset, DynamicSymbolHash, DynsymMap};
use bald_output_dyn_meta::{HashLayout, VersionLayout, write_hash_tables, write_version_tables};
use bald_output_dyn_symbols::write_symbol_payloads;
use bald_parallel_write::image::ImageMut;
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

    // Nonzero high bytes distinguish widening, truncation and field swaps.
    let base = if elf32 { 0x8123_4500 } else { 0x1_8123_4500 };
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
            st_info: ((if weak[i] { STB_WEAK } else { STB_GLOBAL }) << 4) | STT_OBJECT,
            st_shndx: 1,
            st_value: base + i as u64,
            st_other: if i == 0 { 3 } else { 0 }, // STV_PROTECTED or STV_DEFAULT
            st_size: 0x1020 + i as u64,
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
    let sections = [section(b".gnu.hash", 0, 1, size, 8, 0)];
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
    assert!(write_hash_tables(&mut ImageMut::new(bytes), layout, &symbols).is_ok());
    #[cfg(kani)]
    let bytes = checked_table(bytes, elf32);
    let mut image = [u64::MAX; 34];
    let mut widened = [[0xff; 24]; 9];
    let (rows, names, decoded_versions) = round_trip(elf32, &symbols, &strings, &versions, &mut image, &mut widened);
    assert_eq!(decoded_versions[0], 0);
    let table = GnuHash::parse(bytes, rows.len(), elf32).unwrap();
    let lookup = Lookup::new(rows, names, Some(decoded_versions), &[], 1, 0, Some(table));
    assert!(lookup.hashed());
    let found = lookup.find(&[query]).map(|index| (rows[index].st_value - base) as usize);
    assert!(found == expected);
    for k in 0..N {
        assert_eq!(versions[k + 1], original[ids[k].index() + 1]);
    }
    found
}

// Write the three positional tables at nonzero offsets. Read only after
// all writes so a later writer cannot silently clobber an earlier table.
fn round_trip<'a>(
    elf32: bool,
    symbols: &'a [Sym],
    strings: &'a [u8],
    versions: &'a [u16],
    storage: &'a mut [u64; 34],
    widened: &'a mut [[u8; 24]; 9],
) -> (&'a [Sym], &'a [u8], &'a [u16]) {
    let image: &mut [u8] = bytemuck::cast_slice_mut(storage);
    let arch = if elf32 { Arch::X86 } else { Arch::X86_64 };
    let count = symbols.len();
    let dynstr = 8..8 + strings.len();
    let start = dynstr.end.next_multiple_of(8);
    let dynsym = start..start + count * if elf32 { 16 } else { 24 };
    let versym = dynsym.end..dynsym.end + 2 * count;
    let mut sections = [section(b".gnu.version", 0, 1, versym.len() as u64, 2, 0)];
    sections[0].offset = FileOffset::new(versym.start as u64);
    assert!(
        write_symbol_payloads(
            &mut ImageMut::new(image),
            arch,
            None,
            (dynstr.clone(), strings),
            (dynsym.clone(), symbols),
            <[u8]>::copy_from_slice,
        )
        .is_ok()
    );
    let version_layout = VersionLayout {
        outsecs: &sections,
        gnu_version_sec: Some(OutputSectionId::from_u32(0)),
        gnu_version_r_sec: None,
        gnu_version_d_sec: None,
        versym: versions,
        verneeds: &[],
        verdefs: &[],
    };
    assert!(write_version_tables(&mut ImageMut::new(image), version_layout).is_ok());

    let names = &image[dynstr];
    for i in 0..strings.len() {
        assert_eq!(names[i], strings[i]);
    }
    let decoded_versions: &[u16] = bytemuck::cast_slice(&image[versym]);
    assert_eq!(decoded_versions.len(), count);
    assert_eq!(versions.len(), count);
    // The shared-object reader casts native rows after ELF32 widening.
    let rows: &[Sym] = if elf32 {
        let dst = &mut widened[..count];
        assert!(bald_input_elf32::widen_symbols::<false>(bytemuck::cast_slice(&image[dynsym]), dst).is_ok());
        bytemuck::cast_slice(dst)
    } else {
        bytemuck::cast_slice(&image[dynsym])
    };
    assert_eq!(rows.len(), count);
    for i in 0..count {
        assert_eq!(decoded_versions[i], versions[i]);
        let (row, input) = (rows[i], symbols[i]);
        assert!(row.st_name == input.st_name && row.st_info == input.st_info && row.st_other == input.st_other);
        assert!(row.st_shndx == input.st_shndx && row.st_value == input.st_value && row.st_size == input.st_size);
    }
    (rows, names, decoded_versions)
}

// The eight-export lookup and the serializer together exceed 16 GiB.
// The separate proof uses arbitrary records and checks the entire result.
// The output buffers are scratch space and never observed by the caller.
#[cfg(kani)]
#[allow(dead_code, reason = "called through kani::stub")]
fn verified_elf64_tables<'a>(
    elf32: bool,
    symbols: &'a [Sym],
    strings: &'a [u8],
    versions: &'a [u16],
    _: &'a mut [u64; 34],
    _: &'a mut [[u8; 24]; 9],
) -> (&'a [Sym], &'a [u8], &'a [u16]) {
    assert!(!elf32 && symbols.len() == 9 && strings.len() == 17 && versions.len() == 9);
    (symbols, strings, versions)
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

#[cfg(kani)]
#[kani::proof]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
#[kani::unwind(18)]
fn elf64_export_tables_round_trip() {
    let symbols: [Sym; 9] = bytemuck::cast(kani::any::<[[u8; 24]; 9]>());
    let strings: [u8; 17] = kani::any();
    let versions: [u16; 9] = kani::any();
    let mut image = [u64::MAX; 34];
    let mut widened = [[0xff; 24]; 9];
    let (rows, names, decoded) = round_trip(false, &symbols, &strings, &versions, &mut image, &mut widened);
    kani::cover!(rows[8].st_value == u64::MAX && decoded[8] == VERSYM_HIDDEN | 2, "last row has a hidden version");
    kani::cover!(rows[0].st_value == 0 && names[0] == 0 && names[16] == 0, "string table boundaries");
}

// The lookup fixtures use a few concrete addresses. Check the record codec
// separately over every field, including both sides of the narrowing limits.
#[cfg(kani)]
#[kani::proof]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
#[kani::unwind(10)]
fn elf64_symbol_and_string_payloads_match_abi() {
    let input: Sym = bytemuck::cast(kani::any::<[u8; 24]>());
    let strings: [u8; 4] = kani::any();
    let mut image = [0xff; 33];
    assert!(
        write_symbol_payloads(
            &mut ImageMut::new(&mut image),
            Arch::X86_64,
            None,
            (3..7, &strings),
            (8..32, &[input]),
            <[u8]>::copy_from_slice,
        )
        .is_ok()
    );
    assert!(image[..3] == [0xff; 3] && image[7] == 0xff && image[32] == 0xff);
    assert!(image[3..7] == strings);
    let bytes = &image[8..32];
    assert!(bytes[0..4] == input.st_name.to_le_bytes());
    assert!(bytes[4] == input.st_info && bytes[5] == input.st_other);
    assert!(bytes[6..8] == input.st_shndx.to_le_bytes());
    assert!(bytes[8..16] == input.st_value.to_le_bytes());
    assert!(bytes[16..24] == input.st_size.to_le_bytes());
    kani::cover!(input.st_value == u64::MAX && input.st_size == 0, "full-width address");
    kani::cover!(input.st_value == 0 && input.st_size == u64::MAX, "full-width size");
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::stub(std::backtrace::Backtrace::capture, std::backtrace::Backtrace::disabled)]
#[kani::stub(<anyhow::Error as std::ops::Drop>::drop, unexpected_error)]
#[kani::stub(<std::backtrace::Backtrace as std::fmt::Display>::fmt, unexpected_trace)]
#[kani::unwind(6)]
fn elf32_symbol_round_trip_or_range_error() {
    use bald_elf_abi::Sym32;
    use bald_elf_types::STT_TLS;

    let input: Sym = bytemuck::cast(kani::any::<[u8; 24]>());
    let max = u64::from(u32::MAX);
    // A negative TLS offset fits when its magnitude fits an ELF32 word.
    let negative_tls = input.sym_type() == STT_TLS && input.st_value > max && input.st_value.wrapping_neg() <= max;
    let fits = input.st_size <= max && (input.st_value <= max || negative_tls);
    let result = Sym32::try_from(&input);
    assert_eq!(result.is_ok(), fits);
    let Ok(record) = result else {
        kani::cover!(input.st_value == max + 1 && input.st_size == 0, "first oversized value");
        kani::cover!(input.st_size == max + 1 && input.st_value == 0, "first oversized size");
        return;
    };

    // Pin the ABI offsets independently so matching writer and reader
    // mistakes cannot cancel each other out.
    let bytes: [u8; 16] = bytemuck::cast(record);
    assert!(bytes[0..4] == input.st_name.to_le_bytes());
    assert!(bytes[4..8] == (input.st_value as u32).to_le_bytes());
    assert!(bytes[8..12] == (input.st_size as u32).to_le_bytes());
    assert!(bytes[12] == input.st_info && bytes[13] == input.st_other);
    assert!(bytes[14..16] == input.st_shndx.to_le_bytes());

    let mut widened = [[0; 24]];
    assert!(bald_input_elf32::widen_symbols::<false>(&[bytes], &mut widened).is_ok());
    let output: Sym = bytemuck::cast(widened[0]);
    assert!(output.st_name == input.st_name && output.st_info == input.st_info && output.st_other == input.st_other);
    assert!(output.st_shndx == input.st_shndx && output.st_size == input.st_size);
    assert!(output.st_value == (input.st_value & max));
    kani::cover!(input.st_value == max && input.st_size == max, "maximum unsigned fields");
    kani::cover!(negative_tls && output.st_value == 1, "most negative supported TLS offset");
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
#[kani::stub(round_trip, verified_elf64_tables)]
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
