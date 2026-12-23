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

/// The bytes of a table's symbols and strings go to their ranges and nowhere
/// else, each field at its ABI offset.
#[test]
fn symbol_and_string_payloads_match_the_abi() {
    use bald_elf_abi::Sym32;
    for seed in [0u8, 1, 0x55, 0x80, 0xc3, 0xfe, 0xff] {
        for step in [0u8, 1, 37] {
            let raw: [u8; 24] = std::array::from_fn(|i| seed.wrapping_add(step.wrapping_mul(i as u8)));
            let strings: [u8; 4] = std::array::from_fn(|i| raw[i] ^ 0x5a);
            let input: Sym = bytemuck::cast(raw);
            let abi = [
                &input.st_name.to_le_bytes()[..],
                &[input.st_info, input.st_other],
                &input.st_shndx.to_le_bytes(),
                &input.st_value.to_le_bytes(),
                &input.st_size.to_le_bytes(),
            ]
            .concat();
            let mut image = [0x77; 33];
            let (names, rows) = ((3..7, &strings[..]), (8..32, &[input][..]));
            let out = &mut ImageMut::new(&mut image);
            write_symbol_payloads(out, Arch::X86_64, None, names, rows, <[u8]>::copy_from_slice).unwrap();
            assert_eq!(image[..], [&[0x77; 3][..], &strings, &[0x77], &abi, &[0x77]].concat());

            let small = Sym { st_value: input.st_value >> 32, st_size: input.st_size >> 32, ..input };
            let record = bytemuck::cast::<_, [u8; 16]>(Sym32::try_from(&small).unwrap());
            let abi = [
                &small.st_name.to_le_bytes()[..],
                &(small.st_value as u32).to_le_bytes(),
                &(small.st_size as u32).to_le_bytes(),
                &[small.st_info, small.st_other],
                &small.st_shndx.to_le_bytes(),
            ]
            .concat();
            assert_eq!(record[..], abi);
            let mut widened = [[0; 24]];
            bald_input_elf32::widen_symbols::<false>(&[record], &mut widened).unwrap();
            assert_eq!(widened[0], bytemuck::cast::<_, [u8; 24]>(small));
        }
    }
}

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
