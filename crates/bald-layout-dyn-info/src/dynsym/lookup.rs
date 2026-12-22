// Exercise the file boundary around the GNU ordering and lookup proofs.
use super::{DynsymInputs, DynsymPolicy, build};
use bald_address_domains::FileOffset;
use bald_args_elf::HashStyle;
use bald_dynamic::SharedObject;
use bald_elf_abi::{Ehdr, Shdr, Sym};
use bald_elf_hash::{GnuHashShape, elf_hash};
use bald_elf_types::{
    Arch, ELF_MAGIC, ELFCLASS64, ELFDATA2LSB, EM_X86_64, ET_DYN, SHF_ALLOC, SHT_DYNSYM, SHT_GNU_HASH, SHT_GNU_VERDEF,
    SHT_GNU_VERSYM, SHT_PROGBITS, SHT_STRTAB, STB_GLOBAL, STB_WEAK, STT_OBJECT, VERSYM_HIDDEN,
};
use bald_input_name::NameHashContext;
use bald_input_storage::LinkStorage;
use bald_input_types::{DynamicSymbolId, GlobalId};
use bald_layout_dyn_gnu_order::{DynsymTables, order};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_types::{DynStringOffset, VerDef};
use bald_output_dyn_meta::{HashLayout, VersionLayout, write_hash_tables, write_version_tables};
use bald_output_dyn_symbols::write_symbol_payloads;
use bald_par::Par;
use bald_resolve_types::{Definition, Global};
use bald_test_support_output_section::section;
use bald_test_support_resolution::empty_resolution;
use bytemuck::Zeroable as _;

const NAMES: [&[u8]; 8] = [b"B", b"A@X", b"C", b"A@Y", b"D", b"E", b"F", b"A@Z"];
const BASE: u64 = 0x1_0000_0000;

fn image(par: &Par, mask: u8) -> Vec<u64> {
    let keys = NameHashContext::default();
    keys.install(&[0; bald_input_name::NH_KEY_WORDS]);
    let globals = NAMES.map(|name| {
        let mut global = Global::undefined(name);
        global.def = Definition::LinkerDefined;
        global
    });
    let resolution = empty_resolution(keys.keys(), globals.into());
    let exports: Vec<_> = (0..8).map(GlobalId::from_usize_unchecked).collect();
    let mut symbols = build(
        par,
        b"\0X\0Y\0Z\0".to_vec(),
        &resolution,
        &[],
        DynsymPolicy { scripted: false, lld: false, shared: true, export_dynamic: false, hash_style: HashStyle::Gnu },
        DynsymInputs {
            copies: &[],
            exports: &exports,
            canonical_plts: &Default::default(),
            import_order: &[],
            participating_naked: &[],
            explicit_versions: &Default::default(),
        },
    )
    .unwrap();
    let mut versions = vec![1; 9];
    versions[0] = 0;
    let mut weak = [false; 8];
    let mut defs = Vec::new();
    for (n, original) in [1, 3, 7].into_iter().enumerate() {
        weak[original] = mask & (1 << n) != 0;
        let ndx = 2 + n as u16;
        versions[original + 1] = ndx | if mask & (8 << n) != 0 { VERSYM_HIDDEN } else { 0 };
        defs.push(VerDef {
            ndx,
            flags: 0,
            name_off: DynStringOffset::from_usize_unchecked(1 + 2 * n),
            hash: elf_hash(&NAMES[original][2..]),
            parent_name_offsets: vec![],
        });
    }
    let symoffset = DynamicSymbolId::from_u32(1);
    let mut hashes = symbols.hashes.unwrap_or_default();
    order(
        par,
        DynsymTables {
            dynstr: &symbols.dynstr,
            dynsyms: &mut symbols.dynsyms,
            name_offsets: &mut symbols.name_offsets,
            hashes: &mut hashes,
            map: &mut symbols.map,
            aliases: &mut [],
            versym: &mut versions,
            symoffset,
        },
        true,
        false,
    );
    assert_ne!(symbols.dynsyms[0], exports[0]);
    let mut rows = vec![Sym::zeroed()];
    for (i, id) in symbols.dynsyms.iter().enumerate() {
        let binding = if weak[id.index()] { STB_WEAK } else { STB_GLOBAL };
        rows.push(Sym {
            st_name: symbols.name_offsets[i].get(),
            st_info: (binding << 4) | STT_OBJECT,
            st_other: 0,
            st_shndx: 1,
            st_value: BASE + id.index() as u64,
            st_size: 1,
        });
    }

    // Seven ELF64 section headers, then eight bytes of data, the built
    // names, nine symbols, nine versions, three definitions and the hash.
    let hash_size = GnuHashShape::new(8, 64).table_size(8, 8);
    let mut storage = vec![0u64; (872 + hash_size as usize).div_ceil(8)];
    let bytes = bytemuck::cast_slice_mut(&mut storage);
    let mut eh = Ehdr {
        e_type: ET_DYN,
        e_machine: EM_X86_64,
        e_version: 1,
        e_ehsize: 64,
        e_shoff: 64,
        e_shentsize: 64,
        e_shnum: 7,
        ..Ehdr::zeroed()
    };
    eh.e_ident[..4].copy_from_slice(&ELF_MAGIC);
    eh.e_ident[4..7].copy_from_slice(&[ELFCLASS64, ELFDATA2LSB, 1]);
    bytes[..64].copy_from_slice(bytemuck::bytes_of(&eh));
    let headers: &mut [Shdr] = bytemuck::cast_slice_mut(&mut bytes[64..512]);
    let header = |sh_type, sh_offset, sh_size, sh_link, sh_entsize, sh_addralign| Shdr {
        sh_type,
        sh_offset,
        sh_size,
        sh_link,
        sh_entsize,
        sh_addralign,
        sh_flags: SHF_ALLOC,
        ..Shdr::zeroed()
    };
    headers[1] = header(SHT_PROGBITS, 512, 8, 0, 0, 1);
    headers[1].sh_addr = BASE;
    headers[2] = header(SHT_STRTAB, 520, symbols.dynstr.len() as u64, 0, 0, 1);
    headers[3] = header(SHT_DYNSYM, 552, 216, 2, 24, 8);
    headers[3].sh_info = 1;
    headers[4] = header(SHT_GNU_VERSYM, 768, 18, 3, 2, 2);
    headers[5] = header(SHT_GNU_VERDEF, 788, 84, 2, 0, 4);
    headers[5].sh_info = 3;
    headers[6] = header(SHT_GNU_HASH, 872, hash_size, 3, 0, 8);
    let mut outsecs = [
        section(b".gnu.version", SHF_ALLOC, SHT_GNU_VERSYM, 18, 2, 0),
        section(b".gnu.version_d", SHF_ALLOC, SHT_GNU_VERDEF, 84, 4, 0),
        section(b".gnu.hash", SHF_ALLOC, SHT_GNU_HASH, hash_size, 8, 0),
    ];
    for (s, h) in outsecs.iter_mut().zip(&headers[4..]) {
        s.offset = FileOffset::new(h.sh_offset);
    }
    let arch = Arch::X86_64;
    assert_eq!(symbols.dynstr.len(), 23);
    let out = &mut bald_parallel_write::image::ImageMut::new(bytes);
    write_symbol_payloads(out, arch, None, (520..543, &symbols.dynstr), (552..768, &rows), <[u8]>::copy_from_slice)
        .unwrap();
    write_version_tables(
        out,
        VersionLayout {
            outsecs: &outsecs,
            gnu_version_sec: Some(OutputSectionId::from_u32(0)),
            gnu_version_r_sec: None,
            gnu_version_d_sec: Some(OutputSectionId::from_u32(1)),
            versym: &versions,
            verneeds: &[],
            verdefs: &defs,
        },
    )
    .unwrap();
    write_hash_tables(
        out,
        HashLayout {
            arch,
            outsecs: &outsecs,
            dynstr: &symbols.dynstr,
            dynsym_hashes: &hashes,
            hash_sec: None,
            gnu_hash_sec: Some(OutputSectionId::from_u32(2)),
            gnu_hash_symoffset: symoffset,
            gnu_hash_nexports: 8,
        },
        &rows,
    )
    .unwrap();
    assert_eq!(bytes[552..576], [0; 24]);
    storage
}

#[test]
fn shared_object_finds_the_original_definition() {
    bald_test_support_par::par(|par| {
        for mask in 0..64 {
            let storage = LinkStorage::new();
            let data = image(par, mask);
            let dso = SharedObject::parse(
                par,
                &storage,
                "exports.so".into(),
                "exports.so",
                bytemuck::cast_slice(&data),
                false,
            )
            .unwrap();
            for &name in b"ABCDEFQ" {
                let expected = if name == b'A' {
                    (0..3).filter(|n| mask & (8 << n) == 0).min_by_key(|n| mask & (1 << n) != 0).map(|n| [1, 3, 7][n])
                } else {
                    NAMES.iter().position(|&s| s == [name])
                };
                let hit = dso.defs.hashed(&[name]).expect("must use GNU hash");
                assert_eq!(hit.is_some(), expected.is_some());
                let found = dso.defs.get(&[name]);
                assert_eq!(found.map(|s| s.value), expected.map(|i| BASE + i as u64));
                if let Some(i) = expected {
                    assert_eq!(found.unwrap().version, NAMES[i].get(2..));
                }
            }
        }
        for bad_link in [false, true] {
            let mut data = image(par, 0);
            let bytes = bytemuck::cast_slice_mut(&mut data);
            let headers: &mut [Shdr] = bytemuck::cast_slice_mut(&mut bytes[64..512]);
            if bad_link {
                headers[3].sh_link = 1;
            } else {
                headers[4].sh_size -= 2;
            }
            assert!(SharedObject::parse(par, &LinkStorage::new(), "bad.so".into(), "bad.so", bytes, false).is_err());
        }
    });
}
