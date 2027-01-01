use super::{SectionScan, SymbolFacts, SymbolRules};
use bald_elf_abi::{Shdr, Sym};
use bald_elf_types::{
    EM_X86_64, SHF_ALLOC, SHF_COMPRESSED, SHF_EXCLUDE, SHF_GROUP, SHF_TLS, SHN_COMMON, SHN_XINDEX, SHT_PROGBITS,
};
use bald_input_types::symbol_flags::SMALL_ADDRESS_LIMIT;

fn ordinary_header() -> Shdr {
    Shdr {
        sh_name: 0,
        sh_type: SHT_PROGBITS,
        sh_flags: SHF_ALLOC | SHF_GROUP,
        sh_addr: 0,
        sh_offset: 0,
        sh_size: 1,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
    }
}

#[test]
fn section_shortcut_excludes_special_names_and_flags() {
    let code = ordinary_header();
    for name in [b".text.f\0".as_slice(), b".rodata\0", b".group\0", b".data.a\0", b".crel.text\0"] {
        assert!(SectionScan::ordinary(&code, name));
        for bit in [SHF_TLS, SHF_EXCLUDE, SHF_COMPRESSED, 0x0100_0000, 0x2000_0000] {
            let special = Shdr { sh_flags: code.sh_flags | bit, ..code };
            assert!(!SectionScan::ordinary(&special, name));
        }
    }
    for name in [
        b".note.GNU-stack\0".as_slice(),
        b".gnu.lto_.x\0",
        b".gnu.linkonce.t\0",
        b".gnu.warning.x\0",
        b".zdebug_info\0",
        b"__libc_atexit\0",
        b"user_section\0",
        b".stabstr\0",
        b".\0",
        b"",
    ] {
        assert!(!SectionScan::ordinary(&code, name));
    }
}

#[test]
fn skipped_observers_leave_every_section_feature_clear() {
    use bald_section_class::features::{NameFacts, SectionFeatures};

    let mut features = SectionFeatures::default();
    let mut names = NameFacts::default();
    let header = ordinary_header();
    for second in u8::MIN..=u8::MAX {
        let mut name = *b".group.0\0";
        name[1] = second;
        for mask in 0..1024 {
            let shdr = Shdr { sh_flags: mask, ..header };
            if SectionScan::ordinary(&shdr, &name) {
                features.observe(&shdr, &name);
                names.observe(&shdr, &name);
            }
        }
    }
    features.finish_names(names);
    assert!(!names.has_tls() && !names.has_purecode());
    assert!(!features.may_have_identifiers());
    assert!(!features.has_gnu_mbind() && !features.has_split_stack() && !features.has_linkonce());
    assert!(!features.has_excluded(true) && !features.has_excluded(false));
    assert_eq!(features.stack_note(), None);
}

#[test]
fn ordinary_symbols_match_full_checks() {
    for lld in [false, true] {
        for st_info in u8::MIN..=u8::MAX {
            let i = if st_info < 16 { 1 } else { 2 };
            let base = Sym { st_name: 1, st_info, st_other: 0, st_shndx: 1, st_value: 0, st_size: 0 };
            for (index, symbol) in [
                (i, base),
                (i, Sym { st_value: SMALL_ADDRESS_LIMIT - 1, ..base }),
                (i, Sym { st_value: SMALL_ADDRESS_LIMIT, ..base }),
                (i, Sym { st_shndx: 0, ..base }),
                (i, Sym { st_shndx: 2, ..base }),
                (i, Sym { st_shndx: SHN_COMMON, ..base }),
                (i, Sym { st_shndx: SHN_XINDEX, ..base }),
                (i, Sym { st_shndx: 0xff02, ..base }),
                (i, Sym { st_name: 3, ..base }),
                (i, Sym { st_name: 6, ..base }),
                (0, base),
                (3 - i, base),
            ] {
                if lld {
                    compare::<true>(index, symbol);
                } else {
                    compare::<false>(index, symbol);
                }
            }
        }
    }
}

fn compare<const LLD: bool>(index: usize, symbol: Sym) {
    let rules = SymbolRules {
        first_global: 2,
        strtab: b"\0x\0.L\0",
        shndx_ext: &[0, 1, 1],
        sections: 2,
        machine: EM_X86_64,
        merge_sections: &[2],
    };
    let mut quick = SymbolFacts::default();
    let mut full = SymbolFacts::default();
    let a = rules.check::<LLD>("obj", index, &symbol, &mut quick);
    let b = rules.check_special::<LLD>("obj", index, &symbol, &mut full);
    assert_eq!(a.err().map(|e| e.to_string()), b.err().map(|e| e.to_string()), "{symbol:?}");
    let facts = |f: SymbolFacts| {
        let s = f.features.with_tls_sections(false);
        (
            f.merge_symbol,
            f.large_common,
            f.lds,
            s.has_ifunc(),
            s.has_large_offset(),
            s.needs_gnu_osabi(),
            s.tls_symbols(),
            s.commons(),
        )
    };
    assert_eq!(facts(quick), facts(full), "{symbol:?}");
}
