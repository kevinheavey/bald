use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_replace_elf::{Rela, SECTION_SIZE, Section};
use bald_elf_replace_image::Image;
use bald_elf_types::{R_X86_64_IRELATIVE, SHF_ALLOC, SHT_DYNSYM, SHT_RELA};

#[test]
fn resolver_ownership_uses_code_addends_with_or_without_dynamic_symbols() {
    for dynamic in [false, true] {
        let mut bytes = vec![0; 64 + 3 * SECTION_SIZE];
        bytes[..6].copy_from_slice(b"\x7fELF\x02\x01");
        Le::put_at(&mut bytes, 16, 2u16);
        Le::put_at(&mut bytes, 40, 64u64);
        Le::put_at(&mut bytes, 60, 3u16);
        let rela = Rela { offset: 0x9000, sym: 0, kind: R_X86_64_IRELATIVE, addend: 0x1200 };
        let section = Section {
            kind: SHT_RELA,
            flags: SHF_ALLOC,
            offset: bytes.len() as u64,
            size: 24,
            link: if dynamic { 2 } else { 0 },
            ..Section::default()
        };
        bytes[64 + SECTION_SIZE..64 + 2 * SECTION_SIZE].copy_from_slice(&section.encode());
        if dynamic {
            let symbols = Section { kind: SHT_DYNSYM, ..Section::default() };
            bytes[64 + 2 * SECTION_SIZE..64 + 3 * SECTION_SIZE].copy_from_slice(&symbols.encode());
        }
        bytes.extend(rela.encode());
        let image = Image::parse(&bytes, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        assert!(bald_test_support_par::par(|par| image.owns_indirect_resolver(par, &[(0x1200, 1, true)])));
        assert!(!bald_test_support_par::par(|par| image.owns_indirect_resolver(par, &[(0x11ff, 1, true)])));
        assert!(!bald_test_support_par::par(|par| image.owns_indirect_resolver(par, &[(0x1200, 1, false)])));
        assert!(!bald_test_support_par::par(|par| image.owns_indirect_resolver(par, &[(0x9000, 8, true)])));
        assert_eq!(bald_test_support_par::par(|par| image.dynamic_relocations(par)).len(), usize::from(dynamic));
    }
}
