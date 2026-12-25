//! Many imports asked of together, against each alone.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_replace_elf::{Rela, SECTION_SIZE, Section, Segment, Symbol, TlsCalls};
use bald_elf_replace_image::Image;
use bald_elf_replace_unbind::Removable;
use bald_elf_types::{
    DT_FLAGS, PT_DYNAMIC, PT_LOAD, R_X86_64_GLOB_DAT, R_X86_64_JUMP_SLOT, SHF_ALLOC, SHT_DYNSYM, SHT_RELA, SHT_STRTAB,
};

/// An image with the dynamic symbols `symbols` and the relocations `relocations` outside `.rela.dyn`.
fn image(names: &[u8], symbols: &[Symbol], relocations: &[Rela]) -> Vec<u8> {
    let mut bytes = vec![0; 64 + 2 * 56 + 16];
    bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    Le::put_at(&mut bytes, 16, 3u16);
    Le::put_at(&mut bytes, 18, 62u16);
    Le::put_at(&mut bytes, 32, 64u64);
    Le::put_at(&mut bytes, 54, 56u16);
    Le::put_at(&mut bytes, 56, 2u16);
    let segment = |kind, offset, size| Segment {
        kind,
        flags: 6,
        offset,
        vaddr: 0x1000 + offset,
        filesz: size,
        memsz: size,
        align: 8,
    };
    bytes[64..120].copy_from_slice(&segment(PT_LOAD, 0, 0x1000).encode());
    bytes[120..176].copy_from_slice(&segment(PT_DYNAMIC, 176, 16).encode());
    Le::put_at(&mut bytes, 176, DT_FLAGS as u64);
    let mut sections = vec![Section::default()];
    let mut add = |kind, link, contents: Vec<u8>| {
        let (offset, size) = (bytes.len() as u64, contents.len() as u64);
        sections.push(Section { kind, flags: SHF_ALLOC, addr: 0x1000 + offset, offset, size, link, ..sections[0] });
        bytes.extend(contents);
    };
    add(SHT_DYNSYM, 2, symbols.iter().flat_map(|symbol| symbol.encode()).collect());
    add(SHT_STRTAB, 0, names.to_vec());
    add(SHT_RELA, 1, relocations.iter().flat_map(|rela| rela.encode()).collect());
    let at = bytes.len() as u64;
    Le::put_at(&mut bytes, 40, at);
    Le::put_at(&mut bytes, 58, SECTION_SIZE as u16);
    Le::put_at(&mut bytes, 60, sections.len() as u16);
    bytes.extend(sections.iter().flat_map(|section| section.encode()));
    bytes
}

#[test]
fn many_names_together_get_the_answers_of_each_alone() {
    let mut seed = 1u64;
    let mut random = |limit: u64| {
        seed = seed.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
        (seed >> 33) % limit
    };
    let names: Vec<Vec<u8>> = (0..12).map(|i| format!("f{i:02}").into_bytes()).collect();
    let table = [b"\0".as_slice(), &names.join(&0), b"\0"].concat();
    let mut counts = [0; 2];
    for _ in 0..500 {
        let mut symbols = vec![Symbol::default()];
        for _ in 0..random(16) {
            symbols.push(Symbol {
                name: 1 + 4 * random(12) as u32,
                info: 0x12,
                other: u8::from(random(12) == 0),
                shndx: u32::from(random(6) == 0),
                value: u64::from(random(12) == 0),
                ..Symbol::default()
            });
        }
        let relocations: Vec<Rela> = (0..random(8))
            .map(|_| Rela {
                offset: 0,
                sym: random(symbols.len() as u64) as u32,
                kind: [R_X86_64_JUMP_SLOT, R_X86_64_GLOB_DAT][random(2) as usize],
                addend: 0,
            })
            .collect();
        let bytes = image(&table, &symbols, &relocations);
        let image = Image::parse(&bytes, TlsCalls::Relax).unwrap();
        let added: Vec<Vec<u8>> = names.iter().filter(|_| random(8) == 0).cloned().collect();
        bald_test_support_par::par(|par| {
            let together = Removable::new(par, &image, &added);
            (0..8).for_each(|_| assert!(!together.has(b"none")));
            for (i, name) in names.iter().enumerate() {
                // Its one symbol is a plain import, with none but lazy relocations.
                let mut of = (0..symbols.len()).filter(|&at| symbols[at].name == 1 + 4 * i as u32);
                let mut imports = of.by_ref().filter(|&at| symbols[at].shndx == 0);
                let only = imports.next().filter(|_| imports.next().is_none());
                let free = only.is_some_and(|at| {
                    (symbols[at].value, symbols[at].other) == (0, 0)
                        && !relocations.iter().any(|r| r.sym as usize == at && r.kind != R_X86_64_JUMP_SLOT)
                });
                let expected = added.contains(name) || free;
                assert_eq!(Removable::new(par, &image, &added).has(name), expected);
                assert_eq!(together.has(name), expected);
                counts[usize::from(expected)] += 1;
            }
        });
    }
    assert!(counts.iter().all(|&count| count > 1000), "{counts:?}");
}
