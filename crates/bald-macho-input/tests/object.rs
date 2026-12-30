mod optimization_hint_tests {
    use bald_macho_ids::{InputSectionId, SymbolId};
    use bald_macho_input::parse_bytes;
    use bald_macho_types::{
        CPU_TYPE_ARM64, LC_LINKER_OPTIMIZATION_HINT, LOH_ARM64_ADRP_ADRP, MH_MAGIC_64, MH_OBJECT, N_SECT, Nlist64,
        RelocationInfo,
    };

    fn object(payload: &[u8]) -> Vec<u8> {
        let mut bytes: Vec<u8> = [
            MH_MAGIC_64,
            CPU_TYPE_ARM64 as u32,
            0,
            MH_OBJECT,
            1,
            16,
            0,
            0,
            LC_LINKER_OPTIMIZATION_HINT,
            16,
            48,
            payload.len() as u32,
        ]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
        bytes.extend_from_slice(payload);
        bytes
    }

    #[test]
    fn personality_pointers_prefer_external_definitions_and_keep_sections_distinct() {
        let bytes = object(&[0]);
        let mut obj = parse_bytes("personalities.o".into(), &bytes).unwrap();
        let sym = |n_type, n_sect| Nlist64 { n_strx: 0, n_type, n_sect, n_desc: 0, n_value: 42 };
        let external = N_SECT | bald_macho_types::N_EXT;
        obj.symbols = vec![sym(N_SECT, 1), sym(external, 1), sym(external, 1), sym(N_SECT, 2)];
        obj.sym_sect = [1, 1, 1, 2].map(|n| InputSectionId::from_macho_ordinal(n).unwrap()).to_vec();
        let mut lookup = bald_macho_input::PointerSymbols::default();
        let reloc = |info: u32| RelocationInfo { r_address: 0, r_info: (3 << 25) | info };
        for _ in 0..2 {
            assert_eq!(lookup.find(&obj, &42u64.to_le_bytes(), &reloc(1)), Some(SymbolId::from_raw(1)));
            assert_eq!(lookup.find(&obj, &42u64.to_le_bytes(), &reloc(2)), Some(SymbolId::from_raw(3)));
            assert_eq!(lookup.find(&obj, &43u64.to_le_bytes(), &reloc(1)), None);
            assert_eq!(lookup.find(&obj, &[], &reloc(2 | (1 << 27))), Some(SymbolId::from_raw(2)));
        }
    }

    #[test]
    fn decodes_hint_arguments_with_absolute_command_offsets() {
        let bytes = object(&[LOH_ARM64_ADRP_ADRP, 2, 0x80, 0x20, 0x84, 0x20, 0]);
        let parsed = parse_bytes("hints.o".into(), &bytes).unwrap();
        assert_eq!(parsed.optimization_hints.len(), 1);
        assert_eq!(parsed.optimization_hints[0].kind, LOH_ARM64_ADRP_ADRP);
        assert_eq!(parsed.optimization_hints[0].args, [4096, 4100, 0]);
    }

    #[test]
    fn malformed_hints_preserve_boundary_and_overflow_diagnostics() {
        for (payload, reason) in [
            (&[0x80][..], "truncated"),
            (&[0x80; 10][..], "truncated"),
            (&[0x80; 11][..], "overflowing"),
            (&[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 2][..], "overflowing"),
        ] {
            let mut bytes = object(payload);
            // Bytes outside the command's payload cannot terminate its ULEB.
            bytes.push(0);
            let error = match parse_bytes("hints.o".into(), &bytes) {
                Ok(_) => panic!("malformed hint was accepted"),
                Err(error) => error,
            };
            let error = format!("{:#}", error.into_anyhow());
            assert_eq!(error, format!("hints.o: {reason} ULEB in linker optimization hints"));
        }
    }
}

mod armv7_parse_tests {
    use bald_macho_input::parse_bytes;
    use bald_macho_types::{ARM_RELOC_PAIR, CPU_TYPE_ARM, LC_DYSYMTAB, LC_SEGMENT, LC_SYMTAB, MH_MAGIC, MH_OBJECT};

    fn put(b: &mut [u8; 400], off: usize, v: u32) {
        b[off..off + 4].copy_from_slice(&v.to_le_bytes());
    }
    fn put_name(b: &mut [u8; 400], off: usize, s: &str) {
        b[off..off + s.len()].copy_from_slice(s.as_bytes());
    }

    /// A minimal armv7 object: one BR22 to an import, one scattered
    /// HALF_SECTDIFF/PAIR, and a `__nl_symbol_ptr` slot bound indirectly.
    #[test]
    fn parses_32_bit_object_scattered_pairs_and_indirect_slots() {
        let mut b = [0u8; 400];
        put(&mut b, 0, MH_MAGIC);
        put(&mut b, 4, CPU_TYPE_ARM as u32);
        put(&mut b, 8, 9); // CPU_SUBTYPE_ARM_V7
        put(&mut b, 12, MH_OBJECT);
        put(&mut b, 16, 3); // ncmds
        put(&mut b, 20, 296); // sizeofcmds: 192 + 24 + 80
        put(&mut b, 24, 0x2000);
        // LC_SEGMENT with two sections.
        put(&mut b, 28, LC_SEGMENT);
        put(&mut b, 32, 192);
        put(&mut b, 28 + 48, 2); // nsects
        // Section 1: __TEXT,__text, 3 relocations.
        put_name(&mut b, 84, "__text");
        put_name(&mut b, 100, "__TEXT");
        put(&mut b, 84 + 36, 8); // size
        put(&mut b, 84 + 40, 324); // offset
        put(&mut b, 84 + 44, 2); // align
        put(&mut b, 84 + 48, 336); // reloff
        put(&mut b, 84 + 52, 3); // nreloc
        put(&mut b, 84 + 56, 0x8000_0400); // flags
        // Section 2: __DATA,__nl_symbol_ptr.
        put_name(&mut b, 152, "__nl_symbol_ptr");
        put_name(&mut b, 168, "__DATA");
        put(&mut b, 152 + 32, 8); // addr
        put(&mut b, 152 + 36, 4); // size
        put(&mut b, 152 + 40, 332); // offset
        put(&mut b, 152 + 44, 2); // align
        put(&mut b, 152 + 56, 0x6); // flags: S_NON_LAZY_SYMBOL_POINTERS
        // LC_SYMTAB.
        put(&mut b, 220, LC_SYMTAB);
        put(&mut b, 224, 24);
        put(&mut b, 228, 360); // symoff
        put(&mut b, 232, 2); // nsyms
        put(&mut b, 236, 388); // stroff
        put(&mut b, 240, 9); // strsize
        // LC_DYSYMTAB: one indirect symbol at 384.
        put(&mut b, 244, LC_DYSYMTAB);
        put(&mut b, 248, 80);
        put(&mut b, 244 + 56, 384);
        put(&mut b, 244 + 60, 1);
        // Relocations at 336: BR22, scattered HALF_SECTDIFF, scattered PAIR.
        put(&mut b, 336, 0);
        put(&mut b, 340, (6 << 28) | (2 << 25) | (1 << 24) | (1 << 27) | 1);
        put(&mut b, 344, 0x8000_0000 | (2 << 28) | (9 << 24) | 4);
        put(&mut b, 348, 0); // S_in = __text start
        put(&mut b, 352, 0x8000_0000 | (2 << 28) | (1 << 24) | 0xbeef);
        put(&mut b, 356, 8); // B_in
        // Symbols at 360 (12-byte nlists), indirect table, string table.
        put(&mut b, 364, 0x0000_010f); // _main: N_SECT|N_EXT in section 1
        put(&mut b, 372, 1); // _ext_fn name offset
        put(&mut b, 376, 0x01); // N_UNDF|N_EXT
        put(&mut b, 384, 1);
        b[388..397].copy_from_slice(b"\0_ext_fn\0");

        let obj = parse_bytes("armv7.o".into(), &b).unwrap();
        assert_eq!(obj.cputype, CPU_TYPE_ARM);
        assert_eq!(obj.cpusubtype, 9);
        assert_eq!(obj.sym_name(&obj.symbols[1]), b"_ext_fn");
        let text = &obj.sections[0];
        assert_eq!(text.relocs.len(), 3);
        assert_eq!(text.relocs[0].r_type(), 6);
        assert!(text.relocs[0].is_extern());
        assert_eq!(text.relocs[0].symbolnum(), 1);
        assert_eq!(text.relocs[1].r_type(), 9);
        assert_eq!(text.relocs[1].symbolnum(), bald_macho_types::ARM_NORMALIZED_SCATTERED);
        assert_eq!(text.reloc_value(1), 0);
        assert_eq!(text.relocs[2].r_type(), ARM_RELOC_PAIR);
        assert_eq!(text.relocs[2].r_address, 4);
        assert_eq!(text.reloc_value(2), 8);
        let slots = &obj.sections[1];
        assert_eq!(slots.relocs.len(), 1);
        assert_eq!(slots.relocs[0].r_type(), 0);
        assert_eq!(slots.relocs[0].field_width(), 4);
        assert!(slots.relocs[0].is_extern());
        assert_eq!(slots.relocs[0].symbolnum(), 1);
    }
}

/// Every error from a damaged object names the file, once.
#[test]
fn errors_name_the_object() {
    let mut header = Vec::new();
    for word in [0xfeed_facfu32, 0x0100_000c, 0, 1, 1, 24, 0, 0, 2, 3, 0, 0, 0, 0] {
        header.extend_from_slice(&word.to_le_bytes());
    }
    for bytes in [&header[..], &header[..40]] {
        let Err(error) = bald_macho_input::parse_bytes("lib.a(bad.o)".into(), bytes) else { panic!("it parsed") };
        let error = format!("{:#}", error.into_anyhow());
        assert!(error.starts_with("lib.a(bad.o): ") && error.matches("bad.o").count() == 1, "{error}");
    }
}
