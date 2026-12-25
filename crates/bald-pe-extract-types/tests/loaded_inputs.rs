use bald_coff::CoffObject;
use bald_pe_extract_types::loaded::Loaded;

fn object(symbols: u32) -> Vec<u8> {
    let mut bytes = vec![0u8; 20 + symbols as usize * 18 + 4];
    bytes[..2].copy_from_slice(&0x8664u16.to_le_bytes());
    bytes[8..12].copy_from_slice(&20u32.to_le_bytes());
    bytes[12..16].copy_from_slice(&symbols.to_le_bytes());
    for symbol in 0..symbols as usize {
        let at = 20 + symbol * 18;
        bytes[at..at + 2].copy_from_slice(&[b's', b'0' + symbol as u8]);
        bytes[at + 16] = 2;
    }
    let end = bytes.len();
    bytes[end - 4..].copy_from_slice(&4u32.to_le_bytes());
    bytes
}

/// An input parsed as it was loaded is what parsing it in its turn gives,
/// under its own name, and is given once.
#[test]
fn loaded_objects_and_archives_are_those_parsed_in_turn() {
    bald_test_support_par::par(|par| {
        let (first, second, broken) = (object(3), object(5), vec![0x64, 0x86, 9, 9]);
        let loaded = Loaded::default();
        for data in [&first, &broken] {
            loaded.parse(par, data);
        }
        for (name, data, symbols) in [("a.obj", &first, 3), ("a.obj", &first, 3), ("b.obj", &second, 5)] {
            let object = loaded.object(name.to_owned(), data).unwrap();
            let parsed = CoffObject::parse(name, data).unwrap();
            assert_eq!((&object.name, object.symbols.len()), (&parsed.name, symbols));
            assert!(
                object
                    .symbols
                    .iter()
                    .map(|s| object.symbol_name(&s))
                    .eq(parsed.symbols.iter().map(|s| parsed.symbol_name(&s)))
            );
        }
        let error = loaded.object("broken.obj".to_owned(), &broken).err().unwrap().to_string();
        assert!(error.contains("broken.obj"), "{error}");
        let archive = b"!<arch>\n".to_vec();
        loaded.parse(par, &archive);
        assert!(loaded.archive(&archive).is_some_and(|((index, ..), hashed)| index.is_empty() && hashed.is_empty()));
        assert!(loaded.archive(&archive).is_none() && loaded.archive(&first).is_none());
    });
}
