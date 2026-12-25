//! What the bitstream reader finds in whole files.
use bald_llvm_irsymtab::bitstream::{extract, may_have_linker_options, module_triple};
use bald_test_support_bitcode::{Writer, blob};

#[test]
fn inherited_abbreviations_are_not_copied_into_each_block() {
    // Many BLOCKINFO definitions times many table blocks once took
    // quadratic time: every block cloned the inherited list.
    const COUNT: usize = 20_000;
    let mut info = Writer::default();
    info.set_bid(25);
    for _ in 0..COUNT {
        info.define_blob::<3, 1>();
    }
    info.end();
    let mut empty = Writer::default();
    empty.end();
    let mut file = Writer::bitcode();
    file.block::<0>(&info.bytes);
    for _ in 0..COUNT {
        file.block::<25>(&empty.bytes);
    }
    let start = std::time::Instant::now();
    let tables = extract(&file.bytes).unwrap();
    assert!(tables.symbols.is_empty());
    let elapsed = start.elapsed();
    assert!(elapsed.as_secs() < 5, "took {elapsed:?}");
}

#[test]
fn module_triple_without_a_serialized_symbol_table() {
    let expected = b"x86_64-unknown-linux-gnu";
    let mut module = Writer::default();
    module.bits(3, 3);
    module.vbr::<6>(2);
    module.vbr::<6>(expected.len() as u64);
    for &byte in expected {
        module.vbr::<6>(u64::from(byte));
    }
    module.end();
    let mut file = Writer::bitcode();
    file.block::<8>(&module.bytes);
    assert_eq!(module_triple(&file.bytes).unwrap().as_deref(), Some(expected.as_slice()));
    for end in 0..file.bytes.len() {
        let _ = module_triple(&file.bytes[..end]);
    }
}

#[test]
fn linker_options_are_found_only_in_module_metadata() {
    let module = |code, text: &[u8]| {
        let mut metadata = Writer::default();
        metadata.bits(3, 3);
        metadata.vbr::<6>(code);
        metadata.vbr::<6>(text.len() as u64);
        for &byte in text {
            metadata.vbr::<6>(u64::from(byte));
        }
        metadata.end();
        let mut body = Writer::default();
        // A nested block, whose ID has the three bits of its parent's IDs.
        body.bits(1, 3);
        body.vbr::<8>(15); // METADATA_BLOCK_ID
        body.vbr::<4>(3);
        body.align();
        body.bits((metadata.bytes.len() / 4) as u64, 32);
        metadata.bytes.iter().for_each(|&byte| body.bits(u64::from(byte), 8));
        body.end();
        let mut file = Writer::bitcode();
        file.block::<8>(&body.bytes);
        file.bytes
    };
    assert!(may_have_linker_options(&module(4, b"llvm.linker.options")).unwrap());
    // The module flag that LLVM upgrades to it.
    assert!(may_have_linker_options(&module(1, b"Linker Options")).unwrap());
    assert!(!may_have_linker_options(&module(4, b"llvm.module.flags")).unwrap());
    let mut plain = Writer::bitcode();
    plain.block::<8>(&[0; 4]);
    plain.block::<25>(&blob(b"symbols"));
    plain.block::<23>(&blob(b"strings"));
    assert!(!may_have_linker_options(&plain.bytes).unwrap());
}
