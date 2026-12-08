use bald_wasm_args::parse;
use bald_wasm_memory_policy::{MemoryConfig, PageSize};

#[test]
fn a_later_memory_operand_replaces_a_malformed_one_in_its_own_slot() {
    for (bad, repair, expected) in [
        ("--page-size=0", "--page-size=1", MemoryConfig { page: PageSize::Byte, ..Default::default() }),
        ("--initial-heap=bad", "--initial-heap=0", MemoryConfig::default()),
        ("--initial-memory=bad", "--initial-memory=0", MemoryConfig::default()),
        ("--max-memory=bad", "--max-memory=0", MemoryConfig::default()),
    ] {
        let (opts, _) = parse(&["-o", "out.wasm", "a.o", bad, repair], false).unwrap().unwrap();
        assert_eq!(opts.memory, expected, "{bad} {repair}");
        assert!(parse(&["-o", "out.wasm", "a.o", repair, bad], false).is_err(), "{repair} {bad}");
    }
    assert!(parse(&["-o", "out.wasm", "a.o", "--initial-memory=bad", "--max-memory=0"], false).is_err());
    assert!(parse(&["-o", "out.wasm", "a.o", "--page-size", "--page-size=1"], false).is_err());
}
