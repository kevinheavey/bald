#[test]
fn arbitrary_configurations() {
    let mut generator = quickcheck::Gen::new(100);
    let mut bytes = Vec::new();
    for _ in 0..100 {
        let cfg = <DeflateConfig as quickcheck::Arbitrary>::arbitrary(&mut generator);
        for value in [cfg.level, cfg.method as i32, cfg.window_bits, cfg.mem_level, cfg.strategy as i32] {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
    }
    std::fs::write("config.bin", bytes).unwrap();
}
