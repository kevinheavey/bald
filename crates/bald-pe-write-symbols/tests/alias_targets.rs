use bald_pe_write_symbols::symbols::OutputSymbols;

#[test]
fn weak_fallback_precedes_alternate_and_cycles_are_bounded() {
    let mut symbols = OutputSymbols::default();
    symbols.alternate_by_source.insert(b"root", b"wrong");
    symbols.coff_weak_by_source.insert(b"root", b"weak");
    symbols.alternate_by_source.insert(b"weak", b"leaf");
    assert!(symbols.alias_targets(b"root").eq([b"weak".as_slice(), b"leaf"]));
    assert!(symbols.alias_targets(b"leaf").next().is_none());

    symbols.alternate_by_source.insert(b"leaf", b"weak");
    assert!(symbols.alias_targets(b"root").nth(4).is_none());
}
