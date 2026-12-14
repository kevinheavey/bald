use bald_validate_elf::{Elf, Section, Symbol};
use bald_validate_history::forward::candidates;

#[test]
fn only_disjoint_entry_ranges_can_host_jumps() {
    let section = Section {
        name: b".text",
        kind: 1,
        flags: 6,
        addr: 0,
        offset: 0,
        size: 16,
        align: 1,
        entsize: 0,
        link: 0,
        info: 0,
        data: &[0xcc; 16],
    };
    let first = Symbol { name: b"a", kind: 2, bind: 1, vis: 0, section: 1, value: 0, size: 6 };
    let second = Symbol { name: b"b", value: 6, size: 10, ..first };
    let mut obj = Elf {
        kind: 1,
        entry: 0,
        phoff: 0,
        sections: vec![section; 2],
        segments: Vec::new(),
        symbols: vec![second, first],
        relas: Vec::new(),
    };
    assert_eq!(candidates(0, &obj).len(), 2);
    obj.symbols.push(Symbol { name: b"alias", ..second });
    let valid = candidates(0, &obj);
    assert_eq!(valid.len(), 2);
    assert_eq!(valid[1].1.exports(), &[b"alias".to_vec(), b"b".to_vec()]);
    obj.symbols.pop();
    obj.symbols[0].bind = 0;
    assert_ne!(candidates(0, &obj)[1].1, candidates(1, &obj)[1].1);
    obj.symbols[0].bind = 1;
    for extra in [
        Symbol { name: b"alias", bind: 2, ..second },
        Symbol { name: b"label", value: 9, bind: 0, size: 0, ..second },
        Symbol { name: b"overlap", value: 12, size: 4, ..second },
    ] {
        obj.symbols.push(extra);
        let valid = candidates(0, &obj);
        assert_eq!(valid.len(), 1);
        assert_eq!(valid[0].0.name, first.name);
        obj.symbols.pop();
    }
    obj.symbols[0].value = 5;
    assert!(candidates(0, &obj).is_empty());
    obj.symbols[0].value = u64::MAX;
    assert_eq!(candidates(0, &obj).len(), 1);
    obj.symbols[1].size = 4;
    assert!(candidates(0, &obj).is_empty());
}

#[test]
fn successive_moves_match_the_entire_old_name() {
    use bald_validate_history::forward::{JumpError, checked_jump};
    let check = |name: &'static [u8]| {
        checked_jump(
            32,
            false,
            27i32.to_le_bytes(),
            Some(48),
            |addr| (addr == 48).then_some(b"foo".as_slice()),
            |addr| (addr == 64).then_some((name, true)),
        )
    };
    assert!(matches!(check(b"foo"), Ok(64)));
    assert!(matches!(check(b"foe"), Err(JumpError::WrongBody)));
}
