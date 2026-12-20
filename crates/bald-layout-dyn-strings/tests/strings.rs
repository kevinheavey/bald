use bald_layout_dyn_strings::base::validate_dynstr_growth;
use bald_layout_dyn_strings::suffixes::compact_symbol_names;
use bald_layout_types::DynStringOffset;

#[test]
fn dynamic_string_capacity_is_fallible() {
    validate_dynstr_growth(1, [3, 5], "test").unwrap();
    assert!(validate_dynstr_growth(u32::MAX as usize, [0], "test").is_err());
    assert!(validate_dynstr_growth(usize::MAX, [0], "test").is_err());
}

#[test]
fn names_refer_to_surviving_strings_in_either_order() {
    let mut names: Vec<&[u8]> = vec![b"time", b"clock_gettime", b"gettime", b"\xff", b"clock_gettime", b"foo\xff"];
    names.resize(u64::BITS as usize - 1, b"time");
    names.push(b"__vdso_clock_gettime");
    for expected in [b"\0VER\0foo\xff\0__vdso_clock_gettime\0", b"\0VER\0__vdso_clock_gettime\0foo\xff\0"] {
        let mut table = b"\0VER\0".to_vec();
        let mut offsets = Vec::new();
        for name in &names {
            offsets.push(DynStringOffset::from_usize_unchecked(table.len()));
            table.extend_from_slice(name);
            table.push(0);
        }
        compact_symbol_names(&mut table, &mut offsets);
        assert_eq!(&table, expected);
        for (name, offset) in names.iter().zip(offsets) {
            let start = offset.index();
            assert_eq!(&table[start..start + name.len()], *name);
            assert_eq!(table[start + name.len()], 0);
        }
        names.reverse();
    }
}

#[test]
fn empty_single_and_large_tables_keep_the_linear_layout() {
    for count in [0, 1, u64::BITS as usize + 1] {
        let mut table = b"name\0".repeat(count);
        let mut offsets: Vec<_> = (0..count).map(|i| DynStringOffset::from_usize_unchecked(i * 5)).collect();
        compact_symbol_names(&mut table, &mut offsets);
        assert_eq!(table, b"name\0".repeat(count));
        for (i, offset) in offsets.iter().enumerate() {
            assert_eq!(offset.index(), i * 5);
        }
    }
}
