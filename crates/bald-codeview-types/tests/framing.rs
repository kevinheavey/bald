use bald_codeview_types::{Space, parse_record, record_iter};

fn record(payload: &[u8]) -> Vec<u8> {
    let mut out = ((payload.len() + 2) as u16).to_le_bytes().to_vec();
    out.extend(0x1203u16.to_le_bytes()); // LF_FIELDLIST
    out.extend(payload);
    out
}

fn member(name: &[u8]) -> Vec<u8> {
    let mut out = 0x150du16.to_le_bytes().to_vec(); // LF_MEMBER
    out.extend(0u16.to_le_bytes());
    out.extend(0x74u32.to_le_bytes()); // T_INT4
    out.extend(0u16.to_le_bytes()); // immediate offset
    out.extend(name);
    out.push(0);
    out
}

#[test]
fn field_names_padding_and_type_references_keep_independent_boundaries() {
    for name in [b"".as_slice(), b"a", b"ab", b"abc", "field_λ雪".as_bytes()] {
        let mut field = member(name);
        let padding = (4 - field.len() % 4) % 4;
        for n in (1..=padding).rev() {
            field.push(0xf0 + n as u8);
        }
        // LF_NESTTYPE, reserved halfword, type index, NUL-terminated name.
        let mut nested = vec![0x10, 0x15, 0, 0];
        nested.extend(0x75u32.to_le_bytes());
        nested.extend(b"Nested\0");
        let mut payload = field.clone();
        payload.extend(&nested);
        let bytes = record(&payload);
        let mut references = Vec::new();
        let parsed = parse_record(&bytes, &mut references).unwrap();
        let refs = parsed.references(&references);
        assert_eq!(refs.len(), 2);
        assert_eq!(refs[0].at, 8);
        assert_eq!(usize::from(refs[1].at), 4 + field.len() + 4);
        assert!(refs.iter().all(|r| r.space == Space::Type));
        for i in field.len() - padding..field.len() {
            let mut bad = payload.clone();
            bad[i] ^= 1;
            assert!(parse_record(&record(&bad), &mut Vec::new()).is_err());
        }
    }
}

#[test]
fn truncated_member_cannot_borrow_numeric_or_name_bytes_from_the_next_record() {
    let complete = member(b"unterminated");
    let neighbor = record(&member(b"neighbor"));
    // Before the offset and through every non-NUL name prefix. A neighboring
    // record contains tempting zero bytes but is outside this record's view.
    for end in 8..complete.len() {
        let bad = record(&complete[..end]);
        let mut stream = bad;
        stream.extend(&neighbor);
        let mut iter = record_iter(&stream);
        let first = iter.next().unwrap().unwrap();
        assert!(parse_record(first, &mut Vec::new()).is_err(), "{end}");
        let second = iter.next().unwrap().unwrap();
        assert_eq!(second, neighbor);
        assert!(parse_record(second, &mut Vec::new()).is_ok());
        assert!(iter.next().is_none());
    }
}

#[test]
fn malformed_record_framing_reports_one_error_and_terminates() {
    for bytes in [vec![0], vec![0, 0], vec![1, 0, 0], vec![255, 255, 0, 0]] {
        let mut iter = record_iter(&bytes);
        assert!(iter.next().unwrap().is_err());
        assert!(iter.next().is_none());
    }
}

#[test]
fn friend_classes_and_virtual_function_offsets_have_their_own_sizes() {
    let mut friend = vec![0x0a, 0x14, 0, 0]; // LF_FRIENDCLS: reserved halfword, type.
    friend.extend(0x1000u32.to_le_bytes());
    let mut table = vec![0x0c, 0x14, 0, 0]; // LF_VFUNCOFF: reserved halfword, type, offset.
    table.extend(0x1001u32.to_le_bytes());
    table.extend(8u32.to_le_bytes());
    let bytes = record(&[friend, table, member(b"last")].concat());
    let mut references = Vec::new();
    let parsed = parse_record(&bytes, &mut references).unwrap();
    assert_eq!(parsed.references(&references).iter().map(|r| r.at).collect::<Vec<_>>(), [8, 16, 28]);
}

/// Types no C++ compiler emits today must not fail a link: `__based`
/// pointers, and leaves that only older or other compilers use.
#[test]
fn based_pointers_and_rare_leaves_are_kept() {
    let typed = |leaf: u16, payload: &[u32]| {
        let mut out = (payload.len() as u16 * 4 + 2).to_le_bytes().to_vec();
        out.extend(leaf.to_le_bytes());
        payload.iter().for_each(|word| out.extend(word.to_le_bytes()));
        out
    };
    for (kind, places) in [(3, &[4][..]), (7, &[4]), (8, &[4, 12]), (9, &[4]), (12, &[4])] {
        let bytes = typed(0x1002, &[0x1000, kind, 0x1001]);
        let mut references = Vec::new();
        let parsed = parse_record(&bytes, &mut references).unwrap();
        let at: Vec<_> = parsed.references(&references).iter().map(|r| usize::from(r.at)).collect();
        assert_eq!(at, places, "pointer kind {kind}");
    }
    for leaf in [0x1508, 0x1518, 0x151b] {
        assert!(parse_record(&typed(leaf, &[0x74, 0x74, 4, 0]), &mut Vec::new()).is_ok(), "{leaf:#x}");
    }
}

/// lld-link copies a field list from the first member it does not know on.
#[test]
fn unknown_field_list_members_are_kept() {
    let mut modified = vec![0x13, 0x15, 3, 0]; // LF_MEMBERMODIFY: attributes, type, name.
    modified.extend(0x1000u32.to_le_bytes());
    modified.extend(b"member\0\xf1");
    let unknown = vec![0x77, 0x15, 0, 0, 1, 0x10, 0, 0];
    for (fields, places) in
        [([modified, member(b"last")].concat(), &[8, 24][..]), ([member(b"last"), vec![0xf1], unknown].concat(), &[8])]
    {
        let bytes = record(&fields);
        let mut references = Vec::new();
        let parsed = parse_record(&bytes, &mut references).unwrap();
        assert_eq!(parsed.references(&references).iter().map(|r| r.at).collect::<Vec<_>>(), places);
    }
}
