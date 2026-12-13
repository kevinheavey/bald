use bald_elf_replace_state::State;

#[test]
fn matching_unreadable_states_require_a_full_link() {
    let state = State { generation: [17; 16], output_size: 12345, ..State::default() };
    let directory = std::env::temp_dir().join(format!(
        "bald-replace-state-admission-{}-{}",
        std::process::id(),
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
    ));
    std::fs::create_dir(&directory).unwrap();
    let path = directory.join("state");
    let load = || State::read_matching(&path, &state.generation, state.output_size);
    let blocked = || State::blocks_in_place(&path, &state.generation, state.output_size);
    assert_eq!(load(), Ok(None));
    assert!(!blocked());
    let current = state.encode();
    std::fs::write(&path, &current).unwrap();
    assert!(blocked());
    assert_eq!(load(), Ok(Some(state.clone())));
    let mut trailing = current.clone();
    trailing.push(0);
    // A valid checksum does not establish the restored area's bounds.
    let mut overfull = current.clone();
    let (body, checksum) = overfull.split_at_mut(current.len() - 4);
    body[32 + 12 * 32 + 16] = 1; // dynamic[4].used, capacity remains zero
    checksum.copy_from_slice(&bald_input_cache_check::blob_identity(body).1.to_le_bytes());
    for bytes in [current[..32].to_vec(), trailing, overfull] {
        std::fs::write(&path, &bytes).unwrap();
        assert!(blocked());
        assert!(load().is_err());
        assert!(!State::blocks_in_place(&path, &[18; 16], state.output_size));
        assert_eq!(State::read_matching(&path, &[18; 16], state.output_size), Ok(None));
        assert!(!State::blocks_in_place(&path, &state.generation, state.output_size + 1));
    }
    for bytes in [b"short".to_vec(), vec![0; 32]] {
        std::fs::write(&path, bytes).unwrap();
        assert!(blocked());
        assert!(load().is_err());
    }
    assert!(State::blocks_in_place(&directory, &state.generation, state.output_size));
    assert!(State::read_matching(&directory, &state.generation, state.output_size).is_err());
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn committed_image_requires_exactly_its_published_archive_ledger() {
    let cache = std::env::temp_dir().join(format!("bald-archive-ledger-{}", std::process::id()));
    let path = bald_elf_replace_state::beside(&cache);
    let mut state =
        State { generation: [9; 16], output_size: 2048, selected_members: Some(Vec::new()), ..State::default() };
    let read = |expected| State::read_for_image(&path, &[9; 16], 2048, expected);
    let empty = state.save_image(&cache).unwrap().revision;
    assert!(empty.is_some());
    assert_eq!(read(empty), Ok(Some(state.clone())));
    assert!(read(None).is_err());
    state.selected_members = Some(vec!["library.a(member.o)".into()]);
    let active = state.save_image(&cache).unwrap().revision;
    assert!(active.is_some() && active != empty);
    assert_eq!(read(active), Ok(Some(state)));
    assert!(read(empty).is_err());
    assert!(State::read_for_image(&path, &[8; 16], 2048, active).is_err());
    assert!(State::read_for_image(&path, &[9; 16], 2049, active).is_err());
    std::fs::remove_file(&path).unwrap();
    assert!(read(active).is_err());
    assert_eq!(read(None), Ok(None));
}
