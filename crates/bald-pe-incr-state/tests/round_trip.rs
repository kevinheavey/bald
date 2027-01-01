use bald_binary_read::endian::{ByteOrder, Le};
use bald_input_cache_format::{Generation, PeRevision};
use bald_pe_incr_model::{ObjectDetail, ObjectState, OutputState, Pinned, Resolved, SectionState};
use bald_pe_incr_state::state::{PATCHED, State, name_key};

fn fixture() -> State<'static> {
    State {
        binding_root: [0; 16],
        pseudo: None,
        revision: PeRevision([0x53; 16]),
        generation: Generation([0; 16]),
        overflow_users: Vec::new(),
        symbol_shapes: Vec::new(),
        symtab_policy: Vec::new(),
        machine: 0x8664,
        image_base: 0x1_4000_0000,
        code: bald_pe_incr_refs::CodeReferences {
            entry: vec![0x1234, 0x5678],
            retained: vec![0x9876],
            data_objects: vec![0],
        },
        image_hash: [7; 16],
        outputs: vec![OutputState {
            name: b".text".to_vec(),
            chars: 0x6000_0020,
            rva: 0x1000,
            file_off: 0x400,
            size: 0x3000,
            raw: 0x3000,
            reserve: (0x2000, 0x3000),
            cursor: 0x2010,
        }],
        roots: None,
        names: vec![
            (1, Resolved::Defined { rva: 0x1010, out: 0 }),
            (2, Resolved::Absolute(5)),
            (3, Resolved::Address(0x5000)),
        ]
        .into(),
        archives: vec![("a.lib".into(), [1; 16])],
        indexes: vec![("a.lib".into(), [4; 16], vec![(5, 6), (7, 8)])],
        updated_indexes: Vec::new(),
        importable: bald_pe_write_plan::Importable {
            specs: vec![bald_pe_write_plan::ImportSpec {
                dll: "k.dll".into(),
                name: Some("F".into()),
                hint: 3,
                library: "k.lib".into(),
            }],
            names: vec![(9, 1)],
        },
        objects: vec![
            ObjectState {
                origin: bald_pe_incr_model::ObjectOrigin::ArchiveMember,
                name: "a.lib(m.obj)".into(),
                digest: [2; 16],
                invariants: 0x1234,
                discarded_comdats: 0x5678,
                contents_comdats: 0x9abc,
                has_directives: true,
                private_weak: false,
                no_pdb_module: true,
                section_flags: bald_pe_incr_section_flags::section_flags(
                    [(0, 0x6000_0020), (1, 0xc000_0040)].into_iter(),
                ),
                detail: Some(ObjectDetail {
                    sections: vec![SectionState {
                        key: b".text\0#0".to_vec(),
                        out: 0,
                        off: 0x10,
                        len: 5,
                        capacity: 64,
                    }],
                    pinned: vec![Pinned { key: name_key(b"f"), rva: 0x1010, thunk_room: 64 }],
                    pdb_state: vec![9; 3],
                }),
                ranges: Vec::new(),
            },
            ObjectState {
                origin: bald_pe_incr_model::ObjectOrigin::Loose,
                name: "b.obj".into(),
                digest: [3; 16],
                invariants: 0,
                discarded_comdats: 0,
                contents_comdats: 0,
                has_directives: false,
                private_weak: false,
                no_pdb_module: false,
                section_flags: Default::default(),
                detail: None,
                ranges: vec![(0, 0x100, 0x40), (1, 8, 16)],
            },
        ],
        guard: None,
        ordered: None,
        tls_alignments: Vec::new(),
        dependent_load_flags: None,
        fail_if_mismatch: Some(vec![(b"_ITERATOR_DEBUG_LEVEL".to_vec(), b"2".to_vec())]),
        new_names: bald_pe_incr_export_state::NewNames::new(true, [7].into_iter()),
        keeps_dwarf: true,
        exports: None,
        shadowed: Vec::new(),
        pdata: Some((0, 24)),
        merges: vec![(b".CRT".to_vec(), 1)],
        groups: vec![b".rdata$reg".to_vec()],
        suffix_runs: {
            let mut recorder = bald_pe_incr_suffix_order::Recorder::default();
            recorder.note(1, 1, b".data$rm", 0x4000_0040, 8, 16);
            recorder.runs()
        },
        modules: 2,
        spare_used: 8,
        moved: Default::default(),
        vacated: Vec::new(),
        added: Default::default(),
        used: vec![0b10],
        any_comdats: vec![0b1],
        referenced: vec![(5, 1)],
        undefined: vec![(5, 1)],
        referencers: vec![(1, 0)],
        referencer_objects: vec![3],
        in_patch: Default::default(),
        patch_comdats: Default::default(),
        section_keys: Default::default(),
        selection_dependencies: Default::default(),
        rest_at: 0,
        rest_capacity: 0,
        stand_ins: vec![(7, 1)],
        collected: None,
        kept_aliases: vec![(1, 9)],
        weak_defaults: vec![3],
        missing_entry: Some(11),
        local_imports: vec![(12, 0), (12, u32::MAX)],
        chain_names: vec![(4, 0, 1), (4, u32::MAX, 0)],
        exporters: bald_pe_incr_state::state::Exporters {
            names: vec![(4, 0), (6, 0), (8, 2)],
            users: vec![2, 3],
            defines: vec![(0, 2), (1, 0), (1, 1)],
        },
        content_comdats: vec![5, 13],
        guid_imports_updated: false,
        guid_imports: Some(vec![
            0x8664u16.to_le_bytes().to_vec(),
            b"dll".to_vec(),
            b"name".to_vec(),
            b"name".to_vec(),
            1u16.to_le_bytes().to_vec(),
            1u16.to_le_bytes().to_vec(),
            0u16.to_le_bytes().to_vec(),
        ]),
        owners: Default::default(),
        load_ranks: Default::default(),
        order_stable: Default::default(),
        placed: Default::default(),
    }
}

/// Reuse the original fixed bytes and replace only the mutable tail.
fn splice_tail(original: &[u8], state: &State<'_>) -> (usize, Vec<u8>) {
    let (at, tail) = state.tail();
    (at, [&original[..at], &tail].concat())
}

#[test]
fn weak_value_updates_keep_archive_provider_role_even_at_equal_values() {
    let mut state = fixture();
    state.weak_defaults = vec![17];
    state.names = vec![(17, Resolved::Absolute(0))].into();
    state.add_weak(17, Resolved::Absolute(7));
    assert!(state.weak_default(17));
    let bytes = state.encode();
    let mut current = State::decode(&bytes).unwrap();
    assert_eq!(current.resolve_key(17), Some(Resolved::Absolute(7)));
    assert!(current.weak_default(17));
    current.add(17, Resolved::Absolute(7));
    assert!(!current.weak_default(17));
    let direct = current.encode();
    assert!(!State::decode(&direct).unwrap().weak_default(17));
    current.add_weak(17, Resolved::Absolute(7));
    assert!(current.weak_default(17));
}

#[test]
fn optional_private_weak_presence_shares_the_existing_owner_flags() {
    let mut state = fixture();
    state.objects[0].private_weak = true;
    let bytes = state.encode();
    let current = State::decode(&bytes).unwrap();
    assert!(current.objects[0].is_member());
    assert!(!current.objects[1].is_member());
    assert!(current.objects[0].private_weak);
    assert!(current.objects[0].has_directives);
    assert!(!current.objects[1].private_weak);
    assert_eq!(current.groups, state.groups);
    assert_eq!(current.suffix_runs, state.suffix_runs, "the suffix runs survive the encoding");
}

#[test]
fn state_round_trips() {
    let state = fixture();
    let encoded = state.encode();
    let mut decoded = State::decode(&encoded).unwrap();
    assert_eq!(decoded.encode(), encoded);
    assert_eq!(State::recorded_revision(&encoded), Some(state.revision));
    assert_eq!(decoded.code, state.code);
    assert_eq!(decoded.objects[0].discarded_comdats, 0x5678);
    assert_eq!(decoded.objects[0].contents_comdats, 0x9abc);
    assert!(decoded.new_names.refused() && decoded.new_names.used_by_lto(7));
    assert_eq!(decoded.resolve(b"missing"), None,);
    // A patch's tail, spliced over the old one, decodes to its state.
    decoded.add(name_key(b"new"), Resolved::Address(0x40));
    decoded.outputs[0].cursor += 8;
    decoded.code.retained.push(0xabcd);
    decoded.guard = Some(Box::new(bald_pe_incr_synthetic::Guard::default()));
    let (_, spliced) = splice_tail(&encoded, &decoded);
    let again = State::decode(&spliced).unwrap();
    assert_eq!(again.resolve(b"new"), Some(Resolved::Address(0x40)));
    assert_eq!(again.outputs[0].cursor, decoded.outputs[0].cursor);
    assert_eq!(again.guard, decoded.guard);
    assert_eq!(again.encode(), decoded.encode());
}

#[test]
fn a_streamed_state_is_the_encoded_one() {
    let mut state = fixture();
    for size in [0, 3 << 20] {
        state.objects[0].detail.as_mut().unwrap().pdb_state = vec![7; size];
        let (mut streamed, mut pieces) = (Vec::new(), 0);
        let write = |piece: &[u8]| {
            streamed.extend_from_slice(piece);
            pieces += 1;
            Ok(())
        };
        state.stream(write).unwrap();
        assert!(streamed == state.encode());
        assert_eq!(pieces > 4, size != 0);
    }
}

#[test]
fn root_updates_without_an_owning_directory_are_rejected() {
    use bald_pe_incr_roots::{Action, Root, Roots};
    for update in 0..3 {
        let mut state = fixture();
        let mut roots = Roots::record([Root { key: 1, action: Action::Entry }].into_iter());
        match update {
            0 => roots.suppress(1, true),
            1 => roots.set_boundary(1, 0, 0),
            _ => roots.set_private_size(1, 4),
        }
        state.roots = Some(Box::new(roots));
        assert!(State::decode(&state.encode()).is_none());
    }
}

#[test]
fn compact_section_keys_preserve_fixed_position_in_state_and_patch_tails() {
    let mut state = fixture();
    let section = &mut state.objects[0].detail.as_mut().unwrap().sections[0];
    section.key = [b"\0c\x01".as_slice(), &[7; 16]].concat();
    let encoded = state.encode();
    let key = &state.objects[0].detail.as_ref().unwrap().sections[0].key;
    let at = encoded.windows(key.len()).position(|bytes| bytes == key).unwrap() + key.len();
    let mut malformed = encoded.clone();
    Le::put_at::<u64>(&mut malformed, at, 1u64 << 32);
    assert!(State::decode(&malformed).is_none());
    let mut decoded = State::decode(&encoded).unwrap();
    assert!(bald_pe_incr_model::keys::fixed_position(&decoded.objects[0].detail.as_ref().unwrap().sections[0].key));
    decoded.objects[0].detail.as_mut().unwrap().sections[0].key[2] = 0;
    let (_, spliced) = splice_tail(&encoded, &decoded);
    let decoded = State::decode(&spliced).unwrap();
    assert!(!bald_pe_incr_model::keys::fixed_position(&decoded.objects[0].detail.as_ref().unwrap().sections[0].key));
}

#[test]
fn many_users_can_retire_without_losing_roots_or_current_users() {
    let mut state = fixture();
    state.objects = (0..24).map(|_| fixture().objects.remove(1)).collect();
    state.names = vec![(1, Resolved::Address(0x1010))].into();
    state.used = vec![1];
    state.referenced.clear();
    state.referencers.clear();
    state.referencer_objects.clear();
    let users: Vec<u32> = (0..24).collect();
    state.overflow_users = bald_pe_incr_dependencies::encode(vec![(0, false, users.clone())]);
    let encoded = state.encode();
    let decoded = State::decode(&encoded).unwrap();
    assert_eq!(decoded.overflow_users, state.overflow_users);
    assert!(!decoded.movable(1));
    assert!(!state.movable(1));
    state.in_patch.extend(0..23);
    assert!(!state.movable(1));
    state.in_patch.insert(23);
    assert!(state.movable(1));
    // Retired original references disappear, but an unchanged patched user
    // with a current reference still pins the target.
    state.in_patch.remove(&23);
    state.referenced = vec![(PATCHED, 23)];
    assert!(state.movable(1));
    state.referenced.push((1, 23));
    assert!(!state.movable(1));
    state.in_patch.insert(23);
    assert!(state.movable(1));
    state.overflow_users = bald_pe_incr_dependencies::encode(vec![(0, true, users)]);
    assert!(!state.movable(1));
    state.overflow_users.truncate(17);
    assert!(!state.movable(1));
}

#[test]
fn few_users_also_retire_after_their_references_are_replaced() {
    let mut state = fixture();
    state.names = vec![(1, Resolved::Address(0x1010))].into();
    state.used = vec![1];
    state.referencers = vec![(0, 0)];
    state.referencer_objects = vec![0, 1];
    state.referenced.clear();
    state.in_patch.insert(0);
    assert!(!state.movable(1));
    state.referenced.push((PATCHED, 1));
    assert!(state.movable(1));
    state.referenced.push((1, 1));
    assert!(!state.movable(1));
}

#[test]
fn bundle_keeps_the_generation_across_two_revisions() {
    let mut state = fixture();
    state.machine = 0x14c;
    state.generation = Generation(state.revision.0);
    let mut packed = bald_pe_incr_container::pack(&state.encode(), b"snapshot", None, 0).unwrap();
    let start = State::decode(&packed).unwrap().rest_at;
    let prefix = packed[..start].to_vec();
    for new in [PeRevision([0x54; 16]), PeRevision([0x55; 16])] {
        let mut current = State::decode(&packed).unwrap();
        let stale = current.revision;
        assert_eq!(State::recorded_revision(&packed), Some(stale));
        current.revision = new;
        let (_, updated) = splice_tail(&packed, &current);
        packed = updated;
        assert_eq!(packed[..start], prefix);
        assert_eq!(packed[start + 32..start + 48], new.0);
        assert_eq!(State::recorded_generation(&packed), Some(state.generation));
        assert_eq!(State::recorded_revision(&packed), Some(new));
        assert_ne!(State::recorded_revision(&packed), Some(stale));
        assert_eq!(State::recorded_revision(&packed[..start + 47]), None);
        assert!(State::decode(&packed[..start + 47]).is_none());
    }
}

#[test]
fn pe32_state_is_packable_and_round_trips() {
    let mut state = fixture();
    state.machine = 0x14c;
    state.generation = Generation([0x53; 16]);
    let bytes = state.encode();
    let packed = bald_pe_incr_container::pack(&bytes, b"snapshot", None, 0).unwrap();
    let decoded = State::decode(&packed).unwrap();
    assert_eq!(decoded.generation, state.generation);
    assert_eq!(decoded.machine, state.machine);
    assert_eq!(decoded.objects.len(), state.objects.len());
    let mut foreign = bytes;
    foreign[..8].copy_from_slice(b"notstate");
    assert!(bald_pe_incr_container::pack(&foreign, b"snapshot", None, 0).is_none());
}

#[test]
fn legacy_explicit_zero_load_flags_require_a_clean_link() {
    let mut state = fixture();
    let omitted = state.encode();
    state.dependent_load_flags = Some(std::num::NonZeroU16::MIN);
    let mut bytes = state.encode();
    // Both encodings use one byte. Locate the field without assuming a fixed snapshot layout.
    assert_eq!(omitted.len(), bytes.len());
    let differences: Vec<_> = omitted.iter().zip(&bytes).enumerate().filter(|(_, (a, b))| a != b).collect();
    let [(at, (&0, &2))] = differences[..] else { panic!("unexpected load flag encoding") };
    bytes[at] = 1;
    assert!(State::decode(&bytes).is_none());
}

#[test]
fn loader_facts_preserve_full_width_flags_and_validate_provider_ownership() {
    let mut state = fixture();
    state.tls_alignments = vec![(0, 8192)];
    state.dependent_load_flags = Some(std::num::NonZeroU16::MAX);
    let encoded = state.encode();
    let decoded = State::decode(&encoded).unwrap();
    assert_eq!(decoded.tls_alignments, state.tls_alignments);
    assert_eq!(decoded.dependent_load_flags, Some(std::num::NonZeroU16::MAX));
    for providers in [vec![(0, 3)], vec![(0, 16), (0, 32)], vec![(u32::MAX, 16)]] {
        state.tls_alignments = providers;
        assert!(State::decode(&state.encode()).is_none());
    }
}

fn pseudo(owner: u32, output: u32, rva: u32, capacity: u32) -> Vec<u8> {
    let site = bald_pe_incr_pseudo_state::Site {
        import: bald_pe_incr_pseudo_state::IatKey(11),
        source: bald_pe_incr_pseudo_state::SourceKey(12),
        section: bald_pe_incr_pseudo_state::SectionKey(13),
        offset: 0,
        bits: bald_pe_incr_pseudo_state::Width::new(64).expect("supported pseudo-relocation width"),
        rva: 0x1010,
        ordinal: 0,
    };
    bald_pe_incr_pseudo_state::record(
        bald_pe_incr_pseudo_state::Table { output, rva, used: 1, capacity },
        [91, 92],
        127,
        &std::collections::BTreeMap::from([(owner, vec![site])]),
    )
    .unwrap()
}

#[test]
fn pseudo_state_is_optional_checked_and_published_in_the_mutable_tail() {
    let mut state = fixture();
    let ordinary = state.encode();
    assert_eq!(&ordinary[..8], b"BPEINCSZ");
    state.pseudo = Some(pseudo(0, 0, 0x1800, 3));
    let encoded = state.encode();
    assert_eq!(&encoded[..8], b"BPEINCPY");
    assert_eq!(&encoded[8..ordinary.len() - 2], &ordinary[8..ordinary.len() - 2]);
    // The optional GUID mode and optional binding root terminate both tails.
    assert_eq!(&encoded[encoded.len() - 2..], &ordinary[ordinary.len() - 2..]);
    assert_eq!(State::recorded_generation(&encoded), Some(state.generation));
    assert_eq!(State::recorded_revision(&encoded), Some(state.revision));
    let mut decoded = State::decode(&encoded).unwrap();
    assert_eq!(decoded.encode(), encoded);
    decoded.pseudo = Some(pseudo(1, 0, 0x2000, 7));
    let (_, updated) = splice_tail(&encoded, &decoded);
    let again = State::decode(&updated).unwrap();
    assert_eq!(again.pseudo, decoded.pseudo);
    assert_eq!(again.encode(), decoded.encode());
    for bad in [pseudo(2, 0, 0x1800, 1), pseudo(0, 1, 0x1800, 1), pseudo(0, 0, 0x0fff, 1), pseudo(0, 0, 0x3ffc, 1)] {
        state.pseudo = Some(bad);
        assert!(State::decode(&state.encode()).is_none());
    }
    for len in ordinary.len()..encoded.len() {
        assert!(State::decode(&encoded[..len]).is_none());
    }
    let mut corrupt = encoded.clone();
    corrupt[ordinary.len() + 20] ^= 1;
    assert!(State::decode(&corrupt).is_none());
    let mut mislabeled = encoded;
    mislabeled[..8].copy_from_slice(b"BPEINCSZ");
    assert!(State::decode(&mislabeled).is_none());
    assert!(State::decode(&ordinary).unwrap().pseudo.is_none());
}

#[test]
fn pseudo_pe32_container_keeps_generation_and_tail_offsets() {
    let mut state = fixture();
    state.machine = 0x14c;
    state.pseudo = Some(pseudo(0, 0, 0x1800, 2));
    let raw = state.encode();
    let packed = bald_pe_incr_container::pack(&raw, b"snapshot", None, 0).unwrap();
    assert_eq!(State::recorded_generation(&packed), Some(state.generation));
    assert_eq!(State::recorded_revision(&packed), Some(state.revision));
    let mut decoded = State::decode(&packed).unwrap();
    decoded.pseudo = Some(pseudo(1, 0, 0x1900, 4));
    let (_, updated) = splice_tail(&packed, &decoded);
    assert_eq!(State::decode(&updated).unwrap().pseudo, decoded.pseudo);
}

#[test]
fn partial_guid_import_records_are_rejected_before_reuse() {
    let mut state = fixture();
    let complete = state.guid_imports.clone().unwrap();
    assert_eq!(complete.len(), 7);
    for count in 1..14 {
        state.guid_imports = Some(complete.iter().cycle().take(count).cloned().collect());
        assert_eq!(State::decode(&state.encode()).is_some(), count == 7);
    }
    state.guid_imports = Some(Vec::new());
    assert!(State::decode(&state.encode()).is_some());
    state.guid_imports = Some(complete.iter().cycle().take(14).cloned().collect());
    assert!(State::decode(&state.encode()).is_some());
}

#[test]
fn current_guid_import_membership_is_atomic_with_the_mutable_tail() {
    let original = fixture().encode();
    let original_imports = State::decode(&original).unwrap().guid_imports.unwrap();
    let mut current = original.clone();
    for count in [0, 14, 7] {
        let mut state = State::decode(&current).unwrap();
        state.guid_imports = Some(original_imports.iter().cycle().take(count).cloned().collect());
        state.guid_imports_updated = true;
        let (at, next) = splice_tail(&original, &state);
        let decoded = State::decode(&next).unwrap();
        assert!(decoded.guid_imports_updated);
        assert_eq!(decoded.guid_imports, state.guid_imports);
        assert_eq!(&next[..at], &original[..at]);
        // Removing even the complete override cannot expose a fixed import
        // list as current: the state requires its tail mode byte.
        for cut in 1..=next.len() - at {
            assert!(State::decode(&next[..next.len() - cut]).is_none());
        }
        current = next;
    }
}

#[test]
fn binding_roots_are_atomic_tail_updates_with_checked_optional_records() {
    let original = fixture().encode();
    let mut current = original.clone();
    for root in [[7; 16], [8; 16], [0; 16], [7; 16]] {
        let mut state = State::decode(&current).unwrap();
        state.binding_root = root;
        let (at, next) = splice_tail(&original, &state);
        assert_eq!(State::decode(&next).unwrap().binding_root, root);
        assert_eq!(&next[..at], &original[..at]);
        assert!(State::decode(&next[..next.len() - 1]).is_none());
        let flag = next.len() - if root == [0; 16] { 1 } else { 17 };
        let mut malformed = next.clone();
        malformed[flag] = 2;
        assert!(State::decode(&malformed).is_none());
        if root != [0; 16] {
            malformed = next.clone();
            malformed[flag + 1..].fill(0);
            assert!(State::decode(&malformed).is_none());
        }
        current = next;
    }
}

#[test]
fn fail_if_mismatch_agreement_is_fixed_and_optional_for_older_states() {
    let mut state = fixture();
    let pairs = vec![
        (b"_CRT_STDIO_ISO_WIDE_SPECIFIERS".to_vec(), b"0".to_vec()),
        (b"_ITERATOR_DEBUG_LEVEL".to_vec(), b"2".to_vec()),
    ];
    state.fail_if_mismatch = Some(pairs.clone());
    let encoded = state.encode();
    let decoded = State::decode(&encoded).unwrap();
    assert_eq!(decoded.fail_if_mismatch, Some(pairs.clone()));
    // A patch rewrites only the tail, which leaves the agreement in place.
    let (at, patched) = splice_tail(&encoded, &decoded);
    assert_eq!(State::decode(&patched).unwrap().fail_if_mismatch, Some(pairs.clone()));
    assert!(encoded[..at].windows(pairs[1].0.len()).any(|w| w == pairs[1].0.as_slice()));
    // A state recorded before the field admits no pair.
    state.fail_if_mismatch = None;
    assert_eq!(State::decode(&state.encode()).unwrap().fail_if_mismatch, None);
    // Unsorted pairs are malformed and admit none either.
    state.fail_if_mismatch = Some(pairs.into_iter().rev().collect());
    assert_eq!(State::decode(&state.encode()).unwrap().fail_if_mismatch, None);
}

#[test]
fn export_directives_and_cells_ride_in_the_patch_tail() {
    let mut state = fixture();
    assert!(State::decode(&state.encode()).unwrap().exports.is_none());
    state.shadowed = vec![3, u128::MAX];
    assert_eq!(State::decode(&state.encode()).unwrap().shadowed, [3, u128::MAX]);
    let mut exports = bald_pe_incr_export_state::Exports {
        automatic: true,
        patchable: true,
        dll_name: b"t.dll".to_vec(),
        objects: vec![(0, vec![b"f".to_vec()])],
        ..Default::default()
    };
    state.exports = Some(Box::new(exports.clone()));
    let encoded = state.encode();
    let mut decoded = State::decode(&encoded).unwrap();
    assert_eq!(decoded.exports.as_deref(), Some(&exports));
    // A patch that rewrites the table records its directives and cells.
    assert!(exports.update(0, vec![b"f".to_vec(), b"g,DATA".to_vec()]));
    assert!(!exports.update(1, Vec::new()));
    exports.cells = Some(vec![(7, 0x2010)]);
    decoded.exports = Some(Box::new(exports.clone()));
    let (_, patched) = splice_tail(&encoded, &decoded);
    assert_eq!(State::decode(&patched).unwrap().exports.as_deref(), Some(&exports));
}

#[test]
fn an_ambiguous_legacy_origin_requires_a_fresh_record() {
    use bald_pe_incr_model::ObjectOrigin;
    let name = "a.lib(m.obj)";
    assert_eq!(ObjectOrigin::decode(0, name), None);
    assert_eq!(ObjectOrigin::decode(0, "plain.obj"), Some(ObjectOrigin::Loose));
    assert_eq!(ObjectOrigin::decode(ObjectOrigin::Loose as usize, name), Some(ObjectOrigin::Loose));
    assert_eq!(ObjectOrigin::decode(ObjectOrigin::ArchiveMember as usize, name), Some(ObjectOrigin::ArchiveMember));
    assert_eq!(ObjectOrigin::decode(ObjectOrigin::LazyObject as usize, name), Some(ObjectOrigin::LazyObject));
}
