//! Providers and pulls looked up for many names together, against a search
//! for one name at a time.
use bald_coff::CoffObject;
use bald_input_cache_format::{Generation, PeRevision};
use bald_pe_incr_model::{ObjectDetail, ObjectOrigin, ObjectState, OutputState, Pinned, Resolved, SectionState};
use bald_pe_incr_pull::{fresh_owner, given_up, provide, pull_all, vacated};
use bald_pe_incr_state::state::{State, name_key};
use rustc_hash::FxHashMap;
use std::collections::BTreeSet;

fn state(objects: Vec<ObjectState>, archives: Vec<String>, names: Vec<(u128, Resolved)>) -> State<'static> {
    State {
        binding_root: [0; 16],
        pseudo: None,
        revision: PeRevision([0; 16]),
        generation: Generation([0; 16]),
        overflow_users: Vec::new(),
        symbol_shapes: Vec::new(),
        symtab_policy: Vec::new(),
        machine: 0x8664,
        image_base: 0x1_4000_0000,
        code: Default::default(),
        image_hash: [0; 16],
        outputs: vec![OutputState {
            name: b".bss".to_vec(),
            chars: 0xc000_0080,
            rva: 0x1000,
            file_off: 0,
            size: 0x10_0000,
            raw: 0,
            reserve: (0, 0),
            cursor: 0,
        }],
        roots: None,
        names: names.into(),
        archives: archives.into_iter().map(|path| (path, [0; 16])).collect(),
        indexes: Vec::new(),
        updated_indexes: Vec::new(),
        importable: Default::default(),
        collected: None,
        objects,
        guard: None,
        ordered: None,
        tls_alignments: Vec::new(),
        dependent_load_flags: None,
        fail_if_mismatch: None,
        new_names: bald_pe_incr_export_state::NewNames::new(false, [].into_iter()),
        keeps_dwarf: false,
        exports: None,
        shadowed: Vec::new(),
        pdata: None,
        merges: Vec::new(),
        groups: Vec::new(),
        suffix_runs: Default::default(),
        modules: 0,
        spare_used: 0,
        moved: Default::default(),
        vacated: Vec::new(),
        added: Default::default(),
        used: Vec::new(),
        any_comdats: Vec::new(),
        referenced: Vec::new(),
        undefined: Vec::new(),
        referencers: Vec::new(),
        referencer_objects: Vec::new(),
        in_patch: Default::default(),
        patch_comdats: Default::default(),
        section_keys: Default::default(),
        selection_dependencies: Default::default(),
        rest_at: 0,
        rest_capacity: 0,
        stand_ins: Vec::new(),
        kept_aliases: Vec::new(),
        weak_defaults: Vec::new(),
        missing_entry: None,
        local_imports: Vec::new(),
        chain_names: Vec::new(),
        exporters: Default::default(),
        content_comdats: Vec::new(),
        guid_imports_updated: false,
        guid_imports: None,
        owners: Default::default(),
        load_ranks: Default::default(),
        order_stable: Default::default(),
        placed: Default::default(),
    }
}

/// An object with one four-byte `.bss` COMDAT a definition.
fn coff(defined: &[String], undefined: &[String]) -> Vec<u8> {
    let mut out = Vec::new();
    let symbols = 20 + 40 * defined.len();
    out.extend(0x8664u16.to_le_bytes());
    out.extend((defined.len() as u16).to_le_bytes());
    out.extend(0u32.to_le_bytes());
    out.extend((symbols as u32).to_le_bytes());
    out.extend(((3 * defined.len() + undefined.len()) as u32).to_le_bytes());
    out.extend([0; 4]);
    for _ in defined {
        out.extend(b".bss\0\0\0\0");
        out.extend([0; 8]);
        out.extend(4u32.to_le_bytes());
        out.extend([0; 16]);
        out.extend(0xc030_1080u32.to_le_bytes());
    }
    let sections = (1..=defined.len() as u16).chain(std::iter::repeat_n(0, undefined.len()));
    for (name, section) in defined.iter().chain(undefined).zip(sections) {
        if section != 0 {
            // The section's own symbol, with its size and `any` selection.
            out.extend(b".bss\0\0\0\0\0\0\0\0");
            out.extend(section.to_le_bytes());
            out.extend([0, 0, 3, 1]);
            out.extend(4u32.to_le_bytes());
            out.extend([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]);
        }
        let mut short = [0; 8];
        short[..name.len()].copy_from_slice(name.as_bytes());
        out.extend(short);
        out.extend([0; 4]);
        out.extend(section.to_le_bytes());
        out.extend([0, 0, 2, 0]);
    }
    out.extend(4u32.to_le_bytes());
    out
}

/// An archive of `(name, definitions, object)`, whose index lists the
/// definitions in `order`.
fn archive(members: &[(String, Vec<String>, Vec<u8>)], order: &[(usize, usize)]) -> Vec<u8> {
    let names: usize = order.iter().map(|&(m, d)| members[m].1[d].len() + 1).sum();
    let index = 4 + 4 * order.len() + names;
    let mut offsets = Vec::new();
    let mut at = 8 + 60 + index.next_multiple_of(2);
    for (_, _, body) in members {
        offsets.push(at as u32);
        at += 60 + body.len().next_multiple_of(2);
    }
    let mut table = (order.len() as u32).to_be_bytes().to_vec();
    order.iter().for_each(|&(m, _)| table.extend(offsets[m].to_be_bytes()));
    order.iter().for_each(|&(m, d)| table.extend([members[m].1[d].as_bytes(), b"\0"].concat()));
    let mut out = b"!<arch>\n".to_vec();
    let mut add = |name: &str, body: &[u8]| {
        out.extend(format!("{name:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", 0, 0, 0, 0, body.len()).into_bytes());
        out.extend(body);
        out.resize(out.len().next_multiple_of(2), b'\n');
    };
    add("/", &table);
    members.iter().for_each(|(name, _, body)| add(&format!("{name}/"), body));
    out
}

struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 = self.0.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
        (self.0 >> 33) as usize % limit
    }

    fn shuffle<T>(&mut self, items: &mut [T]) {
        (1..items.len()).rev().for_each(|i| items.swap(i, self.below(i + 1)));
    }
}

fn slot(i: usize) -> (u64, u64) {
    (0x1000 + 16 * i as u64, 16 * i as u64)
}

#[test]
fn stand_ins_find_the_providers_one_search_a_name_finds() {
    let dir = tempfile::tempdir().unwrap();
    let mut random = Random(7);
    let (mut provided, mut missing) = (0, 0);
    for case in 0..300 {
        let names: Vec<String> = (0..1 + random.below(12)).map(|i| format!("w{i}")).collect();
        let share = 1 + random.below(4);
        // Object 0 changed; the others are loose or members, in any order.
        let count = 2 + random.below(9);
        let defines: Vec<BTreeSet<usize>> =
            (0..count)
                .map(|i| {
                    if i == 0 {
                        BTreeSet::new()
                    } else {
                        (0..names.len()).filter(|_| random.below(5) < share).collect()
                    }
                })
                .collect();
        let homes: Vec<usize> = (0..count).map(|i| if i == 0 { 0 } else { random.below(4) }).collect();
        let path = |home: usize| dir.path().join(format!("{case}-{home}.lib")).to_str().unwrap().to_owned();
        let mut orders = vec![Vec::new(); 4];
        let mut owners = Vec::new();
        for i in 0..count {
            let object = coff(&defines[i].iter().map(|&n| names[n].clone()).collect::<Vec<_>>(), &[]);
            let name = if homes[i] == 0 {
                let name = dir.path().join(format!("{case}-{i}.obj"));
                std::fs::write(&name, object).unwrap();
                name.to_str().unwrap().to_owned()
            } else {
                orders[homes[i]].push(i);
                format!("{}(m{i}.obj)", path(homes[i]))
            };
            owners.push(fresh_owner(name, [0; 16], ObjectOrigin::Loose));
        }
        for (home, order) in orders.iter_mut().enumerate().skip(1) {
            random.shuffle(order);
            let members: Vec<_> = (order.iter())
                .map(|&i| {
                    let defined: Vec<String> = defines[i].iter().map(|&n| names[n].clone()).collect();
                    (format!("m{i}.obj"), defined.clone(), coff(&defined, &[]))
                })
                .collect();
            std::fs::write(path(home), archive(&members, &[])).unwrap();
        }
        let pins: Vec<Pinned> = names
            .iter()
            .enumerate()
            .map(|(i, n)| Pinned { key: name_key(n.as_bytes()), rva: slot(i).0, thunk_room: 0 })
            .collect();
        owners[0].detail = Some(ObjectDetail {
            sections: (0..names.len())
                .map(|i| SectionState { key: Vec::new(), out: 0, off: slot(i).1, len: 4, capacity: 16 })
                .collect(),
            pinned: pins.clone(),
            pdb_state: Vec::new(),
        });
        let mut image: Vec<_> = pins.iter().map(|pin| (pin.key, Resolved::Defined { rva: pin.rva, out: 0 })).collect();
        image.sort_unstable_by_key(|entry| entry.0);
        let mut state = state(owners, (1..4).map(path).collect(), image);
        state.in_patch.insert(0);
        for pin in &pins {
            for object in 0..count {
                if random.below(4) == 0 {
                    state.referenced.push((pin.key, object as u32));
                }
            }
        }
        state.referenced.sort_unstable();

        // One name at a time: referrers, then loose objects, then archives
        // in the order of their first objects that are not referrers.
        let provider = |n: usize| {
            let key = pins[n].key;
            let referrers: Vec<usize> =
                state.referenced.iter().filter(|r| r.0 == key && r.1 != 0).map(|r| r.1 as usize).collect();
            let has = |i: &usize| defines[*i].contains(&n);
            let rest: Vec<usize> = (1..count).filter(|i| !referrers.contains(i)).collect();
            let mut asked: Vec<usize> = rest.iter().copied().filter(|&i| homes[i] == 0).collect();
            for &first in rest.iter().filter(|&&i| homes[i] != 0) {
                let members = orders[homes[first]].iter().filter(|i| !referrers.contains(i));
                asked.extend(members);
            }
            referrers.iter().copied().find(has).or_else(|| asked.into_iter().find(has))
        };
        let expected: Option<Vec<(u128, u32)>> =
            (0..names.len()).map(|n| Some((pins[n].key, provider(n)? as u32))).collect();
        let changed = coff(&[], &[]);
        let objects = [(0, CoffObject::parse("changed.obj", &changed).unwrap())];
        let found = bald_test_support_par::par(|par| {
            provide::stand_ins(par, &mut state, &[], &objects, &pins, false).map(|verified| verified.install())
        });
        match expected {
            Some(mut expected) => {
                expected.sort_unstable();
                assert_eq!(found, Ok(()), "case {case}");
                assert_eq!(state.stand_ins, expected, "case {case}");
                provided += 1;
            }
            None => {
                assert!(found.unwrap_err().contains("no other object provides"), "case {case}");
                missing += 1;
            }
        }
    }
    assert!(provided > 30 && missing > 30, "{provided} {missing}");
}

/// Pull what `s0` needs of a library whose member `m` defines `s{m}` and
/// refers to `needs[m]`, its index in the order `order`.
fn pulled(needs: &[Vec<usize>], order: &[usize]) -> Vec<String> {
    let name = |i: usize| format!("s{i}");
    let members: Vec<_> = (needs.iter().enumerate())
        .map(|(i, needs)| {
            let object = coff(&[name(i)], &needs.iter().map(|&n| name(n)).collect::<Vec<_>>());
            (format!("m{i}.obj"), vec![name(i)], object)
        })
        .collect();
    let library = archive(&members, &order.iter().map(|&m| (m, 0)).collect::<Vec<_>>());
    let mut state = state(vec![fresh_owner("main.obj".into(), [0; 16], ObjectOrigin::Loose)], Vec::new(), Vec::new());
    let main = coff(&["main".into()], &[name(0)]);
    bald_test_support_par::par(|par| {
        let inputs = Default::default();
        let mut objects = vec![(0, CoffObject::parse("main.obj", &main).unwrap())];
        let archives = [("l.lib", bald_coff_archive::Archive::parse(par, &library).unwrap())];
        pull_all(par, &mut state, &archives, &mut objects, &FxHashMap::default(), &inputs).unwrap();
    });
    state.objects[1..].iter().map(|object| object.name.clone()).collect()
}

/// Each round's members in the index's order, whatever the round.
#[test]
fn members_are_pulled_in_rounds_of_the_index_s_order() {
    let mut random = Random(3);
    for _ in 0..100 {
        let count = 2 + random.below(40);
        let needs: Vec<Vec<usize>> = (0..count)
            .map(|i| {
                (0..random.below(4))
                    .map(|_| if random.below(2) == 0 { (i + 1) % count } else { random.below(count) })
                    .collect()
            })
            .collect();
        let mut order: Vec<usize> = (0..count).collect();
        random.shuffle(&mut order);
        let mut expected = Vec::new();
        let mut round = BTreeSet::from([0]);
        while !round.is_empty() {
            let new: Vec<usize> = order.iter().copied().filter(|m| round.contains(m)).collect();
            expected.extend(new.iter().copied());
            round = new.iter().flat_map(|&m| needs[m].iter().copied()).filter(|n| !expected.contains(n)).collect();
        }
        let expected: Vec<String> = expected.iter().map(|m| format!("l.lib(m{m}.obj)")).collect();
        assert_eq!(pulled(&needs, &order), expected);
    }
}

/// One round a member: rescanning everything each round takes minutes.
#[test]
fn a_long_chain_of_members_is_pulled() {
    let count = 20_000;
    let needs: Vec<Vec<usize>> = (0..count).map(|i| if i + 1 < count { vec![i + 1] } else { Vec::new() }).collect();
    assert_eq!(pulled(&needs, &(0..count).collect::<Vec<_>>()).len(), count);
}

fn defined_names(objects: &[(usize, CoffObject<'_>)], index: usize) -> Vec<u128> {
    let object = &objects.iter().find(|(at, _)| *at == index).unwrap().1;
    let defined = object.symbols.iter().filter(|symbol| symbol.section_number != 0);
    defined.map(|symbol| name_key(object.symbol_name(&symbol))).collect()
}

/// The slots of names that objects gave up, against a search of every object for each name.
#[test]
fn given_up_names_find_the_first_slot_at_their_address() {
    let mut random = Random(11);
    let mut found = 0;
    for _ in 0..200 {
        let names: Vec<String> = (0..40).map(|i| format!("g{i}")).collect();
        let count = 1 + random.below(4);
        let mut owners = Vec::new();
        let mut defines = Vec::new();
        for i in 0..count {
            let mut owner = fresh_owner(format!("{i}.obj"), [0; 16], ObjectOrigin::Loose);
            let held: Vec<usize> = (0..names.len()).filter(|_| random.below(3) == 0).collect();
            let mut sections: Vec<SectionState> = held
                .iter()
                .map(|&n| SectionState {
                    key: format!(".bss{i}-{n}").into_bytes(),
                    out: 0,
                    off: slot(n).1,
                    len: 4,
                    capacity: 16 * random.below(5).min(1) as u64,
                })
                .collect();
            sections.truncate(held.len() * 7 / 8);
            random.shuffle(&mut sections);
            let pinned = held.iter().map(|&n| Pinned {
                key: name_key(names[n].as_bytes()),
                rva: slot(n).0 + random.below(2) as u64,
                thunk_room: 0,
            });
            let pinned = pinned.collect();
            owner.detail = Some(ObjectDetail { sections, pinned, pdb_state: Vec::new() });
            owners.push(owner);
            let kept: Vec<String> = held.iter().filter(|_| random.below(4) == 0).map(|&n| names[n].clone()).collect();
            defines.push(coff(&kept, &[]));
        }
        let state = state(owners, Vec::new(), Vec::new());
        let mut objects: Vec<_> =
            defines.iter().enumerate().map(|(i, body)| (i, CoffObject::parse("changed.obj", body).unwrap())).collect();
        random.shuffle(&mut objects);
        // What the names resolve to is not told, so none is movable.
        let (plain, comdats, _, gave_up) = bald_test_support_par::par(|par| given_up(par, &state, &objects));
        assert!(comdats.is_empty());
        let lost = |&index: &usize| {
            let defined: Vec<u128> = defined_names(&objects, index);
            state.objects[index].detail.as_ref().unwrap().pinned.iter().any(|pin| !defined.contains(&pin.key))
        };
        assert_eq!(gave_up, objects.iter().map(|(index, _)| *index).filter(lost).collect::<Vec<_>>());
        let mut expected = Vec::new();
        for (key, pin) in &plain {
            let first = objects.iter().find_map(|(index, _)| {
                let detail = state.objects[*index].detail.as_ref()?;
                detail.pinned.iter().any(|p| p.key == *key).then_some(())?;
                state.slot_of(detail, pin.rva)
            });
            expected.extend(first.map(|slot| (pin.rva, slot.out, slot.off, slot.capacity)));
        }
        assert_eq!(vacated(&state, &objects, &plain), expected);
        found += expected.len();
    }
    assert!(found > 1000, "{found}");
}
