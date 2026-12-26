use bald_macho_incr_gone::{AtomsAt, Gone};
use bald_macho_incr_state::{AtomState, IncrState, ObjectState, SectionState, StateView};
use rustc_hash::FxHashMap;

#[test]
fn claims_belong_to_their_atoms_and_share_one_bitmap() {
    let atom = |addr, slot| AtomState {
        key: 7,
        addr,
        size: 1,
        slot,
        out_sec: 0,
        section_attrs: 0,
        pinned: false,
        shared: false,
        end_label: false,
    };
    let rows = |offset| {
        vec![
            vec![atom(1, 8)],
            vec![
                AtomState { pinned: true, ..atom(2, 8) },
                AtomState { shared: true, ..atom(3, 8) },
                atom(offset, 12),
                atom(16, 18),
                atom(24, 8),
            ],
        ]
    };
    let (first, second) = (rows(8), rows(9));
    let (mut a, mut b) = (Gone::new(&first, 1), Gone::new(&second, 1));
    let fits = |addr: u64| addr.is_multiple_of(8);
    assert_eq!(a.same((0, 7, 9), fits), Some((1, 2)));
    assert_eq!(b.same((0, 7, 9), fits), Some((1, 3)));
    let mut none = FxHashMap::default();
    assert_eq!(a.smallest(&mut none, 0, (5, 7, 0)), Some((1, 4)));
    assert_eq!(a.same((0, 7, 8), fits), Some((1, 3)));
    assert_eq!(a.smallest(&mut none, 0, (1, 0, 0)), None);
    b.mark_taken(1, 4);
    assert!(b.taken()[1][4]);
    assert_eq!(b.smallest(&mut none, 0, (1, 7, 0)), None);
}

fn atom(addr: u64, slot: u64, out_sec: u32) -> AtomState {
    AtomState {
        key: addr,
        addr,
        size: slot,
        slot,
        out_sec,
        section_attrs: 0,
        pinned: false,
        shared: false,
        end_label: false,
    }
}

fn randoms() -> impl FnMut(u64) -> u64 {
    let mut state = 1u32;
    move |below| {
        state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
        u64::from(state >> 16) % below
    }
}

#[test]
fn claims_take_the_smallest_slot_that_fits() {
    let mut random = randoms();
    for _ in 0..2000 {
        let count = 1 + random(40);
        let old = [0, 1].map(|_| {
            (0..random(count)).map(|_| atom(4 * random(100), 4 * random(8), random(2) as u32)).collect::<Vec<_>>()
        });
        let mut gone = Gone::new(&old, 1);
        if !old[0].is_empty() {
            gone.mark_taken(0, random(old[0].len() as u64) as usize);
        }
        let mut own = gone.own_slots(0);
        for _ in 0..2 * count {
            if random(5) == 0 && !old[1].is_empty() {
                gone.mark_taken(1, random(old[1].len() as u64) as usize);
            }
            let (out, size) = (random(2) as u32, random(32));
            let mask = [0, 3, 7, 15][random(4) as usize];
            let offset = (4 * random(4)) & mask;
            let expected = [0, 1].into_iter().find_map(|object| {
                (old[object].iter().enumerate())
                    .filter(|&(index, atom)| {
                        !gone.taken()[object][index]
                            && atom.out_sec == out
                            && atom.slot >= size
                            && atom.addr & mask == offset
                    })
                    .map(|(index, atom)| (atom.slot, object, index))
                    .min()
                    .map(|(_, object, index)| (object, index))
            });
            assert_eq!(gone.smallest(&mut own, out, (size, mask, offset)), expected);
        }
    }
}

#[test]
fn many_claims_leave_the_other_slots_in_place() {
    // Minutes if each moves the rest or tries the ones that do not fit.
    const COUNT: usize = 400_000;
    let old = [(0..COUNT as u64).map(|at| atom(4 * at, 8, 0)).collect::<Vec<_>>()];
    let mut gone = Gone::new(&old, 1);
    let mut own = gone.own_slots(0);
    for mask in [15, 3] {
        for index in (0..COUNT).filter(|index| mask == 15 && index % 4 == 0 || mask == 3 && index % 4 != 0) {
            assert_eq!(gone.smallest(&mut own, 0, (8, mask, 0)), Some((0, index)));
        }
        assert_eq!(gone.smallest(&mut own, 0, (8, mask, 0)), None);
    }
}

#[test]
fn atoms_are_found_as_a_scan_finds_them() {
    let mut random = randoms();
    bald_test_support_par::par(|par| {
        for round in 0..60 {
            let state = |atoms| IncrState {
                optional_dylibs: Vec::new(),
                left_out_dylibs: Vec::new(),
                uuid: [0; 16],
                strings_used: 0,
                object_bytes: 0,
                has_weak_exports: false,
                has_weak_dylib_exports: false,
                has_weak_rust_dylib_exports: false,
                sections: ["__a", "__b"]
                    .map(|name| SectionState {
                        segname: "__TEXT".into(),
                        sectname: name.into(),
                        flags: 0,
                        align_pow2: 0,
                        addr: 0,
                        offset: 0,
                        size: 1 << 20,
                        cursor: 1 << 20,
                    })
                    .into(),
                globals: Vec::new(),
                imports: Vec::new(),
                local_symbol_slots: Default::default(),
                local_got: Vec::new(),
                objects: vec![ObjectState {
                    commons: 0,
                    name: "a.o".into(),
                    dead_refs: Vec::new(),
                    weak_refs: Vec::new(),
                    selector_refs: Default::default(),
                    refs: Vec::new(),
                    weak_copies: Vec::new(),
                    tentative: Vec::new(),
                    atoms,
                }],
            };
            // Apart in one half of the rounds, else overlapping.
            let mut atoms: Vec<AtomState> = (0..20)
                .map(|at| {
                    let addr = if round % 2 == 0 { 16 * at } else { random(300) };
                    atom(addr, random(17), random(2) as u32)
                })
                .collect();
            atoms.rotate_left(random(20) as usize);
            atoms.push(atoms[3]);
            let bytes = state(atoms.clone()).encode(par);
            let view = StateView::parse(par, &bytes).unwrap();
            let mut found = AtomsAt::new(&view);
            for addr in 0..330 {
                let expected = atoms.iter().find(|atom| atom.addr <= addr && addr < atom.addr + atom.slot);
                let expected = expected.map(|atom| (atom.addr, atom.addr + atom.slot, atom.out_sec));
                assert_eq!(found.find(0, addr), expected);
            }
        }
    });
}
