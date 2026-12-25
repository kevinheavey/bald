use bald_macho_incr_gone::Gone;
use bald_macho_incr_state::AtomState;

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
    assert_eq!(a.smallest((0, 5), fits), Some((1, 4)));
    assert_eq!(a.same((0, 7, 8), fits), Some((1, 3)));
    assert_eq!(a.smallest((0, 1), |_| true), None);
    b.mark_taken(1, 4);
    assert!(b.taken()[1][4]);
    assert_eq!(b.smallest((0, 1), fits), None);
}
