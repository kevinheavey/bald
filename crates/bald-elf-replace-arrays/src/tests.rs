use super::{Changes, Relaid, Stay, gone, merge, now, placed, priorities};
use bald_elf_replace_state_words::{Array, Contribution};

const START: u64 = 0x1000;

fn part(origin: u64, size: u64, place: Option<u64>) -> Contribution {
    Contribution { origin: Some(origin), size, place }
}

/// An entry with a priority, then objects 10, 20 (two entries) and 30.
fn array() -> Vec<Contribution> {
    vec![part(0, 8, None), part(8, 8, Some(10)), part(16, 16, Some(20)), part(32, 8, Some(30))]
}

fn merged(changes: Changes, place: u64) -> Result<Relaid, String> {
    merge(0, (START, 40), array(), changes, &|_| Ok(place))
}

fn come(sections: &[(usize, u64)]) -> Changes {
    Changes { come: sections.iter().map(|&(i, size)| ((0, i), size)).collect(), ..Changes::default() }
}

#[test]
fn a_first_entry_goes_where_its_object_is_in_the_link() {
    for (place, at) in [(15, 16), (25, 32), (35, 40)] {
        let relaid = [merged(come(&[(7, 8)]), place).unwrap()];
        assert_eq!(relaid[0].size, 48);
        assert_eq!(placed(&relaid, 0, 7), Some(START + at));
        assert_eq!(placed(&relaid, 1, 7), None);
        for old in (0..40).step_by(8) {
            let new = if old < at { old } else { old + 8 };
            assert_eq!(now(&relaid, START + old), START + new);
            assert_eq!(gone(&relaid, START + old), old != new);
        }
        // What is outside the array stays.
        assert_eq!((now(&relaid, START + 40), gone(&relaid, START + 40)), (START + 40, false));
        assert_eq!((now(&relaid, START - 8), gone(&relaid, START - 8)), (START - 8, false));
    }
}

#[test]
fn several_entries_follow_their_sections_order() {
    let relaid = [merged(come(&[(9, 8), (4, 16)]), 15).unwrap()];
    assert_eq!((placed(&relaid, 0, 4), placed(&relaid, 0, 9)), (Some(START + 16), Some(START + 32)));
    assert_eq!(now(&relaid, START + 24), START + 48);
}

#[test]
fn a_last_entry_leaves_and_comes_back() {
    let had = Changes { had: vec![(START + 16, 16)], ..Changes::default() };
    let relaid = merged(had, 20).unwrap();
    assert_eq!((relaid.size, now(std::slice::from_ref(&relaid), START + 32)), (24, START + 16));
    assert!(gone(std::slice::from_ref(&relaid), START + 16));
    let again = merge(0, (START, 24), relaid.contributions, come(&[(3, 16)]), &|_| Ok(20)).unwrap();
    assert_eq!(placed(std::slice::from_ref(&again), 0, 3), Some(START + 16));
    let sizes = |parts: &[Contribution]| parts.iter().map(|part| (part.size, part.place)).collect::<Vec<_>>();
    assert_eq!(sizes(&again.contributions), sizes(&array()));
}

#[test]
fn an_entry_that_loses_its_priority_goes_with_the_rest() {
    // One that keeps it stays before the others, also when one is added.
    let stay = vec![Stay { at: START, owner: (0, 3) }];
    let changes = Changes { stay, had: vec![(START, 8)], ..come(&[(5, 8)]) };
    let relaid = [merged(changes, 25).unwrap()];
    assert_eq!((placed(&relaid, 0, 3), placed(&relaid, 0, 5)), (Some(START), Some(START + 32)));
    let changes = Changes { had: vec![(START, 8)], ..come(&[(3, 8)]) };
    assert_eq!(placed(&[merged(changes, 25).unwrap()], 0, 3), Some(START + 24));
}

#[test]
fn priorities_follow_the_entries_that_have_them() {
    let area = bald_elf_replace_spans::cursor::Area::new(START, 0x500, 24, 64).unwrap();
    let noted = [(0, START, 1), (0, START + 8, 2), (0, 0x9000, 3)];
    assert_eq!(priorities(None, &noted), [(START, 1), (START + 8, 2), (0x9000, 3)]);
    let array = Array { area, origin_size: 24, contributions: None };
    assert_eq!(priorities(Some(&[array, Array::default()]), &noted), priorities(None, &noted));
    let contributions = Some(vec![part(8, 8, None), part(16, 8, Some(4))]);
    let array = Array { area, origin_size: 24, contributions };
    assert_eq!(priorities(Some(&[Array::default(), array]), &noted), [(START, 2), (0x9000, 3)]);
}

#[test]
fn what_the_records_do_not_prove_is_refused() {
    assert!(merged(Changes { prioritized: true, ..come(&[(1, 8)]) }, 15).is_err());
    // Before all the others, where the one with a priority may not have one.
    assert!(merged(come(&[(1, 8)]), 5).is_err());
    let plain = array().split_off(1);
    assert_eq!(placed(&[merge(0, (START, 32), plain, come(&[(1, 8)]), &|_| Ok(5)).unwrap()], 0, 1), Some(START));
    // Another size than the image's, or no whole address.
    assert!(merge(0, (START, 48), array(), Changes::default(), &|_| Ok(1)).is_err());
    assert!(merged(come(&[(1, 4)]), 15).is_err());
    // One that is not where an entry was, and one that is not all of it.
    assert!(merged(Changes { had: vec![(START + 24, 8)], ..Changes::default() }, 15).is_err());
    // An object the array has other entries of.
    assert!(merged(come(&[(1, 8)]), 20).is_err());
    // An array another rule ordered.
    let mut swapped = array();
    swapped.swap(1, 3);
    assert!(merge(0, (START, 40), swapped, Changes::default(), &|_| Ok(1)).is_err());
    assert!(merge(0, (START, 40), array(), come(&[(1, 8)]), &|_| Err("unknown".into())).is_err());
}
