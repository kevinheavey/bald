use bald_script_decls::Insert;
use bald_script_inserts::{group_from, groups_at};
use bald_script_sections::{Command, Sections};

#[test]
fn a_search_finds_the_groups_that_a_scan_does() {
    let mut seed = 1u32;
    let mut random = |limit: usize| {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (seed >> 16) as usize % limit
    };
    let (mut held, mut searched) = (0, 0);
    for _ in 0..2_000 {
        let count = 1 + random(30);
        let mut inserts = Vec::new();
        let mut at = 0;
        for _ in 0..1 + random(20) {
            // Some leave commands out, move none or, seldom, share some.
            let start = (at + random(3) / 2).saturating_sub(usize::from(random(60) == 0));
            at = start + random(4);
            inserts.push(Insert::relative(start..at, true, ".text".into()).unwrap());
        }
        searched += usize::from(inserts.len() > 8);
        let command = |_| Command::Output(Box::default());
        let script = Sections::from_parsed((0..count).map(command).collect(), vec![], inserts, vec![], vec![], vec![]);
        for command in 0..count {
            let groups = || script.insert_groups().enumerate();
            let expected: Vec<_> = groups()
                .filter(|(_, (_, range))| range.contains(&command))
                .map(|(at, (_, range))| (at, range))
                .collect();
            held += expected.len();
            assert_eq!(groups_at(&script, command).map(|(at, _, range)| (at, range)).collect::<Vec<_>>(), expected);
            let first = groups().map(|(_, group)| group).find(|(_, range)| range.start == command);
            let found = group_from(&script, command);
            assert_eq!(found.as_ref().map(|(_, range)| range), first.as_ref().map(|(_, range)| range));
            assert!(found.is_none_or(|(insert, _)| std::ptr::eq(insert, first.unwrap().0)));
        }
    }
    assert!(held > 10_000 && searched > 500);
}
