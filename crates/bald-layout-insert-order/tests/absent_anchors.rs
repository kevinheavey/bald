use bald_layout_insert_order::effective_anchor;
use bald_script_decls::Insert;
use bald_script_sections::{Command, OutputSection, Sections};
use std::ops::Range;

fn output(name: String) -> Command {
    Command::Output(Box::new(OutputSection { name: name.into(), ..Default::default() }))
}

/// One step for each anchor without a section.
fn walk<'a>(sc: &'a Sections, own: &Range<usize>, start: (&'a [u8], bool), present: &[bool]) -> (&'a [u8], bool) {
    let (mut anchor, mut after) = start;
    let name = |index: usize| sc.commands()[index].output().unwrap().name.as_bytes();
    for _ in sc.insert_groups() {
        let Some(command) = (0..sc.commands().len()).find(|&index| name(index) == anchor) else { break };
        let group = sc.insert_groups().find(|(_, range)| range.contains(&command));
        let Some((insert, range)) = group.filter(|(_, range)| !present[command] && range != own) else { break };
        if let Some(before) = (range.start..command).rev().find(|&index| present[index]) {
            return (name(before), true);
        }
        if let Some(after) = (command..range.end).find(|&index| present[index]) {
            return (name(after), false);
        }
        (anchor, after) = (insert.anchor_bytes(), insert.after());
    }
    (anchor, after)
}

#[test]
fn shared_ends_are_those_of_a_walk() {
    let mut seed = 1u32;
    let mut random = |limit: usize| {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (seed >> 16) as usize % limit
    };
    let mut moved = 0;
    for _ in 0..5_000 {
        let count = 2 + random(14);
        let names = 1 + random(count + 4);
        let mut inserts = Vec::new();
        let mut at = 0;
        while at < count {
            let end = count.min(at + 1 + random(3));
            let anchor = if random(6) == 0 { ".text".into() } else { format!(".s{}", random(names)) };
            inserts.push(Insert::relative(at..end, random(2) == 0, anchor.into()).unwrap());
            at = end;
        }
        let commands = (0..count).map(|_| output(format!(".s{}", random(names)))).collect();
        let sc = Sections::from_parsed(commands, vec![], inserts, vec![], vec![], vec![]);
        let present: Vec<_> = (0..count).map(|_| random(4) == 0).collect();
        let mut ends = Default::default();
        for (insert, own) in sc.insert_groups() {
            let start = (insert.anchor_bytes(), insert.after());
            let expected = walk(&sc, &own, start, &present);
            assert_eq!(effective_anchor(&sc, &own, start.0, start.1, |ci| present[ci], &mut ends), expected);
            moved += usize::from(expected != start);
        }
    }
    assert!(moved > 5_000);
}

#[test]
fn a_long_chain_of_absent_anchors() {
    const COUNT: usize = 50_000;
    let anchor = |index: usize| if index == 0 { ".text".into() } else { format!(".s{}", index - 1) };
    let insert = |index: usize| Insert::relative(index..index + 1, true, anchor(index).into()).unwrap();
    let commands = (0..COUNT).map(|index| output(format!(".s{index}"))).collect();
    let inserts = (0..COUNT).map(insert).collect();
    let sc = Sections::from_parsed(commands, vec![], inserts, vec![], vec![], vec![]);
    let mut ends = Default::default();
    for (insert, own) in sc.insert_groups() {
        let end = effective_anchor(&sc, &own, insert.anchor_bytes(), true, |_| false, &mut ends);
        assert_eq!(end, (b".text".as_slice(), true));
    }
}
