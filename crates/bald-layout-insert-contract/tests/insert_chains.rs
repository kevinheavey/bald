use bald_elf_types::Arch;
use bald_layout_insert_contract::{inserted_position, target_order};
use bald_script_decls::Insert;
use bald_script_sections::{Command, OutputSection, Sections};

fn script(names: Vec<String>, anchors: impl Iterator<Item = (String, bool)>) -> Sections {
    let inserts =
        anchors.enumerate().map(|(at, (anchor, after))| Insert::relative(at..at + 1, after, anchor.into()).unwrap());
    let inserts = inserts.collect();
    let output = |name: String| Command::Output(Box::new(OutputSection { name: name.into(), ..Default::default() }));
    Sections::from_parsed(names.into_iter().map(output).collect(), vec![], inserts, vec![], vec![], vec![])
}

fn walk(sc: &Sections, mut command: usize) -> Option<(u16, bool)> {
    for _ in sc.insert_groups() {
        let (insert, _) = sc.insert_groups().find(|(_, range)| range.contains(&command))?;
        let anchor = insert.anchor_bytes();
        let named = |index: usize| sc.commands()[index].output().is_some_and(|o| o.name.as_bytes() == anchor);
        match (0..sc.commands().len()).find(|&index| index != command && named(index)) {
            Some(other) => command = other,
            None => return Some((target_order(Arch::X86_64, Some(false), anchor, 0, 0), insert.after())),
        }
    }
    None
}

#[test]
fn nested_anchors_end_where_a_walk_does() {
    let mut seed = 1u32;
    let mut random = |limit: usize| {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (seed >> 16) as usize % limit
    };
    let mut ended = 0;
    for _ in 0..5_000 {
        // Some names repeat, and the last commands may be in no group.
        let count = 6 + random(12);
        let names: Vec<_> = (0..count).map(|_| format!(".s{}", random(count))).collect();
        let anchors: Vec<_> = (0..count - random(2))
            .map(|_| match random(count + 3) {
                0 => (String::from(".data"), random(2) == 0),
                1 => (String::from(".text"), random(2) == 0),
                index => (format!(".s{index}"), random(2) == 0),
            })
            .collect();
        let sc = script(names, anchors.into_iter());
        for command in 0..count {
            let expected = walk(&sc, command);
            ended += usize::from(expected.is_some());
            assert_eq!(inserted_position(&sc, Arch::X86_64, command, |_| None), expected);
        }
    }
    assert!(ended > 10_000);
}

#[test]
fn a_long_chain_of_anchors() {
    const LAST: usize = 20_000;
    let names = (0..=LAST).map(|index| format!(".s{index}")).collect();
    let anchor = |index: usize| if index == 0 { ".data".into() } else { format!(".s{}", index - 1) };
    let sc = script(names, (0..=LAST).map(|index| (anchor(index), true)));
    let expected = Some((target_order(Arch::X86_64, Some(false), b".data", 0, 0), true));
    for command in 0..=LAST {
        assert_eq!(inserted_position(&sc, Arch::X86_64, command, |_| None), expected);
    }
}

/// The anchor of one INSERT statement with many outputs is sought once.
#[test]
fn many_outputs_of_one_statement() {
    const COUNT: usize = 100_000;
    let output = |index: usize| {
        Command::Output(Box::new(OutputSection { name: format!(".s{index}").into(), ..Default::default() }))
    };
    let inserts = vec![Insert::relative(0..COUNT, true, ".text".into()).unwrap()];
    let sc = Sections::from_parsed((0..COUNT).map(output).collect(), vec![], inserts, vec![], vec![], vec![]);
    let expected = Some((target_order(Arch::X86_64, Some(false), b".text", 0, 0), true));
    for command in 0..COUNT {
        assert_eq!(inserted_position(&sc, Arch::X86_64, command, |_| None), expected);
    }
}
