use bald_elf_types::{Arch, SHF_ALLOC, SHF_WRITE, SHT_NOBITS, SHT_PROGBITS};
use bald_layout_insert_contract::bounds;
use bald_layout_script_order::insert_order;
use bald_layout_script_types::OutSecs;
use bald_script_decls::Insert;
use bald_script_sections::{Command, OutputSection, Sections};

fn script(anchor: &str, after: bool, lld: bool) -> Sections {
    let mut script = Sections::from_parsed(
        vec![Command::Output(Box::new(OutputSection { name: ".mytab".into(), ..Default::default() }))],
        vec![],
        vec![Insert::relative(0..1, after, anchor.into()).unwrap()],
        vec![],
        vec![],
        vec![],
    );
    script.lld = lld;
    script
}

#[test]
fn gnu_after_data_keeps_orphans_before_insert_and_default_bounds() {
    for count in [0, 1, 2, 64] {
        let script = script(".data", true, false);
        let mut outputs = OutSecs::default();
        let data = outputs.get_sec(b".data", SHF_ALLOC | SHF_WRITE, SHT_PROGBITS);
        let mut order = vec![data];
        for index in 0..count {
            order.push(outputs.get_sec(format!("hooks{index}").as_bytes(), SHF_ALLOC | SHF_WRITE, SHT_PROGBITS));
        }
        let tab = outputs.get_script_sec(b".mytab", SHF_ALLOC | SHF_WRITE, SHT_PROGBITS, 0);
        let bss = outputs.get_sec(b".bss", SHF_ALLOC | SHF_WRITE, SHT_NOBITS);
        order.extend([bss, tab]);
        insert_order(&script, (Arch::X86_64, true), &outputs.secs, &mut order).unwrap();
        let mut expected = vec![".data".to_owned()];
        expected.extend((0..count).map(|index| format!("hooks{index}")));
        expected.extend([".mytab".to_owned(), ".bss".to_owned()]);
        assert_eq!(
            order.iter().map(|&id| String::from_utf8_lossy(&outputs.secs[id].name)).collect::<Vec<_>>(),
            expected
        );
        for (index, &id) in order.iter().enumerate() {
            outputs.secs[id].addr = 0x1000 + index as u64 * 8;
            outputs.secs[id].size = 8;
        }
        let bounds =
            bounds::evaluate(Some(&script), &outputs.secs, &order, Arch::X86_64, (0x1000, 1, false, 1)).unwrap();
        let expected_start = 0x1000 + (count + 2) * 8;
        assert_eq!(bounds.file, expected_start);
        assert_eq!(bounds.bss, expected_start);
        assert_eq!(bounds.owner(b"_edata"), Some(tab));
        assert_eq!(bounds.image, expected_start + 8);
    }
}

#[test]
fn insert_does_not_cross_other_statements_or_change_lld_and_before() {
    for (anchor, after, lld, expected) in [
        (".data", true, false, [".data", "hooks", ".mytab", ".data1", ".bss"]),
        (".data", false, false, [".mytab", ".data", "hooks", ".data1", ".bss"]),
        (".data", true, true, [".data", ".mytab", "hooks", ".data1", ".bss"]),
        (".data1", true, false, [".data", "hooks", ".data1", ".mytab", ".bss"]),
        (".bss", false, false, [".data", "hooks", ".data1", ".mytab", ".bss"]),
    ] {
        let script = script(anchor, after, lld);
        let mut outputs = OutSecs::default();
        let mut order = Vec::new();
        for name in [b".data".as_slice(), b"hooks", b".data1"] {
            order.push(outputs.get_sec(name, SHF_ALLOC | SHF_WRITE, SHT_PROGBITS));
        }
        let tab = outputs.get_script_sec(b".mytab", SHF_ALLOC | SHF_WRITE, SHT_PROGBITS, 0);
        order.extend([outputs.get_sec(b".bss", SHF_ALLOC | SHF_WRITE, SHT_NOBITS), tab]);
        insert_order(&script, (Arch::X86_64, true), &outputs.secs, &mut order).unwrap();
        assert_eq!(
            order.iter().map(|&id| String::from_utf8_lossy(&outputs.secs[id].name)).collect::<Vec<_>>(),
            expected
        );
    }
}

#[test]
fn canonical_anchor_owned_by_another_insert_keeps_gnu_orphans() {
    for (after, lld, expected) in [
        (true, false, [".text", ".data", "hooks", ".mytab", ".bss"]),
        (true, true, [".text", ".data", ".mytab", "hooks", ".bss"]),
        (false, false, [".text", ".mytab", ".data", "hooks", ".bss"]),
        (false, true, [".text", ".mytab", ".data", "hooks", ".bss"]),
    ] {
        let mut script = Sections::from_parsed(
            [".data", ".mytab"]
                .map(|name| Command::Output(Box::new(OutputSection { name: name.into(), ..Default::default() })))
                .into(),
            vec![],
            vec![
                Insert::relative(0..1, true, ".text".into()).unwrap(),
                Insert::relative(1..2, after, ".data".into()).unwrap(),
            ],
            vec![],
            vec![],
            vec![],
        );
        script.lld = lld;
        let mut outputs = OutSecs::default();
        let text = outputs.get_sec(b".text", SHF_ALLOC | bald_elf_types::SHF_EXECINSTR, SHT_PROGBITS);
        let data = outputs.get_script_sec(b".data", SHF_ALLOC | SHF_WRITE, SHT_PROGBITS, 0);
        let hook = outputs.get_sec(b"hooks", SHF_ALLOC | SHF_WRITE, SHT_PROGBITS);
        let tab = outputs.get_script_sec(b".mytab", SHF_ALLOC | SHF_WRITE, SHT_PROGBITS, 1);
        let bss = outputs.get_sec(b".bss", SHF_ALLOC | SHF_WRITE, SHT_NOBITS);
        let mut order = vec![text, hook, bss, data, tab];
        insert_order(&script, (Arch::X86_64, true), &outputs.secs, &mut order).unwrap();
        assert_eq!(
            order.iter().map(|&id| String::from_utf8_lossy(&outputs.secs[id].name)).collect::<Vec<_>>(),
            expected
        );
    }
}

/// Without a .data each statement looks for the last section that the script does not own.
#[test]
fn many_statements_without_their_anchor_follow_the_last_unowned_section() {
    const COUNT: usize = 3_000;
    let output = |index: usize| {
        Command::Output(Box::new(OutputSection { name: format!(".o{index}").into(), ..Default::default() }))
    };
    let insert = |index: usize| Insert::relative(index..index + 1, true, ".data".into()).unwrap();
    let commands = (0..COUNT).map(output).collect();
    let script = Sections::from_parsed(commands, vec![], (0..COUNT).map(insert).collect(), vec![], vec![], vec![]);
    let mut outputs = OutSecs::default();
    let mut owned: Vec<_> = (0..COUNT)
        .map(|index| {
            let name = format!(".o{index}");
            outputs.get_script_sec(name.as_bytes(), SHF_ALLOC | SHF_WRITE, SHT_PROGBITS, index)
        })
        .collect();
    let text = outputs.get_sec(b".text", SHF_ALLOC, SHT_PROGBITS);
    let mut order = owned.clone();
    order.push(text);
    insert_order(&script, (Arch::X86_64, true), &outputs.secs, &mut order).unwrap();
    // A later statement goes nearer to the anchor.
    owned.reverse();
    let expected: Vec<_> = [text].into_iter().chain(owned).collect();
    assert!(order == expected);
}

/// Each statement goes behind the section of the one before it.
#[test]
fn a_long_chain_of_statements() {
    const COUNT: usize = 30_000;
    let output = |index: usize| {
        Command::Output(Box::new(OutputSection { name: format!(".o{index}").into(), ..Default::default() }))
    };
    let anchor = |index: usize| if index == 0 { ".text".into() } else { format!(".o{}", index - 1) };
    let insert = |index: usize| Insert::relative(index..index + 1, true, anchor(index).into()).unwrap();
    for lld in [false, true] {
        let commands = (0..COUNT).map(output).collect();
        let inserts = (0..COUNT).map(insert).collect();
        let mut script = Sections::from_parsed(commands, vec![], inserts, vec![], vec![], vec![]);
        script.lld = lld;
        let mut outputs = OutSecs::default();
        let mut order = vec![outputs.get_sec(b".text", SHF_ALLOC, SHT_PROGBITS)];
        // Every fourth description has no section.
        order.extend((0..COUNT).filter(|index| index % 4 != 2).map(|index| {
            let name = format!(".o{index}");
            outputs.get_script_sec(name.as_bytes(), SHF_ALLOC | SHF_WRITE, SHT_PROGBITS, index)
        }));
        order.push(outputs.get_sec(b".bss", SHF_ALLOC | SHF_WRITE, SHT_NOBITS));
        let expected = order.clone();
        order[1..].reverse();
        insert_order(&script, (Arch::X86_64, true), &outputs.secs, &mut order).unwrap();
        assert!(order == expected);
        let events =
            bald_layout_script_order::events::events(Arch::X86_64, &script, false, &order, &outputs.secs, &[], &[]);
        let sections = bald_layout_script_order::events::section_events(&events).map(|(_, output)| output);
        assert!(sections.eq(expected));
    }
}
