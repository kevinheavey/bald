use bald_elf_types::{SHF_ALLOC, SHF_WRITE, SHT_PROGBITS};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement_rules::{LldSegments, Paging, SegmentRules};
use bald_layout_script_regions::orphan_in;
use bald_layout_script_state::{PassInputs, ScriptLayoutInputs};
use bald_script_expr::{Assign, Expr};
use bald_script_sections::{Command, SecCommand, Sections};
use bald_script_symbol_types::snapshots::Region;

/// The region of the last description before `anchor` that can give one.
fn before_anchor(script: &Sections, outputs: &[OutputSection], anchor: i64) -> Option<usize> {
    let live = |command: usize, output: &bald_script_sections::OutputSection| {
        !script.lld
            || output.body.iter().any(|item| !matches!(item, SecCommand::Input(_)))
            || outputs.iter().any(|o| o.script_index() == Some(command) && (o.size != 0 || o.inputs.any()))
    };
    let region = |output: &bald_script_sections::OutputSection| {
        ["rom", "ram"].iter().position(|name| output.region.as_deref() == Some(name.as_bytes()))
    };
    let mut described = script.commands().iter().enumerate().filter_map(|(index, c)| Some((index, c.output()?)));
    if anchor < 0 {
        let first = described.next().filter(|(_, o)| !script.lld && o.name.as_bytes().starts_with(b".note"));
        return region(first?.1);
    }
    let usable = |&(index, output): &(usize, _)| {
        let output: &bald_script_sections::OutputSection = output;
        index as i64 <= anchor && !(script.lld && output.overwrite_orphan) && live(index, output)
    };
    region(described.filter(usable).last()?.1)
}

fn with_inputs(
    script: &Sections,
    outputs: &[OutputSection],
    (order, anchors): (&[OutputSectionId], &[i64]),
    run: impl FnOnce(&PassInputs<'_>),
) {
    let by_command = bald_layout_script_empty::headers::by_command(outputs);
    let lld = script.lld;
    let inputs = PassInputs {
        index: Default::default(),
        reserved_loads: 0,
        empty_retention: Default::default(),
        layout: ScriptLayoutInputs {
            by_command: &by_command,
            early_defined: None,
            sections: script,
            order,
            script_dots: &[],
            object_symbols: &Default::default(),
            provided_symbols: &Default::default(),
            base: 0,
            page: 4096,
            segments: SegmentRules {
                separate_code: false,
                lld: LldSegments::when(lld, false, None),
                paging: Paging::Demand,
            },
            headerless: false,
            load_headers: true,
            always_made: &[],
        },
        plans: &[],
        anchors,
        dots: &Default::default(),
        previous_sections: &Default::default(),
        previous_relro_len: None,
        previous_symbols: None,
        headers_size: 64,
        assign_addresses: true,
        relocatable: false,
        lld,
        injected_tails: &[],
        linker_made: &[],
        check_sections: true,
    };
    run(&inputs);
}

#[test]
fn orphans_continue_the_region_a_walk_over_the_script_finds() {
    let mut seed = 1u32;
    let mut random = |limit: usize| {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (seed >> 16) as usize % limit
    };
    let regions = ["rom", "ram"].map(|name| Region { name: name.into(), origin: 0, length: 1, cursor: 0 });
    let assign = |name: &str| Assign {
        wrapped_name: None,
        id: bald_script_expr::AssignId::from_u32(0),
        name: name.into(),
        expr: Expr::Num(1),
        provide: false,
        overlay_boundary: false,
        hidden: false,
    };
    let mut found = 0;
    for _ in 0..3_000 {
        let mut commands = Vec::new();
        let mut outputs = Vec::new();
        for index in 0..1 + random(10) {
            if random(3) == 0 {
                commands.push(Command::Assign(assign("top")));
                continue;
            }
            let mut description = bald_script_sections::OutputSection {
                name: if random(4) == 0 { ".note.x" } else { ".x" }.into(),
                region: [None, Some("rom".into()), Some("ram".into())][random(3)].clone(),
                overwrite_orphan: random(12) == 0 && index != 0,
                ..Default::default()
            };
            if random(4) == 0 {
                description.body.push(SecCommand::Assign(assign("inside")));
            }
            commands.push(Command::Output(Box::new(description)));
            if random(2) == 0 {
                let mut output = bald_test_support_output_section::section(b".x", SHF_ALLOC, SHT_PROGBITS, 0, 1, 0);
                output.size = random(2) as u64;
                output.inputs =
                    [bald_output_section_bits::HostedInputs::NONE, bald_output_section_bits::HostedInputs::ORDINARY]
                        [random(2)];
                output.set_script_index(index);
                outputs.push(output);
            }
        }
        let mut script = Sections::from_parsed(commands, vec![], vec![], vec![], vec![], vec![]);
        script.lld = random(2) == 0;
        let first = outputs.len();
        let mut anchors = vec![-1; first];
        for _ in 0..6 {
            outputs.push(bald_test_support_output_section::section(
                b"orphan",
                SHF_ALLOC | SHF_WRITE,
                SHT_PROGBITS,
                1,
                1,
                0,
            ));
            anchors.push(random(script.commands().len() + 1) as i64 - 1);
        }
        // Only the orphans, so that no OVERWRITE_SECTIONS output comes before one.
        let order: Vec<_> = (first..outputs.len()).map(OutputSectionId::from_usize_unchecked).collect();
        with_inputs(&script, &outputs, (&order, &anchors), |inputs| {
            for (section, &anchor) in anchors.iter().enumerate().skip(first) {
                let expected = before_anchor(&script, &outputs, anchor);
                assert_eq!(orphan_in(inputs, (&regions, &outputs), (section, None, None)).unwrap(), expected);
                found += usize::from(expected.is_some());
            }
        });
    }
    assert!(found > 3_000);
}

/// ld.lld passes the region of a description on through the OVERWRITE_SECTIONS outputs behind it.
#[test]
fn overwritten_outputs_of_an_insert_script_hand_a_region_on() {
    const COUNT: usize = 50_000;
    let description = |index: usize| bald_script_sections::OutputSection {
        name: ".x".into(),
        region: [Some("ram".into()), None][usize::from(index % (COUNT / 4) != 1)].clone(),
        overwrite_orphan: !index.is_multiple_of(COUNT / 2),
        ..Default::default()
    };
    let commands = (0..COUNT).map(|index| Command::Output(Box::new(description(index)))).collect();
    let insert = bald_script_decls::Insert::relative(0..1, true, ".text".into()).unwrap();
    let mut script = Sections::from_parsed(commands, vec![], vec![insert], vec![], vec![], vec![]);
    script.lld = true;
    let output = |index: usize| {
        let mut output = bald_test_support_output_section::section(b".x", SHF_ALLOC, SHT_PROGBITS, 0, 1, 0);
        output.set_script_index(index);
        output
    };
    let outputs: Vec<_> = (0..COUNT).map(output).collect();
    let order: Vec<_> = (0..COUNT).map(OutputSectionId::from_usize_unchecked).collect();
    let regions = [Region { name: "ram".into(), origin: 0, length: 1, cursor: 0 }];
    with_inputs(&script, &outputs, (&order, &[]), |inputs| {
        let mut hint = None;
        for section in 0..COUNT {
            assert_eq!(orphan_in(inputs, (&regions, &outputs), (section, None, None)).unwrap(), hint);
            match section {
                section if section % (COUNT / 4) == 1 => hint = Some(0),
                section if section.is_multiple_of(COUNT / 2) => hint = None,
                _ => {}
            }
        }
    });
}
