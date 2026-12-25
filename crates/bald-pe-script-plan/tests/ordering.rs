use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_pe_placements::Placements;
use bald_pe_section_plan::SectionPlan;
use bald_pe_write_plan::{OutSec, Placement};
use bald_pe_write_types::{InputSectionRef, OutputSectionId};

fn bytes(names: &[&[u8]]) -> Vec<u8> {
    let mut b = vec![0u8; 20 + 40 * names.len()];
    Le::put_at::<u16>(&mut b, 0, 0x8664u16);
    Le::put_at(&mut b, 2, names.len() as u16);
    for (i, name) in names.iter().enumerate() {
        let at = 20 + i * 40;
        b[at..at + name.len()].copy_from_slice(name);
        Le::put_at::<u32>(&mut b, at + 36, 0x40100040u32);
        Le::put_at(&mut b, at + 16, 1u32);
        let off = b.len() as u32;
        Le::put_at::<u32>(&mut b, at + 20, off);
        b.push(i as u8);
    }
    b
}
/// A plan with every section of objects of `counts` sections in `.out`.
fn one_section(counts: &[usize], reverse: bool) -> SectionPlan<'static> {
    let id = OutputSectionId::from_usize_unchecked(0);
    let mut order = Vec::new();
    for (oi, &count) in counts.iter().enumerate() {
        for si in 0..count {
            order.push((InputSectionRef::from_indices_unchecked(oi, si), id, 0));
        }
    }
    if reverse {
        order.reverse();
    }
    SectionPlan {
        script_outputs: Vec::new(),
        contribution_order: order,
        comdats: vec![],
        outsecs: vec![OutSec {
            number: None,
            name: b".out".to_vec(),
            chars: 0,
            align: 1,
            size: 0,
            rva: 0,
            file_off: 0,
            has_raw: false,
            initialized_size: None,
        }],
        externals: Default::default(),
        out_index: [(b".out".as_slice(), id)].into_iter().collect(),
        placements: (counts.iter())
            .map(|&count| vec![Placement { out: id, ..Default::default() }; count].into())
            .collect(),
        traditional_import: None,
        warnings: vec![],
        deferred_merges: vec![],
        guard_names: None,
    }
}
fn check(script: &str, archive: bool, reverse: bool) -> Vec<Placements> {
    let data = bytes(&[b".ta", b".tb"]);
    let mut objects = vec![CoffObject::parse("lib.a(a.o)", &data).unwrap(), CoffObject::parse("b.o", &data).unwrap()];
    if archive {
        objects[0].origin = objects[0].origin.with_archive_name_len(5);
    }
    let mut plan = one_section(&[2, 2], reverse);
    let script = bald_script::parse(script).unwrap();
    bald_test_support_par::par(|par| {
        bald_pe_script_plan::apply(par, &objects, script.sections.as_ref().unwrap(), &mut plan, 4096, 0x140000000)
    })
    .unwrap();
    plan.placements
}
#[test]
fn unsorted_patterns_interleave_in_section_order() {
    let p = check("SECTIONS { .out : { *(.tb .ta) } }", false, false);
    assert_eq!([p[0][0].off, p[0][1].off, p[1][0].off, p[1][1].off], [0, 1, 2, 3]);
}
#[test]
fn archive_members_and_exclusions_use_provenance() {
    for selector in ["lib.a:a.o(.ta .tb)", "*:a.o(.ta .tb)", "*(EXCLUDE_FILE(*b.o) .ta .tb)"] {
        let p = check(&format!("SECTIONS {{ .out : {{ {selector} }} }}"), true, true);
        assert_eq!([p[0][0].off, p[0][1].off], [0, 1]);
    }
}
#[test]
fn orphans_retain_placement_sequence_even_at_equal_offsets() {
    let p = check("SECTIONS { .out : { *(.absent) } }", false, true);
    assert_eq!([p[0][0].off, p[0][1].off, p[1][0].off, p[1][1].off], [3, 2, 1, 0]);
}

/// The statement that places each input is the first, in script order, to
/// name it, as by matching every statement with every input.
#[test]
fn each_input_goes_to_the_first_statement_that_names_it() {
    let mut state = 1u32;
    let mut random = |below: usize| {
        state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
        (state >> 16) as usize % below
    };
    let patterns = [".ta", ".tb", ".t*", ".u*", "*", "*b", ".u?", ".v[ab]", "EXCLUDE_FILE(*b.o) .t*", ".absent"];
    let files = ["*", "*", "*a.o", "*b.o"];
    let names: [&[u8]; 6] = [b".ta", b".tb", b".ua", b".ub", b".va", b".w"];
    for _ in 0..300 {
        let sections: Vec<_> = (0..1 + random(8)).map(|_| names[random(names.len())]).collect();
        let data = bytes(&sections);
        let objects = ["a.o", "b.o", "c.o"].map(|name| CoffObject::parse(name, &data).unwrap());
        let mut body = String::new();
        let mut discard = String::new();
        for i in 0..random(6) {
            body += &format!("{}({} {}) ", files[random(4)], patterns[random(10)], patterns[random(10)]);
            if i == 0 && random(3) == 0 {
                discard = format!("/DISCARD/ : {{ {}({}) }} ", files[random(4)], patterns[random(10)]);
            }
        }
        let script = bald_script::parse(&format!("SECTIONS {{ {discard}.out : {{ {body} }} }}")).unwrap();
        let script = script.sections.as_ref().unwrap();
        let mut statements = Vec::new();
        for command in script.commands() {
            match command {
                bald_script_sections::Command::Discard(specs) => statements.push((true, specs.iter().collect())),
                bald_script_sections::Command::Output(output) => {
                    let inputs = output.body.iter().filter_map(bald_script_sections::SecCommand::input);
                    statements.extend(inputs.map(|spec| (false, vec![spec])));
                }
                bald_script_sections::Command::Assign(_) | bald_script_sections::Command::Assert(..) => {}
            }
        }
        let mut expected = vec![vec![None; sections.len()]; 3];
        let mut end = 0;
        let mut place = |named: &dyn Fn(usize, usize) -> bool, discarded: bool| {
            for (oi, expected) in expected.iter_mut().enumerate() {
                for (si, expected) in expected.iter_mut().enumerate() {
                    if expected.is_none() && named(oi, si) {
                        *expected = Some(if discarded { u64::MAX } else { end });
                        end += u64::from(!discarded);
                    }
                }
            }
        };
        for (discarded, specs) in &statements {
            let named = |oi: usize, si: usize| {
                let object: &CoffObject<'_> = &objects[oi];
                let source = object.origin.source(&object.name);
                specs.iter().any(|spec: &&bald_script_sections::InputSpec| spec.matches(source, sections[si], 0))
            };
            place(&named, *discarded);
        }
        place(&|_, _| true, false);
        let mut plan = one_section(&[sections.len(); 3], false);
        bald_test_support_par::par(|par| {
            bald_pe_script_plan::apply(par, &objects, script, &mut plan, 4096, 0x140000000)
        })
        .unwrap();
        for (placed, expected) in plan.placements.iter().zip(&expected) {
            for (placed, expected) in placed.iter().zip(expected) {
                assert_eq!(if placed.dropped() { u64::MAX } else { placed.off }, expected.unwrap(), "{discard}{body}");
            }
        }
    }
}

/// Matching every statement with every input would be 400 million matches.
#[test]
fn thousands_of_statements_place_thousands_of_inputs() {
    const COUNT: usize = 20_000;
    let names: Vec<_> = (0..COUNT).map(|i| format!(".{i}").into_bytes()).collect();
    let data = bytes(&names.iter().map(Vec::as_slice).collect::<Vec<_>>());
    let objects = [CoffObject::parse("a.o", &data).unwrap()];
    let body: String = (0..COUNT).rev().map(|i| format!("*(.{i}) ")).collect();
    let script = bald_script::parse(&format!("SECTIONS {{ .out : {{ {body} }} }}")).unwrap();
    let mut plan = one_section(&[COUNT], false);
    bald_test_support_par::par(|par| {
        bald_pe_script_plan::apply(par, &objects, script.sections.as_ref().unwrap(), &mut plan, 4096, 0x140000000)
    })
    .unwrap();
    assert!((0..COUNT).all(|i| plan.placements[0][i].off == (COUNT - 1 - i) as u64));
}
