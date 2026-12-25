use bald_elf_types::{Arch, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_PROGBITS, SHT_RELA};
use bald_layout_script_types::OutSecs;

/// A script that lists only `.text` leaves each section of an object built
/// with -ffunction-sections an orphan, and each used to search the others.
#[test]
fn every_section_of_a_large_object_follows_its_class() {
    const EACH: usize = 60_000;
    let script = bald_script_parse::parse(
        "SECTIONS { .text : { *(.text) } .dynamic : { *(.dynamic) } .rela.plt : { *(.rela.plt) } }",
    )
    .unwrap()
    .sections
    .unwrap();
    let mut outputs = OutSecs::default();
    let text = outputs.get_script_sec(b".text", SHF_ALLOC | SHF_EXECINSTR, SHT_PROGBITS, 0);
    outputs.secs[text].size = 1;
    let mut types = Vec::new();
    for index in 0..EACH {
        for (name, flags, kind) in [
            (".text.f", SHF_ALLOC | SHF_EXECINSTR, SHT_PROGBITS),
            (".data.v", SHF_ALLOC | SHF_WRITE, SHT_PROGBITS),
            (".rela.data.v", SHF_ALLOC, SHT_RELA),
        ] {
            let section = outputs.add_unique(format!("{name}{index}").as_bytes(), flags, kind);
            outputs.secs[section].size = 8;
            types.push((section, kind));
        }
    }
    let positions = bald_layout_script_orphans::positions(
        &script,
        &outputs.secs,
        &vec![true; outputs.secs.len()],
        &[Some(text), None, None],
        None,
        &types,
        &[],
        Arch::X86_64,
    );
    let mut placed: Vec<_> = types.iter().map(|&(id, _)| (positions[id.index()].unwrap(), id)).collect();
    placed.sort_unstable();
    let mut expected: Vec<_> = types.iter().map(|&(id, _)| id).collect();
    // Each class is in input order: code, relocations and then data.
    expected.sort_by_key(|id| [0, 2, 1][(id.index() - 1) % 3]);
    let order: Vec<_> = placed.into_iter().map(|(_, id)| id).collect();
    assert!(order == expected);
}

/// Each orphan is looked up by name among the descriptions.
#[test]
fn many_orphans_beside_many_descriptions() {
    const COUNT: usize = 60_000;
    let body: String = (0..COUNT).map(|index| format!(".t{index} : {{ *(.t{index}) }}\n")).collect();
    let script = bald_script_parse::parse(&format!("SECTIONS {{ .data : {{ *(.data) }}\n{body} }}")).unwrap();
    let script = script.sections.unwrap();
    let mut outputs = OutSecs::default();
    let data = outputs.get_script_sec(b".data", SHF_ALLOC | SHF_WRITE, SHT_PROGBITS, 0);
    outputs.secs[data].size = 1;
    let mut types = Vec::new();
    for index in 0..COUNT {
        types.push((
            outputs.add_unique(format!("v{index}").as_bytes(), SHF_ALLOC | SHF_WRITE, SHT_PROGBITS),
            SHT_PROGBITS,
        ));
    }
    let mut sections = vec![None; COUNT + 1];
    sections[0] = Some(data);
    let fed = vec![true; outputs.secs.len()];
    let positions =
        bald_layout_script_orphans::positions(&script, &outputs.secs, &fed, &sections, None, &types, &[], Arch::X86_64);
    for (index, (id, _)) in types.iter().enumerate() {
        assert_eq!(positions[id.index()], Some((0, index as u32)));
    }
}
