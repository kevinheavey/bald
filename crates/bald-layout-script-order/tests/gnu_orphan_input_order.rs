use bald_elf_types::{
    Arch, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_DYNSYM, SHT_GNU_HASH, SHT_NOBITS, SHT_NOTE, SHT_NULL, SHT_PROGBITS,
    SHT_RELA, SHT_STRTAB, SHT_X86_64_UNWIND,
};
use bald_layout_script_order::order_keys;
use bald_layout_script_types::OutSecs;
use bald_script_sections::{Command, OutputSection, Sections};

fn script(names: &[&str]) -> Sections {
    Sections::from_parsed(
        names
            .iter()
            .map(|name| Command::Output(Box::new(OutputSection { name: (*name).into(), ..Default::default() })))
            .collect(),
        vec![],
        vec![],
        vec![],
        vec![],
        vec![],
    )
}

#[test]
fn rebuilt_unwind_follows_original_input_order_and_type() {
    for (first, second, first_kind, second_kind, expected) in [
        (".eh_frame", ".foo", SHT_X86_64_UNWIND, SHT_PROGBITS, [".eh_frame", ".foo"]),
        (".foo", ".eh_frame", SHT_PROGBITS, SHT_X86_64_UNWIND, [".foo", ".eh_frame"]),
        (".eh_frame", ".rodata", SHT_X86_64_UNWIND, SHT_PROGBITS, [".eh_frame", ".rodata"]),
        (".note.x", ".foo", SHT_NOTE, SHT_PROGBITS, [".foo", ".note.x"]),
        (".note.x", ".eh_frame", SHT_NOTE, SHT_PROGBITS, [".eh_frame", ".note.x"]),
    ] {
        let sc = script(&[".text", ".bss"]);
        let mut out = OutSecs::default();
        let text = out.get_script_sec(b".text", SHF_ALLOC | SHF_EXECINSTR, SHT_PROGBITS, 0);
        let bss = out.get_script_sec(b".bss", SHF_ALLOC | SHF_WRITE, SHT_NOBITS, 1);
        // Rebuilt unwind is introduced after ordinary outputs.
        let mut inputs = Vec::new();
        for (name, kind) in [(first, first_kind), (second, second_kind)] {
            if name != ".eh_frame" {
                let id = out.get_sec(name.as_bytes(), SHF_ALLOC, kind);
                inputs.push((name, id));
            }
        }
        if first == ".eh_frame" || second == ".eh_frame" {
            let frame = out.get_sec(b".eh_frame", SHF_ALLOC, SHT_NULL);
            out.secs[frame].set_generated_alignment(8);
            inputs.push((".eh_frame", frame));
        }
        for (_, id) in &inputs {
            out.secs[*id].size = 1;
        }
        out.secs[text].size = 1;
        let first_id = inputs.iter().find(|(name, _)| *name == first).unwrap().1;
        let second_id = inputs.iter().find(|(name, _)| *name == second).unwrap().1;
        let types = [(first_id, first_kind), (second_id, second_kind)];
        let fed: Vec<_> =
            out.secs.iter().map(|section| section.size != 0 && section.name.as_ref() != b".eh_frame").collect();
        let keys = order_keys(Arch::X86_64, &sc, &out.secs, &fed, false, &types, &[]);
        let mut selected = [first_id, second_id];
        selected.sort_by_key(|id| keys[id.index()]);
        assert_eq!(selected.map(|id| std::str::from_utf8(&out.secs[id].name).unwrap()), expected);
        assert!(keys[text.index()] < keys[selected[0].index()]);
        assert!(keys[selected[1].index()] < keys[bss.index()]);
    }
}

#[test]
fn dynamic_tables_precede_input_orphans_for_every_output_kind() {
    for interp_size in [0, 3] {
        let sc = script(&[".interp", ".text", ".data"]);
        let mut out = OutSecs::default();
        let interp = out.get_script_sec(b".interp", SHF_ALLOC, SHT_PROGBITS, 0);
        out.secs[interp].size = interp_size;
        out.get_script_sec(b".text", SHF_ALLOC | SHF_EXECINSTR, SHT_PROGBITS, 1);
        out.get_script_sec(b".data", SHF_ALLOC | SHF_WRITE, SHT_PROGBITS, 2);
        // Non-PIE/shared sizing can create relocations before symbol tables.
        for (name, kind, flags) in [
            (".rela.dyn", SHT_RELA, SHF_ALLOC),
            (".plt", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR),
            (".dynsym", SHT_DYNSYM, SHF_ALLOC),
            (".dynstr", SHT_STRTAB, SHF_ALLOC),
            (".gnu.hash", SHT_GNU_HASH, SHF_ALLOC),
        ] {
            let id = out.get_sec(name.as_bytes(), flags, kind);
            out.secs[id].size = 8;
            out.secs[id].set_generated_alignment(8);
        }
        let keys = order_keys(
            Arch::X86_64,
            &sc,
            &out.secs,
            &[false, true, true, false, false, false, false, false],
            false,
            &[],
            &[],
        );
        let mut order: Vec<_> = out.secs.iter().enumerate().collect();
        order.sort_by_key(|(index, _)| keys[*index]);
        assert_eq!(
            order.iter().map(|(_, section)| std::str::from_utf8(&section.name).unwrap()).collect::<Vec<_>>(),
            [".interp", ".dynsym", ".dynstr", ".gnu.hash", ".text", ".plt", ".rela.dyn", ".data"]
        );
    }
}

#[test]
fn reversed_repeated_descriptions_keep_their_sections_across_an_empty_command() {
    use bald_layout_script_order::anchors;
    use bald_layout_script_order::events::{events, section_events};
    use bald_layout_script_state::Event;

    let script = script(&[".same", ".empty", ".same", ".debug"]);
    let mut out = OutSecs::default();
    // Discovery order deliberately disagrees with both the command numbers
    // and the later positions in the interleaved walk.
    let second = out.get_script_sec(b".same", SHF_ALLOC, SHT_PROGBITS, 2);
    let debug = out.get_script_sec(b".debug", 0, SHT_PROGBITS, 3);
    let first = out.get_script_sec(b".same", SHF_ALLOC, SHT_PROGBITS, 0);
    let orphan = out.get_sec(b".orphan", SHF_ALLOC, SHT_PROGBITS);
    let keys = order_keys(Arch::X86_64, &script, &out.secs, &[true; 4], false, &[], &[]);
    let mut by_output = anchors(&keys);
    assert!(keys[first.index()] < keys[second.index()]);
    assert_eq!([by_output[first.index()], by_output[second.index()], by_output[debug.index()]], [0, 2, 3]);

    // Anchor the orphan immediately after the empty command.
    by_output[orphan.index()] = 1;
    let order = [first, orphan, second, debug];
    let walk = events(Arch::X86_64, &script, false, &order, &out.secs, &by_output, &[]);
    assert_eq!(
        walk,
        [
            Event::Section { output: first, command: Some(0) },
            Event::Command(1),
            Event::Section { output: orphan, command: None },
            Event::Section { output: second, command: Some(2) },
            Event::Section { output: debug, command: Some(3) },
        ]
    );
    assert_eq!(section_events(&walk).collect::<Vec<_>>(), [(0, first), (2, orphan), (3, second), (4, debug)]);
}
