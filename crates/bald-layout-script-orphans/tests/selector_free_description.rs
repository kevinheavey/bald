use bald_elf_types::{Arch, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_DYNAMIC, SHT_DYNSYM, SHT_PROGBITS};
use bald_layout_script_types::OutSecs;

#[test]
fn selector_free_ordinary_descriptions_do_not_end_the_final_orphan_gap() {
    for memory in [false, true] {
        for body in ["mark = .; BYTE(1);", "mark = .;"] {
            check(memory, ".data", body, [true, true]);
        }
        // LLD 23.1.5 puts its own unused `.got` there: writable orphans follow it.
        check(memory, ".got", "mark = .; BYTE(1);", [false, true]);
        // LLD 23.1.5's own unused `.bss` ranks its host as writable NOBITS, which
        // `.dynamic` sorts before; with MEMORY an orphan always follows its anchor.
        check(memory, ".renamed", "mark = .; *(.bss)", [false, memory]);
    }
}

fn check(memory: bool, name: &str, body: &str, after_description: [bool; 2]) {
    let regions = if memory { "MEMORY { RAM (rwx) : ORIGIN = 0x1000, LENGTH = 0x1000000 }" } else { "" };
    let script = bald_script_parse::parse_linking_for(
        &format!("{regions} SECTIONS {{ .text 0x400000 : {{ *(.text) }} {name} 0x800000 : {{ {body} }} }}"),
        None,
        false,
        true,
    )
    .unwrap()
    .sections
    .unwrap();
    let mut outputs = OutSecs::default();
    let text = outputs.add_unique(b".text", SHF_ALLOC | SHF_EXECINSTR, SHT_PROGBITS);
    let description = outputs.add_unique(name.as_bytes(), SHF_ALLOC, SHT_PROGBITS);
    let dynsym = outputs.add_unique(b".dynsym", SHF_ALLOC, SHT_DYNSYM);
    let dynamic = outputs.add_unique(b".dynamic", SHF_ALLOC | SHF_WRITE, SHT_DYNAMIC);
    let mut by_command = vec![None; script.commands().len()];
    let mut text_command = 0;
    let mut description_command = 0;
    for (command, item) in script.commands().iter().enumerate() {
        let Some(output) = item.output() else { continue };
        let id = if output.name.as_bytes() == b".text" {
            text_command = command;
            text
        } else {
            description_command = command;
            description
        };
        outputs.secs[id].set_script_index(command);
        by_command[command] = Some(id);
    }
    for id in [text, description, dynsym, dynamic] {
        outputs.secs[id].size = 1;
    }
    outputs.secs[text].inputs.add_ordinary();
    for id in [dynsym, dynamic] {
        outputs.secs[id].set_generated_alignment(8);
    }
    let mut fed = vec![false; outputs.secs.len()];
    fed[text.index()] = true;
    let positions = bald_layout_script_orphans::positions(
        &script,
        &outputs.secs,
        &fed,
        &by_command,
        Some(&bald_script_empty_policy::Retention::default()),
        &[],
        &[],
        Arch::X86_64,
    );
    let [dynsym_anchor, dynamic_anchor] =
        after_description.map(|after| if after { description_command } else { text_command } as i64);
    let behind_dynsym = memory && dynsym_anchor == dynamic_anchor;
    let (dynsym, dynamic) = (positions[dynsym.index()], positions[dynamic.index()]);
    assert_eq!(dynamic, Some((dynamic_anchor, u32::from(behind_dynsym))), "{memory}/{name}/{body}");
    assert_eq!(dynsym, Some((if memory { dynsym_anchor } else { -1 }, 0)), "{memory}/{name}/{body}");
}
