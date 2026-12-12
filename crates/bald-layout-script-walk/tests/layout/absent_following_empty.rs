use crate::support::{self, WalkOptions};
use bald_layout_script_types::OutSecs;

#[test]
fn absent_descriptions_preserve_a_removed_sections_two_cursors() {
    for between in ["", ".unused : { *(.missing) }", ".unused : { PROVIDE(unused = .); *(.missing) }"] {
        for (separator, expected, marker) in
            [("", 0x8008, None), ("marker = .;", 0x9000, Some(0x8001)), (". += 2; marker = .;", 0x9008, Some(0x8003))]
        {
            let script = bald_script_parse::parse(&format!(
                "SECTIONS {{ .text 0x8000 : {{ *(.text) }} .empty 0x9000 : {{ *(.missing) }} \
                 {between} {separator} .bss : {{ *(.bss) }} }}"
            ))
            .unwrap()
            .sections
            .unwrap();
            let tail_command = script
                .commands()
                .iter()
                .position(|command| command.output().is_some_and(|output| output.name == ".bss"))
                .unwrap();
            let mut outputs = OutSecs::default();
            let text = outputs.get_script_sec(b".text", 6, 1, 0);
            let bss = outputs.get_script_sec(b".bss", 3, 8, tail_command);
            outputs.secs[text].size = 1;
            outputs.secs[bss].size = 4;
            outputs.secs[bss].align = 8;
            let order = [text, bss];
            let pass = support::walk(
                &mut outputs.secs,
                &script,
                &order,
                &[],
                WalkOptions { headerless: false, ..WalkOptions::default() },
            );
            assert_eq!(outputs.secs[bss].addr, expected, "{between} {separator}");
            if let Some(marker) = marker {
                assert_eq!(pass.symbols[b"marker".as_slice()], marker, "{between} {separator}");
            }
        }
    }
}
