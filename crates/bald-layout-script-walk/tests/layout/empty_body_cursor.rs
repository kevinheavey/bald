use crate::support::{self, WalkOptions};
use bald_layout_script_types::OutSecs;
use bald_output_section_bits::BackendMetadata;

#[test]
fn empty_backend_orphans_preserve_an_addressed_bodys_assignment_cursor() {
    for (separator, expected, after) in
        [("", 0x1004, None), ("after = .;", 0x5000, Some(0x5000)), (". += 2; after = .;", 0x5004, Some(0x5002))]
    {
        let script = bald_script_parse::parse(&format!(
            "SECTIONS {{ .text 0x1000 : {{ *(.text) }} .empty 0x5000 : {{ body = .; }} \
             {separator} .tail : {{ *(.tail) }} }}"
        ))
        .unwrap()
        .sections
        .unwrap();
        let tail_command = script
            .commands()
            .iter()
            .position(|command| command.output().is_some_and(|output| output.name == ".tail"))
            .unwrap();
        let mut outputs = OutSecs::default();
        let text = outputs.get_script_sec(b".text", 6, 1, 0);
        let tail = outputs.get_script_sec(b".tail", 3, 1, tail_command);
        let backend = outputs.add_unique(b".got", 3, 1);
        outputs.secs[text].size = 1;
        outputs.secs[tail].size = 4;
        outputs.secs[tail].align = 4;
        outputs.secs[backend].backend_metadata = BackendMetadata::generated(8, true);
        let order = [text, backend, tail];
        // The absent backend is between the removed description and any
        // following assignment; it must preserve both available cursors.
        let anchors = [0, tail_command as i64, 1];
        let pass = support::walk(
            &mut outputs.secs,
            &script,
            &order,
            &anchors,
            WalkOptions {
                segments: bald_layout_placement_rules::SegmentRules::gnu(true),
                headerless: false,
                always_made: &[(b".got", 3)],
                ..WalkOptions::default()
            },
        );
        assert_eq!(outputs.secs[tail].addr, expected, "{separator}");
        assert_eq!(pass.symbols[b"body".as_slice()], 0x5000, "{separator}");
        if let Some(after) = after {
            assert_eq!(pass.symbols[b"after".as_slice()], after, "{separator}");
        }
    }
}
