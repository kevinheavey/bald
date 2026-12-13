use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_PROGBITS};
use bald_layout_bin_script::apply_backend_inputs;
use bald_layout_script_types::{LinkerMade, OutSecs, ScriptItem, ScriptSecPlan};

#[test]
fn gnu_text_permission_policy_applies_after_backend_flag_merging() {
    let made = [LinkerMade {
        sh_type: SHT_PROGBITS,
        name: b".got",
        id: None,
        size: 8,
        align: 8,
        flags: SHF_ALLOC | SHF_WRITE,
    }];
    for (name, personality, script_lld, expected_write) in [
        (".text", (false, false, false), false, false),
        (".text", (false, false, true), false, true),
        (".text", (false, true, false), true, true),
        (".text", (true, false, false), false, true),
        (".code", (false, false, false), false, true),
        // Metadata preparation applies GNU type rules for either personality.
        (".text", (false, false, false), true, true),
    ] {
        let script = bald_script_parse::parse_linking_for(
            &format!("SECTIONS {{ {name} : {{ *(.text) *(.got) }} }}"),
            None,
            false,
            script_lld,
        )
        .unwrap()
        .sections
        .unwrap();
        let mut out = OutSecs::default();
        let text = out.get_script_sec(name.as_bytes(), SHF_ALLOC | SHF_EXECINSTR, SHT_PROGBITS, 0);
        out.secs[text].inputs.add_ordinary();
        let plan = ScriptSecPlan {
            input_policy: 0,
            memory_eligible: true,
            zero_contents: false,
            address_sensitive: true,
            out_sec: text,
            subalign: None,
            order_groups: Vec::new(),
            items: vec![ScriptItem::Commons { align: 1, size: 1 }, ScriptItem::Synthetic { name: b".got" }],
        };
        apply_backend_inputs(&plan, &made, &mut out.secs, &script, personality);
        assert_eq!(out.secs[text].flags & SHF_WRITE != 0, expected_write, "{name} {personality:?}");
        assert_eq!(out.secs[text].flags & (SHF_ALLOC | SHF_EXECINSTR), SHF_ALLOC | SHF_EXECINSTR);
    }
}

#[test]
fn backend_permissions_use_only_script_commands_not_combined_hosts() {
    let script = bald_script_parse::parse_linking_for("SECTIONS { .out (READONLY) : { *(.got) } }", None, false, false)
        .unwrap()
        .sections
        .unwrap();
    let made = [LinkerMade {
        sh_type: SHT_PROGBITS,
        name: b".got",
        id: None,
        size: 8,
        align: 8,
        flags: SHF_ALLOC | SHF_WRITE,
    }];
    let mut out = OutSecs::default();
    let owner = out.add_unique(b".host", SHF_ALLOC, SHT_PROGBITS);
    let id = out.add_unique(b".out", SHF_ALLOC, SHT_PROGBITS);
    let plan = ScriptSecPlan {
        input_policy: 0,
        memory_eligible: true,
        zero_contents: false,
        address_sensitive: true,
        out_sec: id,
        subalign: None,
        order_groups: Vec::new(),
        items: vec![ScriptItem::Synthetic { name: b".got" }],
    };
    // Command zero is READONLY. A combined host with the same ordinal must
    // neither index the script with its tag nor inherit that command's flags.
    assert_eq!(owner.index(), 0);
    apply_backend_inputs(&plan, &made, &mut out.secs, &script, (false, false, false));
    assert_eq!(out.secs[id].flags, SHF_ALLOC | SHF_WRITE);
    out.secs[id].set_script_index(0);
    apply_backend_inputs(&plan, &made, &mut out.secs, &script, (false, false, false));
    assert_eq!(out.secs[id].flags, SHF_ALLOC);
    out.secs[id].combine_with::<true>(owner);
    apply_backend_inputs(&plan, &made, &mut out.secs, &script, (false, false, false));
    assert_eq!(out.secs[id].flags, SHF_ALLOC | SHF_WRITE);
    assert_eq!(out.secs[id].combined_host(), Some(owner));
}
