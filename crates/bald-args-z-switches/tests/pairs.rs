use bald_args_state::ZOptions;
use bald_args_z_switches::Switch;

// `scripts/check-elf-z-pairs.py` compares this table with LLD's own pairs.
const PAIRS: [(&str, &str); 11] = [
    ("combreloc", "nocombreloc"),
    ("copyreloc", "nocopyreloc"),
    ("now", "lazy"),
    ("relro", "norelro"),
    ("text", "notext"),
    ("sectionheader", "nosectionheader"),
    ("keep-text-section-prefix", "nokeep-text-section-prefix"),
    ("pack-relative-relocs", "nopack-relative-relocs"),
    ("dynamic-undefined-weak", "nodynamic-undefined-weak"),
    ("rel", "rela"),
    ("start-stop-gc", "nostart-stop-gc"),
];

/// `None` where the user has made no choice and the target has a default.
fn settings(z: &ZOptions) -> [Option<bool>; PAIRS.len()] {
    [
        Some(!z.flags.no_combreloc),
        Some(!z.flags.no_copy_reloc),
        Some(z.now),
        Some(z.relro),
        z.flags.notext.map(|notext| !notext),
        Some(!z.no_section_headers),
        Some(z.keep_text_section_prefix),
        Some(z.pack_relative_relocs),
        z.flags.symbols.dynamic_undefined_weak,
        z.flags.dynamic_rela.map(|rela| !rela),
        Some(z.flags.symbols.start_stop_gc),
    ]
}

#[test]
fn each_keyword_changes_only_its_own_setting() {
    let initial = settings(&ZOptions::default());
    let unset = None;
    let (on, off) = (Some(true), Some(false));
    assert_eq!(initial, [on, on, off, on, unset, on, off, off, unset, unset, off]);
    assert!(!ZOptions::default().relro_explicit);
    for (i, (enable, disable)) in PAIRS.into_iter().enumerate() {
        let mut z = ZOptions::default();
        for (keyword, on) in [(enable, true), (disable, false), (enable, true)] {
            let (switch, value) = Switch::parse(keyword, true).unwrap();
            assert_eq!(value, on, "{keyword}");
            switch.set(&mut z, on);
            let mut expected = initial;
            expected[i] = Some(on);
            assert_eq!(settings(&z), expected, "{keyword}");
            assert_eq!(z.relro_explicit, enable == "relro");
        }
    }
    // GNU ld has no such keyword.
    assert!(Switch::parse("copyreloc", false).is_none());
}

/// LLD keeps this pair and `nognustack` as one setting, so it is not among its pairs above.
#[test]
fn the_last_request_for_a_stack_counts() {
    let mut z = ZOptions::default();
    assert_eq!(z.execstack, None);
    let pairs = settings(&z);
    for (keyword, executable) in [("execstack", true), ("noexecstack", false), ("execstack", true)] {
        for lld in [false, true] {
            z.flags.nognustack = true;
            let (switch, on) = Switch::parse(keyword, lld).unwrap();
            switch.set(&mut z, on);
            assert_eq!((z.execstack, z.flags.nognustack), (Some(executable), false), "{keyword}");
            assert_eq!(settings(&z), pairs, "{keyword}");
        }
    }
}
