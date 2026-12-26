use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_INIT_ARRAY, SHT_NOBITS, SHT_NOTE, SHT_PROGBITS};
use bald_layout_partial_sections::classes::Repeated;
use bald_layout_script_types::OutSecs;

/// The same sections as the search over all of them gives.
#[test]
fn names_with_several_classes_get_the_sections_they_had() {
    let kinds = [SHT_PROGBITS, SHT_NOBITS, SHT_NOTE, SHT_INIT_ARRAY];
    let mut seed = 5u64;
    let mut next = |below: usize| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as usize % below
    };
    for round in 0..40 {
        let (names, default) = ([4, 300, 900][round % 3], round % 2 == 0);
        let inserted = round % 4 < 2;
        let secs = || OutSecs { append_descriptions: inserted, ..OutSecs::default() };
        let (mut expected, mut actual, mut repeated) = (secs(), secs(), Repeated::default());
        for step in 0..3000 {
            let name = match next(20) {
                0 => String::from([".text", ".data", ".bss", ".init_array", ".comment", ".dynamic"][next(6)]),
                _ => format!("sec{}", next(names)),
            };
            let (name, flags) =
                (name.as_bytes(), [0, SHF_ALLOC, SHF_ALLOC | SHF_WRITE, SHF_ALLOC | SHF_EXECINSTR][next(4)]);
            let kind = kinds[next(4)];
            // What else adds a section of a name: a script, a group, a link order.
            match next(30) {
                0 => {
                    let ids = [&mut expected, &mut actual].map(|out| out.get_script_sec(name, flags, kind, step));
                    assert_eq!(ids[0], ids[1]);
                }
                1 => {
                    let ids = [&mut expected, &mut actual].map(|out| out.add_unique(name, flags, kind));
                    assert_eq!(ids[0], ids[1]);
                }
                2 => {
                    let ids = [&mut expected, &mut actual].map(|out| out.add_another(name, flags, kind));
                    assert_eq!(ids[0], ids[1]);
                }
                _ => {
                    let usual = |out: &mut OutSecs| {
                        if default { out.get_default_sec(name, flags, kind) } else { out.get_sec(name, flags, kind) }
                    };
                    let id = repeated.section(&mut actual, (name, flags, kind), default, usual);
                    assert_eq!(id, usual(&mut expected), "round {round} step {step}");
                }
            }
        }
        let rows = |out: &OutSecs| -> Vec<_> {
            out.secs.iter().map(|section| (section.name.clone(), section.flags, section.sh_type)).collect()
        };
        assert_eq!(rows(&actual), rows(&expected));
    }
}

/// Each input of the second class searched all sections, which took minutes.
#[test]
fn many_names_with_two_classes() {
    const NAMES: usize = 200_000;
    // With an INSERT script too.
    for append_descriptions in [false, true] {
        let (mut out, mut repeated) = (OutSecs { append_descriptions, ..OutSecs::default() }, Repeated::default());
        for _ in 0..2 {
            for index in 0..NAMES {
                let name = format!("sec{index}");
                for (at, kind) in [SHT_PROGBITS, SHT_NOBITS].into_iter().enumerate() {
                    let input = (name.as_bytes(), SHF_ALLOC, kind);
                    let id = repeated.section(&mut out, input, true, |out| out.get_default_sec(input.0, input.1, kind));
                    assert_eq!(id.index(), 2 * index + at);
                }
            }
        }
        assert_eq!(out.secs.len(), 2 * NAMES);
    }
}
