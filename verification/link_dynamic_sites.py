"""Driver evidence for dynamic commands in the private observer."""

CONFIG = '''
    {
        let (common, elf) = (args.common, args.elf);
        assert!(elf.linking.ld_lld && elf.linking.incremental);
        assert!(common.output.as_os_str() == "warm" && !common.relocatable);
        let layout = &elf.layout;
        assert!(layout.eh_frame_hdr && !layout.gc_sections);
        eprintln!("BALD_OBS dynamic {:?} {} {} {} {} {:?} {:?}", elf.output_kind,
            u8::from(layout.now), u8::from(layout.relro), u8::from(layout.pack_relative_relocs),
            u8::from(!elf.dynamic.legacy_rpath), layout.hash_style, elf.dynamic.bsymbolic);
        for (i, input) in common.inputs.iter().enumerate() {
            assert!(input.direct && !input.lazy && !input.binary && !input.whole_archive);
            let path = input.kind.file_path().unwrap();
            std::fs::write(format!("obs-unit-{i}"), std::fs::read(path).unwrap()).unwrap();
            eprintln!("BALD_OBS input {path} {}", u8::from(input.as_needed));
        }
    }
'''

UNITS = '''
    let observed_inputs: Vec<_> = inputs.0.iter().enumerate().map(|(i, input)| {
        match input {
            RawInput::Object(object) => {
                assert!(input.is_plain_input());
                let data = std::fs::read(format!("obs-unit-{i}")).unwrap();
                assert!(object.data == data);
                eprintln!("BALD_OBS object {}", object.name);
                Some((object.name, object.data))
            }
            RawInput::Dso(dso) => {
                assert!(!dso.indirect && dso.archive_mode.is_none());
                assert_eq!(dso.soname, dso.name.as_bytes());
                eprintln!("BALD_OBS dso {} {}", dso.name, u8::from(dso.as_needed));
                None
            }
            RawInput::Lto(_) | RawInput::Member(_) => panic!("unexpected dynamic input"),
        }
    }).collect();
'''

SELECTED = '''
    assert_eq!(prepared.files.len(), prepared.file_indices.len());
    for (file, &i) in prepared.files.iter().zip(&prepared.file_indices) {
        let (name, data) = observed_inputs[i].unwrap();
        assert_eq!(file.name, name);
        assert!(file.data == data);
        eprintln!("BALD_OBS selected {name}");
    }
    for dso in &prepared.dsos {
        eprintln!("BALD_OBS prepared {}", dso.name);
    }
'''

DRIVER = CONFIG, UNITS, SELECTED
