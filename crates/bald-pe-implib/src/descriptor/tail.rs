{
    let slot = |name| Section {
        name,
        data: vec![0; if wide { 8 } else { 4 }],
        relocations: Vec::new(),
        characteristics: if wide { ALIGN_8 } else { ALIGN_4 } | DATA,
    };
    let thunk = if GNU {
        object(
            machine,
            &[
                slot(b".idata$5"),
                slot(b".idata$4"),
                Section { name: b".idata$7", data: name, relocations: Vec::new(), characteristics: ALIGN_2 | DATA },
                Section {
                    name: b".idata$3",
                    data: vec![0; 20],
                    relocations: Vec::new(),
                    characteristics: ALIGN_4 | DATA,
                },
            ],
            &[(&null_thunk, 3, IMAGE_SYM_CLASS_EXTERNAL)],
        )?
    } else {
        object(machine, &[slot(b".idata$5"), slot(b".idata$4")], &[(&null_thunk, 1, IMAGE_SYM_CLASS_EXTERNAL)])?
    };
    if GNU {
        // The tail member's `.idata$3` ends the descriptors, as in GNU ld's
        // import libraries. A separate terminator would define one name in
        // every library: nothing references it, but `--whole-archive` of
        // two libraries would define it twice.
        return Ok(vec![(head, descriptor), (thunk, null_thunk)]);
    }
    let terminator = object(
        machine,
        &[Section { name: b".idata$3", data: vec![0; 20], relocations: Vec::new(), characteristics: ALIGN_4 | DATA }],
        &[(&null_descriptor, 1, IMAGE_SYM_CLASS_EXTERNAL)],
    )?;
    Ok(vec![(head, descriptor), (terminator, null_descriptor), (thunk, null_thunk)])
}
