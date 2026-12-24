use bald_pe_driver_inputs::optional_includes;
use bald_test_support_codecs::fixtures::archive_member;

#[test]
fn optional_and_glob_roots_preserve_distinct_native_symbol_bytes() {
    let raw = b"root\xff".as_slice();
    let replacement = "root\u{fffd}".as_bytes();
    let table_size = 4 + 8 + raw.len() + 1 + replacement.len() + 1;
    let member_offset = (8 + 60 + table_size).next_multiple_of(2) as u32;
    let mut table = 2u32.to_be_bytes().to_vec();
    table.extend_from_slice(&member_offset.to_be_bytes());
    table.extend_from_slice(&member_offset.to_be_bytes());
    table.extend_from_slice(raw);
    table.push(0);
    table.extend_from_slice(replacement);
    table.push(0);
    let mut archive = b"!<arch>\n".to_vec();
    archive_member(&mut archive, "/", &table);
    archive_member(&mut archive, "member.obj/", b"object");
    let inputs = [archive.as_slice()];
    bald_test_support_par::par(|par| {
        let globs = ["root*".to_owned()];
        let mut defaults = bald_pe_driver_inputs::DefaultIncludes::new(&[], &globs);
        let mut roots = Vec::new();
        defaults.extend(par, &inputs, &[], &mut roots).unwrap();
        assert!(roots.is_empty());
        for _ in 0..2 {
            defaults.extend(par, &inputs, &[(0, "source.obj".into())], &mut roots).unwrap();
            assert_eq!(roots, [raw.to_vec(), replacement.to_vec()]);
        }
        assert_eq!(optional_includes(par, (&[raw, b"absent"], &[]), &[], &inputs).unwrap(), [raw.to_vec()]);
        assert_eq!(optional_includes(par, (&[replacement], &[]), &[], &inputs).unwrap(), [replacement.to_vec()]);
        assert_eq!(
            optional_includes(par, (&[], &[]), &["root*".into()], &inputs).unwrap(),
            [raw.to_vec(), replacement.to_vec()]
        );
    });
}

#[test]
fn object_roots_include_plain_object_definitions_only() {
    use bald_test_support_pe::coff_object::{TEXT, coff_object, section, sym};
    let object = coff_object(
        &[section(".text", &[0xc3], TEXT, &[])],
        &[sym("defined", 0, 1, 2), sym("undefined", 0, 0, 2), sym("local", 0, 1, 3)],
        0x8664,
    );
    let inputs = [object.as_slice()];
    let roots: [&[u8]; 4] = [b"defined", b"undefined", b"local", b"absent"];
    bald_test_support_par::par(|par| {
        // GNU ld's `-u` roots a definition in a plain object...
        assert_eq!(optional_includes(par, (&roots, &roots), &[], &inputs).unwrap(), [b"defined".to_vec()]);
        // ...however many it names...
        let mut many = vec![b"other".as_slice(); 40];
        many.extend(roots);
        assert_eq!(optional_includes(par, (&many, &many), &[], &inputs).unwrap(), [b"defined".to_vec()]);
        // ...where /includeoptional considers library members only.
        assert!(optional_includes(par, (&roots, &[]), &[], &inputs).unwrap().is_empty());
    });
}
