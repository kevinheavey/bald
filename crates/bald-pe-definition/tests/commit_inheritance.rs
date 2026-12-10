use bald_pe_definition::parse_module_definition;

#[test]
fn omitted_def_commits_inherit_only_in_lld_mode() {
    for keyword in ["STACKSIZE", "HEAPSIZE"] {
        for (suffix, expected) in [
            ("262144", Some(32768)),
            ("262144\nSTACKSIZE 524288", Some(32768)),
            ("262144,0", Some(0)),
            ("262144,0\nSTACKSIZE 524288", Some(0)),
        ] {
            let suffix = suffix.replace("STACKSIZE", keyword);
            let text = format!("{keyword} 131072,32768\n{keyword} {suffix}\n");
            let def = parse_module_definition("sizes.def", text.as_bytes(), false).unwrap();
            let value = if keyword == "STACKSIZE" { def.stack.declared() } else { def.heap.declared() };
            assert_eq!(value.unwrap().1, expected, "{text}");
        }
        let text = format!("{keyword} 131072,32768\n{keyword} 262144\n");
        let def = parse_module_definition("gnu.def", text.as_bytes(), true).unwrap();
        assert_eq!(
            if keyword == "STACKSIZE" { def.stack.declared() } else { def.heap.declared() },
            Some((262144, None))
        );
    }
}

#[test]
fn invalid_comment_bytes_preserve_unicode_imports_and_sections() {
    let mut data = b"; byte comment \xff\nIMPORTS\nlocal = ".to_vec();
    data.extend_from_slice("\"mód.foo\"\nSECTIONS\n\".é\" READ WRITE\n".as_bytes());
    let def = parse_module_definition("unicode.def", &data, true).unwrap();
    assert_eq!(def.imports[0].module, "mód.dll");
    assert_eq!(def.imports[0].name.as_ref().unwrap().as_slice(), b"foo");
    assert_eq!(def.directives, ["/section:.é,RW"]);
}

#[test]
fn gnu_multiline_tokens_preserve_following_statement_locations() {
    for quote in ['\'', '"'] {
        for newline in ["\n", "\r\n"] {
            let text = format!("EXPORTS\n{quote}a{newline}b{quote}=foo\nLIBRARY x\nVERSION invalid\n");
            let error = parse_module_definition("multi.def", text.as_bytes(), true).unwrap_err();
            assert!(error.to_string().contains("multi.def:5:"), "{error:#}");
        }
    }
}

#[test]
fn a_reserve_only_in_a_later_gnu_file_inherits_the_image_commit_without_printing_it() {
    let parse = |text: &[u8]| parse_module_definition("input.def", text, true).unwrap();
    let mut combined = parse(b"STACKSIZE 32768,0\nHEAPSIZE 65536,8192\n");
    combined.merge(parse(b"STACKSIZE 131072\n"));
    combined.merge(parse(b"STACKSIZE 262144\nHEAPSIZE 524288\n"));
    assert_eq!(combined.stack.image(), Some((262144, Some(0))));
    assert_eq!(combined.heap.image(), Some((524288, Some(8192))));
    assert_eq!(combined.gnu_output_def_header(), b"\nSTACKSIZE 0x40000\nHEAPSIZE 0x80000\n");

    combined.merge(parse(b"HEAPSIZE 1048576,16384\n"));
    assert_eq!(combined.heap.image(), Some((1048576, Some(16384))));
    assert_eq!(combined.gnu_output_def_header(), b"\nSTACKSIZE 0x40000\nHEAPSIZE 0x100000,0x4000\n");
}
