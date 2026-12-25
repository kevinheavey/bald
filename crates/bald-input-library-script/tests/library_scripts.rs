use bald_input_library_script::parse;

/// The files that INCLUDE finds.
fn load(name: &std::path::Path) -> bald_error_core::Result<Vec<u8>> {
    Ok(match name.to_str() {
        Some("a.ld") => b"GROUP(in.o) SEARCH_DIR(in) INPUT(in2.o)".to_vec(),
        Some("b c.ld") => b"INCLUDE a.ld GROUP(b.o)INCLUDE \"a.ld\";".to_vec(),
        Some("deep.ld") => b"INCLUDE deep.ld".to_vec(),
        Some("bad.ld") => b"INPUT(".to_vec(),
        _ => return Err(bald_error_core::mark(bald_error_core::ErrorKind::Environment, anyhow::anyhow!("no file"))),
    })
}

/// Every field of the two results. The general parser must accept the text too.
fn compare(text: &[u8]) -> bool {
    let dirs = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let Some(ours) = parse(text, Some(&load), Some(&dirs)) else {
        assert!(dirs.borrow().is_empty());
        return false;
    };
    let mut general = bald_script_parse::parse_linking_bytes_for(text, Some(&load), false, false)
        .unwrap_or_else(|error| panic!("{}: {error}", String::from_utf8_lossy(text)));
    assert_eq!(*dirs.borrow(), ours.search_dirs);
    if let Some(sections) = general.sections.take() {
        // The small reader leaves out an ASSERT that holds.
        for command in sections.commands() {
            let bald_script_sections::Command::Assert(value, _) = command else {
                panic!("{}", String::from_utf8_lossy(text));
            };
            assert_ne!(format!("{value:?}"), "Num(0)", "{}", String::from_utf8_lossy(text));
        }
        general.input_command_ends.fill(0);
    }
    assert_eq!(format!("{ours:?}"), format!("{general:?}"), "{}", String::from_utf8_lossy(text));
    true
}

#[test]
fn glibc_scripts_are_read_without_the_general_parser() {
    for text in [
        &b"/* GNU ld script\n*/\nOUTPUT_FORMAT(elf64-x86-64)\nGROUP ( /usr/lib/x86_64-linux-gnu/libm-2.39.a /usr/lib/x86_64-linux-gnu/libmvec.a )\n"[..],
        b"/* GNU ld script\n   Use the shared library, but some functions are only in\n   the static library, so try that secondarily.  */\nOUTPUT_FORMAT(elf64-x86-64)\nGROUP ( /lib/x86_64-linux-gnu/libc.so.6 /usr/lib/x86_64-linux-gnu/libc_nonshared.a  AS_NEEDED ( /lib64/ld-linux-x86-64.so.2 ) )\n",
        b"/* GNU ld script\n   Use the shared library, but some functions are only in\n   the static library.  */\nGROUP ( libgcc_s.so.1 -lgcc )\n",
        b"INPUT(-ltinfo)",
        b"\n",
        b"# Copyright \xc3\xa9\nINPUT(-la , \"-lb\" AS_NEEDED(\"\xc3\xa9 .so\")); GROUP(=/x.a $SYSROOT/y.a -l:z.a);",
        b"OUTPUT_FORMAT(\"elf64-x86-64\", \"elf64-x86-64\", \"elf64-x86-64\") INPUT(Foo.a) OUTPUT_FORMAT(elf64-x86-64)",
        b"SEARCH_DIR(/x) TARGET(elf64-x86-64)INPUT(a.o)SEARCH_DIR(\"=/y\") OUTPUT_ARCH(\"i386:x86-64\"); ASSERT(12, \"no\")INPUT(-lb)",
        b"GROUP(a.o) INCLUDE a.ld GROUP(b.o)\nINCLUDE \"b c.ld\"; INPUT(c.o)",
    ] {
        assert!(compare(text), "{}", String::from_utf8_lossy(text));
    }
}

#[test]
fn deep_and_long_scripts_are_left_to_the_general_parser() {
    let read = |text: &[u8]| parse(text, Some(&load), None).map(|script| script.inputs.len());
    assert_eq!(read(b"INCLUDE deep.ld"), None);
    assert_eq!(read(&b"INCLUDE a.ld ".repeat(1000)), Some(2000));
    assert_eq!(read(&b"INCLUDE a.ld ".repeat(1001)), None);
}

#[test]
fn both_parsers_read_the_same_scripts() {
    const PIECES: [&[u8]; 72] = [
        b" ",
        b" ",
        b"\n",
        b"\t",
        b"\r\n",
        b"(",
        b")",
        b"(",
        b")",
        b"GROUP",
        b"INPUT",
        b"GROUP(",
        b"INPUT (",
        b"AS_NEEDED",
        b"AS_NEEDED(",
        b"OUTPUT_FORMAT(elf64-x86-64)",
        b"OUTPUT_FORMAT",
        b"elf64-x86-64",
        b"/* note */",
        b"/**/",
        b"/*",
        b"*/",
        b"a.o",
        b"-lm",
        b"-l",
        b"/lib/libc.so.6",
        b"./x+y.a",
        b"_z",
        b"..",
        b".",
        b"/",
        b"o",
        b"len",
        b",",
        b";",
        b"\"q\"",
        b"=/x",
        b"-L",
        b"\"a b\"",
        b"\"-lq\"",
        b"\"\"",
        b"\"",
        b"# note\n",
        b"#",
        b"\"elf64-x86-64\"",
        b"OUTPUT_FORMAT(\"elf64-x86-64\" , elf32-i386 , \"elf64-big\")",
        b"-l=x",
        b"$SYSROOT/x",
        b"a:b~c",
        b"Q.o",
        b"1.o",
        b"12",
        b"\xc3\xa9",
        b"\\",
        b"SEARCH_DIR(d)",
        b"SEARCH_DIR(",
        b"SEARCH_DIR",
        b"OUTPUT_ARCH(i386:x86-64)",
        b"OUTPUT_ARCH(",
        b"i386:x86-64",
        b"TARGET(elf64-x86-64)",
        b"TARGET",
        b"INCLUDE a.ld",
        b"INCLUDE",
        b" a.ld ",
        b"\"b c.ld\"",
        b"bad.ld",
        b"ASSERT(1,\"m\")",
        b"ASSERT(",
        b"0",
        b"99999999999999999999",
        b"\"m\"",
    ];
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut below = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % n as u64) as usize
    };
    let mut read = 0;
    for _ in 0..400_000 {
        let mut text = Vec::new();
        // Most of the texts start like a script. Otherwise few would be one.
        if below(4) != 0 {
            text.extend_from_slice(
                [&b"GROUP("[..], b"INPUT ( ", b"OUTPUT_FORMAT(elf64-x86-64)GROUP(", b" ", b"ASSERT("][below(5)],
            );
        }
        for _ in 0..below(9) {
            text.extend_from_slice(PIECES[below(PIECES.len())]);
        }
        if below(4) != 0 {
            text.push(b')');
        }
        read += usize::from(compare(&text));
    }
    assert!(read > 20_000, "only {read} of the texts are library scripts");
}
