use bald_input_script::library;

/// Every field of the two results. The general parser must accept the text too.
fn compare(text: &[u8]) -> bool {
    let Some(ours) = library::parse(text) else {
        return false;
    };
    let general = bald_script_parse::parse_linking_bytes_for(text, None, false, false)
        .unwrap_or_else(|error| panic!("{}: {error}", String::from_utf8_lossy(text)));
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
    ] {
        assert!(compare(text), "{}", String::from_utf8_lossy(text));
    }
}

#[test]
fn both_parsers_read_the_same_scripts() {
    const PIECES: [&[u8]; 54] = [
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
    ];
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut below = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % n as u64) as usize
    };
    let mut read = 0;
    for _ in 0..200_000 {
        let mut text = Vec::new();
        // Most of the texts start like a script. Otherwise few would be one.
        if below(4) != 0 {
            text.extend_from_slice([&b"GROUP("[..], b"INPUT ( ", b"OUTPUT_FORMAT(elf64-x86-64)GROUP("][below(3)]);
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
