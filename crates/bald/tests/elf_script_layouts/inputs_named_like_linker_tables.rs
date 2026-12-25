//! Input sections named like a table the linker makes, under a script that
//! describes neither. They shared the table's bytes: whichever was written
//! last won, so identical links gave different images.
#![cfg(target_os = "linux")]

use bald_test_support_host_tools::asm_links::AsmLinks;

// `entry.o` comes first in every link: GNU ld lets an input of its first
// object take the table's place.
const STACK: &str = ".section .note.GNU-stack,\"\",@progbits\n";
const CODE: &str = ".globl code\n.text\ncode: call imported@PLT\nmovq other@GOTPCREL(%rip), %rax\nret\n\
    .data\n.quad imported, code\n";

/// The type and the bytes of each output section `name`.
fn contents(t: &AsmLinks, name: &str) -> Vec<(String, Vec<u8>)> {
    let image = std::fs::read(t.path("out")).unwrap();
    let hex = |field: &str| usize::from_str_radix(field, 16).unwrap();
    (t.readelf("-SW").lines())
        .filter_map(|line| {
            let fields: Vec<_> = line.split_once("] ")?.1.split_whitespace().collect();
            if fields.first() != Some(&name) {
                return None;
            }
            let (offset, size) = (hex(fields[3]), hex(fields[4]));
            Some((fields[1].to_owned(), image[offset..offset + size].to_vec()))
        })
        .collect()
}

#[test]
fn orphans_named_like_linker_tables_do_not_share_their_bytes() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let [[reference, bald], [lld, bald_lld]] = t.pairs();
    t.write("t.ld", "SECTIONS { . = 0x10000; .text : { *(.text) } }");
    let mark = [0xf1u8; 24];
    for name in [".dynamic", ".dynsym", ".dynstr", ".hash", ".gnu.hash", ".rela.dyn", ".got", ".got.plt"] {
        let user = t.obj(
            "user",
            &format!("{CODE}.section {name},\"aw\",@progbits\n.globl mine\nmine: .fill 24, 1, 0xf1\n{STACK}"),
        );
        let args = ["-shared", "--hash-style=both", "-T", "t.ld", "entry.o", &user];
        for linker in [&reference, &bald] {
            t.link_ok(linker, &args);
            let found = contents(&t, name);
            let holds = |bytes: &[u8]| bytes.windows(mark.len()).any(|window| window == mark);
            assert_eq!(found.iter().filter(|(_, bytes)| holds(bytes)).count(), 1, "{name} {}", linker.display());
            // The table is whole beside them: the loader's view still parses.
            let dynamic = t.readelf("-dW");
            for tag in ["(HASH)", "(STRTAB)", "(SYMTAB)", "(RELA)", "(PLTGOT)", "(JMPREL)"] {
                assert!(dynamic.contains(tag), "{name} {} lost {tag}:\n{dynamic}", linker.display());
            }
            let symbols = t.readelf("--dyn-syms");
            assert!(symbols.contains(" imported"), "{name}: {symbols}");
        }
        if name == ".dynamic" {
            assert_eq!(contents(&t, name)[0].0, "DYNAMIC");
        }
        // LLD concatenates only sections of one type class.
        if name.starts_with(".got") {
            t.link_ok(&lld, &args);
            t.link_ok(&bald_lld, &args);
            let found = contents(&t, name);
            assert!(found.iter().any(|(_, bytes)| bytes.windows(mark.len()).any(|window| window == mark)), "{name}");
        } else {
            for linker in [&lld, &bald_lld] {
                let refused = t.link(linker, &args);
                assert!(!refused.status.success(), "{name} {}", linker.display());
                let error = String::from_utf8_lossy(&refused.stderr).into_owned();
                assert!(error.contains(&format!("section type mismatch for {name}")), "{error}");
            }
        }
    }
}

/// The same without a script: GNU ld keeps the table's type, LLD refuses.
#[test]
fn default_layout_types_a_table_beside_an_input_of_its_name() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let [[reference, bald], [lld, bald_lld]] = t.pairs();
    let user =
        t.obj("user", &format!("{CODE}.section .dynamic,\"aw\",@progbits\n.quad 0xf1f1f1f1f1f1f1f1, 0\n{STACK}"));
    for linker in [&reference, &bald] {
        t.link_ok(linker, &["-shared", "entry.o", &user]);
        assert_eq!(contents(&t, ".dynamic")[0].0, "DYNAMIC", "{}", linker.display());
        assert!(t.readelf("-dW").contains("(SYMTAB)"), "{}", linker.display());
    }
    for linker in [&lld, &bald_lld] {
        let refused = t.link(linker, &["-shared", "entry.o", &user]);
        assert!(!refused.status.success(), "{}", linker.display());
        let error = String::from_utf8_lossy(&refused.stderr).into_owned();
        assert!(error.contains("section type mismatch for .dynamic"), "{error}");
    }
}

/// A read-only input does not make the table read-only, and one without file
/// contents does not take `_DYNAMIC` from the table.
#[test]
fn dynamic_stays_writable_and_named_beside_inputs_of_other_kinds() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let [[reference, bald], [_, bald_lld]] = t.pairs();
    t.write("t.ld", "SECTIONS { . = 0x10000; .text : { *(.text) } }");
    let text = ".hidden _DYNAMIC\n.text\nleaq _DYNAMIC(%rip), %rax\nret\n";
    let read_only = t.obj("a", &format!("{text}.section .dynamic,\"a\",@progbits\n.quad 0xf1f1, 0\n{STACK}"));
    let empty = t.obj("b", &format!("{text}.section .dynamic,\"aw\",@nobits\n.zero 16\n{STACK}"));
    for (linker, objects) in
        [(&reference, &[&read_only, &empty][..]), (&bald, &[&read_only, &empty]), (&bald_lld, &[&empty])]
    {
        for object in objects {
            for script in [&[][..], &["-T", "t.ld"]] {
                t.link_ok(linker, &[&["-pie", "entry.o", object.as_str()], script].concat());
                let segments = t.readelf("-lW");
                let dynamic = segments.lines().find(|line| line.trim_start().starts_with("DYNAMIC ")).unwrap();
                let fields: Vec<_> = dynamic.split_whitespace().collect();
                let context = format!("{} {object} {script:?}", linker.display());
                assert_eq!(fields[6], "RW", "{context}");
                let address = u64::from_str_radix(fields[2].trim_start_matches("0x"), 16).unwrap();
                assert_eq!(address, t.symbol_value("_DYNAMIC"), "{context}");
                // GNU ld's scripted input is a `.dynamic` of its own, which readelf reads first.
                assert!(linker == &reference || t.readelf("-dW").contains("(DEBUG)"), "{context}");
            }
        }
    }
}

/// A description of the table's name takes the input and the table. GNU ld
/// types it by its name, so the section keeps its string table; LLD refuses
/// an input with file contents, and one without does not change the table.
#[test]
fn described_dynamic_keeps_its_type_beside_inputs_of_its_name() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let [[reference, bald], [lld, bald_lld]] = t.pairs();
    t.write("t.ld", "SECTIONS { . = 0x10000; .text : { *(.text) } .dynamic : { *(.dynamic) } .data : { *(.data) } }");
    let loaded = t.obj("a", &format!("{CODE}.section .dynamic,\"aw\",@progbits\n.quad 0, 0\n{STACK}"));
    let empty = t.obj("b", &format!("{CODE}.section .dynamic,\"aw\",@nobits\n.zero 16\n{STACK}"));
    for (linker, object, kind) in [
        (&reference, &loaded, "DYNAMIC"),
        (&bald, &loaded, "DYNAMIC"),
        (&reference, &empty, "DYNAMIC"),
        (&bald, &empty, "DYNAMIC"),
        (&lld, &empty, "PROGBITS"),
        (&bald_lld, &empty, "PROGBITS"),
    ] {
        t.link_ok(linker, &["-shared", "-T", "t.ld", "entry.o", object]);
        let sections = contents(&t, ".dynamic");
        assert_eq!((sections.len(), sections[0].0.as_str()), (1, kind), "{} {object}", linker.display());
        // LLD puts the input's zeros first, and they end the table for a reader.
        assert_eq!(t.readelf("-dW").contains("(SYMTAB)"), linker != &lld, "{} {object}", linker.display());
    }
    for linker in [&lld, &bald_lld] {
        let refused = t.link(linker, &["-shared", "-T", "t.ld", "entry.o", &loaded]);
        let error = String::from_utf8_lossy(&refused.stderr).into_owned();
        assert!(error.contains("section type mismatch for .dynamic"), "{}: {error}", linker.display());
    }
}

/// A `(COPY)` section is not loaded, so the no-ops between its code ran over
/// the tables a pattern put there while those were written: `.hash` always
/// lost its zeros, and identical links gave different images.
#[test]
fn code_padding_keeps_off_the_tables_in_an_unloaded_section() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], false) else { return };
    let bald = t.bald("ld.bfd");
    for (name, kind) in [("copy.ld", " (COPY)"), ("load.ld", "")] {
        t.write(
            name,
            &format!(
                "SECTIONS {{ . = 0x1000; .data : {{ *(.data) }} .dynamic : {{ *(.dynamic) }}\n\
                 .all{kind} : {{ *(.text) *(.dynsym .dynstr .hash .gnu.hash .rela.dyn) *(.last) }} }}"
            ),
        );
    }
    let object = |name: &str, byte: u8| {
        let symbols: String = (0..64).map(|i| format!(".globl s{i}\ns{i}: .byte {byte}\n")).collect();
        let last = format!(".section .last,\"ax\",@progbits\n.balign 16\n.byte {byte}\n");
        t.obj(name, &format!(".text\n{symbols}.data\n.quad s1\n{last}{STACK}"))
    };
    let link = |script: &str, object: &str, cache: &std::path::Path| {
        let args = ["-shared", "--hash-style=both", "-T", script, "entry.o", object, "-o", "out"];
        let linked = t.run_cached(&bald, &args, cache);
        assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
        let mut found = contents(&t, ".all");
        assert_eq!(found.len(), 1);
        found.remove(0).1
    };
    let fresh = |script: &str, object: &str| {
        let _ = std::fs::remove_file(t.path("out"));
        link(script, object, "0".as_ref())
    };
    let objects = [object("one", 1), object("two", 2)];
    let loaded = objects.each_ref().map(|object| fresh("load.ld", object));
    assert_ne!(loaded[0], loaded[1]);
    for (object, loaded) in objects.iter().zip(&loaded) {
        assert_eq!(&fresh("copy.ld", object), loaded, "{object}");
    }
    // A link that writes over the output of the one before.
    let cache = t.path("cache");
    for round in 0..4 {
        for (object, loaded) in objects.iter().zip(&loaded) {
            assert_eq!(&link("copy.ld", object, &cache), loaded, "round {round}: {object}");
        }
    }
}
