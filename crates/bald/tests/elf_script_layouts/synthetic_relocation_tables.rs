#![cfg(target_os = "linux")]
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host};
use bald_test_support_drivers::{CheckedCommand, uncached};
use bald_test_support_host_tools::skip_unless;

fn word(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())
}
fn sections(bytes: &[u8]) -> Vec<&[u8]> {
    let start = word(bytes, 40) as usize;
    let count = u16::from_le_bytes(bytes[60..62].try_into().unwrap()) as usize;
    (0..count).map(|i| &bytes[start + i * 64..start + (i + 1) * 64]).collect()
}
fn kind(s: &[u8]) -> u32 {
    u32::from_le_bytes(s[4..8].try_into().unwrap())
}
fn body<'a>(bytes: &'a [u8], s: &[u8]) -> &'a [u8] {
    let start = word(s, 24) as usize;
    &bytes[start..start + word(s, 32) as usize]
}
fn link(script: &str, lld: bool, extra: &[&str]) -> Vec<u8> {
    let mut t = TestDir::new();
    let obj = t.object("input.s", ".text\n.globl _start\n_start: call external@PLT\nret\n.section .data.rel.local,\"aw\"\n.balign 8\np: .quad _start\nq: .quad p\nr: .quad external\n");
    t.write("s.ld", script);
    let linker = if lld {
        let path = t.path("ld.lld");
        bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &path).unwrap();
        path
    } else {
        bald_bfd_executable()
    };
    uncached(linker)
        .args(["--no-fork", "-shared", "-T"])
        .arg(t.path("s.ld"))
        .args(extra)
        .input_output(obj, t.path("out"))
        .checked_output();
    std::fs::read(t.path("out")).unwrap()
}
#[test]
fn scripted_dynamic_table_spans() {
    skip_unless!(elf_x86_64_host());
    for (lld, host) in [
        (false, ".rela.plt : { *(.data .data.*) *(.rela.plt) }"),
        (false, ".rela.plt : { *(.rela.plt) *(.data .data.*) }"),
        (false, ".rela.dyn : { *(.data .data.*) *(.rela.dyn) }"),
        (false, ".rela.dyn : { *(.rela.data.*) }"),
        (false, ".rela.dyn : { *(.rela.got) }"),
        (true, ".rela.dyn : { *(.rela*) }"),
        (true, ".rela.dyn : { *(.rela.plt) } .rela.dyn2 : { *(.rela.dyn) }"),
        (true, ".rela.dyn : { *(.rela.plt) } .rela.plt : { *(.rela.dyn) }"),
        (true, ".rela.dyn : { *(.rela.plt) *(.rela.dyn) }"),
    ] {
        let bytes = link(&format!("SECTIONS {{ . = SIZEOF_HEADERS; {host} }}"), lld, &[]);
        let secs = sections(&bytes);
        let dynamic = secs.iter().find(|s| kind(s) == 6).unwrap();
        let entries = body(&bytes, dynamic);
        let tag = |tag| entries.as_chunks::<16>().0.iter().find(|e| word(*e, 0) == tag).map(|e| word(e, 8)).unwrap();
        assert_eq!(tag(2), 24); // One PLT record, regardless of foreign inputs.
        let addr = tag(23);
        let host = secs
            .iter()
            .find(|s| word(s, 16) <= addr && addr < word(s, 16) + word(s, 32) && word(s, 8) & 2 != 0 && kind(s) != 8)
            .unwrap_or_else(|| panic!("missing PLT span: lld={lld}, {host}, address={addr:x}"));
        let offset = (word(host, 24) + addr - word(host, 16)) as usize;
        assert_eq!(word(&bytes, offset + 8) as u32, 7); // JUMP_SLOT
        let addr = tag(7);
        assert_ne!(addr, 0);
        let host = secs
            .iter()
            .find(|s| word(s, 16) <= addr && addr < word(s, 16) + word(s, 32) && word(s, 8) & 2 != 0 && kind(s) != 8)
            .unwrap();
        let offset = (word(host, 24) + addr - word(host, 16)) as usize;
        assert_ne!(word(&bytes, offset + 8) as u32, 7); // Dynamic records never alias JMPREL.
    }
}

/// Linux's `sorttable` rewrites the relocations of an arm64 kernel's ftrace
/// table in the order it finds them, and takes that to be the table's. With
/// the first object's relocations first instead, tracing met a freed address.
#[test]
fn a_scripts_relative_relocations_ascend() {
    skip_unless!(elf_x86_64_host());
    let table = |name: &str, words: usize| format!(".section {name},\"aw\"\n{}", ".quad local\n".repeat(words));
    let source = |order: [&str; 3]| {
        let tables: String = order.iter().map(|name| table(name, 40)).collect();
        format!(".text\nlocal: ret\n.globl external\n{tables}.quad external\n")
    };
    let place = "SECTIONS { . = SIZEOF_HEADERS; .text : { *(.text) }\n\
                 .init : { *(.c) *(.b) } .data : { *(.data .a) } HOSTS }";
    for lld in [false, true] {
        for hosts in [
            "",
            ".rela.dyn : { *(.rela .rela*) }",
            ".rela.dyn : { *(.rela.a) *(.rela*) }",
            ".rela.a : { *(.rela.a) } .rela.dyn : { *(.rela*) }",
        ] {
            let mut t = TestDir::new();
            let first = t.object("first.s", &source([".a", ".b", ".c"]));
            let second = t.object("second.s", &source([".b", ".c", ".a"]));
            t.write("s.ld", place.replace("HOSTS", hosts));
            let path = t.path(if lld { "ld.lld" } else { "ld.bfd" });
            bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), &path).unwrap();
            uncached(path)
                .args(["--no-fork", "-shared", "-T"])
                .arg(t.path("s.ld"))
                .arg(first)
                .input_output(second, t.path("out"))
                .checked_output();
            let bytes = std::fs::read(t.path("out")).unwrap();
            let mut relative = 0;
            for section in sections(&bytes).into_iter().filter(|section| kind(section) == 4) {
                let rows = body(&bytes, section).as_chunks::<24>().0.iter();
                let sites: Vec<u64> =
                    rows.take_while(|row| word(*row, 8) == 8).map(|row| word(row.as_slice(), 0)).collect();
                assert!(sites.is_sorted(), "lld={lld} {hosts:?}: {sites:x?}");
                relative += sites.len();
            }
            assert_eq!(relative, 240, "lld={lld} {hosts:?}");
        }
    }
}

/// Data commands in a description do not displace the table of its name, whether
/// or not a pattern takes the table, and leave the output the table's type.
#[test]
fn tables_follow_data_commands_in_their_descriptions() {
    skip_unless!(elf_x86_64_host());
    let tables = [
        (".hash", 5),
        (".gnu.hash", 0x6fff_fff6),
        (".dynsym", 11),
        (".dynstr", 3),
        (".rela.dyn", 4),
        (".rela.plt", 4),
        (".plt", 1),
        (".got.plt", 1),
        (".dynamic", 6),
    ];
    for lld in [false, true] {
        for pattern in [false, true] {
            let body: String = tables
                .iter()
                .map(|(name, _)| {
                    let pattern = if pattern { format!("*({name})") } else { String::new() };
                    format!("{name} : {{ QUAD(0x77) {pattern} }}\n")
                })
                .collect();
            let bytes = link(
                &format!("SECTIONS {{ . = 0x1000; {body} .text : {{ *(.text) }} .data : {{ *(.data .data.*) }} }}"),
                lld,
                &["--hash-style=both"],
            );
            let secs = sections(&bytes);
            let dynamic = secs.iter().find(|s| kind(s) == 6).expect("dynamic section type");
            let tags = body_tags(&bytes, dynamic);
            // DT_HASH, DT_GNU_HASH, DT_SYMTAB, DT_STRTAB, DT_RELA and DT_JMPREL each
            // follow the eight bytes of data in an output of the table's type.
            for (tag, expected) in [(4, 5), (0x6fff_fef5, 0x6fff_fff6), (6, 11), (5, 3), (7, 4), (23, 4)] {
                let address = tags.iter().find(|entry| entry.0 == tag).unwrap().1;
                assert!(
                    secs.iter().any(|s| kind(s) == expected && word(s, 16) + 8 == address && word(s, 32) > 8),
                    "lld={lld} pattern={pattern} tag={tag:#x} at {address:#x}"
                );
            }
            // The one PLT record's slot lies in the output that holds the PLT's slots.
            let slot = records(&bytes, tags.iter().find(|entry| entry.0 == 23).unwrap().1, 24)[0].0;
            let got = secs.iter().find(|s| word(s, 16) <= slot && slot < word(s, 16) + word(s, 32)).unwrap();
            assert_eq!(slot, word(got, 16) + 8 + 24, "lld={lld} pattern={pattern}");
        }
    }
}
/// The (tag, value) pairs of a dynamic section that starts with eight bytes of data.
fn body_tags(bytes: &[u8], dynamic: &[u8]) -> Vec<(u64, u64)> {
    body(bytes, dynamic)[8..].as_chunks::<16>().0.iter().map(|entry| (word(entry, 0), word(entry, 8))).collect()
}
#[test]
fn info_packed_relocation_tables() {
    skip_unless!(elf_x86_64_host());
    for (input, option, expected) in
        [(".relr.dyn", "--pack-dyn-relocs=relr", 19), (".rela.dyn", "--pack-dyn-relocs=android", 0x60000002)]
    {
        let bytes = link(
            &format!(
                "SECTIONS {{ . = 0x1000; .text : {{ *(.text) }} .data : {{ *(.data .data.*) }} .foo (INFO) : {{ *({input}) }} }}"
            ),
            true,
            &[option],
        );
        let secs = sections(&bytes);
        let section = secs.iter().find(|s| kind(s) == expected).expect("packed section type");
        assert_eq!(word(section, 8) & 2, 0);
        let contents = body(&bytes, section);
        assert!(contents.iter().any(|b| *b != 0));
        if expected == 19 {
            assert_eq!(word(section, 56), 8);
        } else {
            assert!(contents.starts_with(b"APS2"));
        }
    }
}

/// The relocation records at `addr`, `size` bytes, as (offset, type, symbol).
fn records(bytes: &[u8], addr: u64, size: u64) -> Vec<(u64, u32, u32)> {
    let secs = sections(bytes);
    let host = secs.iter().find(|s| word(s, 16) <= addr && addr < word(s, 16) + word(s, 32) && kind(s) != 8).unwrap();
    let start = (word(host, 24) + addr - word(host, 16)) as usize;
    let table = &bytes[start..start + size as usize];
    let records = table.as_chunks::<24>().0.iter();
    records.map(|r| (word(r, 0), word(r, 8) as u32, (word(r, 8) >> 32) as u32)).collect()
}

/// A GNU `-shared` script that splits or merges the relocation outputs keeps
/// each loader table sound: DT_RELA covers only records, records against an
/// IFUNC follow the GOT's (GNU's `.rela.ifunc` comes last), and DT_JMPREL
/// keeps the PLT's push order.
#[test]
fn gnu_split_relocation_outputs_keep_loader_order() {
    skip_unless!(elf_x86_64_host());
    let mut t = TestDir::new();
    let obj = t.object(
        "ifunc.s",
        ".text\n.globl _start\n_start: here: call strlen@PLT\ncall ifn@PLT\ncall atoi@PLT\n\
         mov pick@GOTPCREL(%rip), %rax\nret\n.globl ifn\n.type ifn, %gnu_indirect_function\nifn: ret\n\
         .data\n.balign 8\n.globl pick\npick: .quad 1\nfp: .quad ifn\n\
         .section .init_array,\"aw\"\n.balign 8\n.quad here\n.section .rodata,\"a\"\n.quad 3\n",
    );
    let head = "SECTIONS { . = SIZEOF_HEADERS; .dynsym : { *(.dynsym) } .dynstr : { *(.dynstr) }\n\
                .gnu.hash : { *(.gnu.hash) } .hash : { *(.hash) }";
    let tail = ". = ALIGN(4096); .text : { *(.text*) } .plt : { *(.plt) *(.iplt) } . = ALIGN(4096);\n\
                .init_array : { KEEP(*(.init_array*)) } .dynamic : { *(.dynamic) } .got : { *(.got) }\n\
                .got.plt : { *(.got.plt) *(.igot.plt) } .data : { *(.data*) } }";
    for (name, relocations, extra) in [
        ("split", ".rela.all : { *(.rela.data .rela.data.*) *(.rela.got) *(.rela.ifunc) }", &[][..]),
        (
            "leftover",
            ".rela.all : { *(.rela.data*) *(.rela.got) } .rodata : { *(.rodata*) } .rela.plt : { *(.rela.plt) }",
            &[],
        ),
        ("merged", ".rela.dyn : { *(.rela.*) }", &["-z", "nocombreloc"]),
    ] {
        t.write("s.ld", format!("{head} {relocations} {tail}"));
        uncached(bald_bfd_executable())
            .args(["--no-fork", "-shared", "-T"])
            .arg(t.path("s.ld"))
            .args(extra)
            .input_output(&obj, t.path(name))
            .checked_output();
        let bytes = std::fs::read(t.path(name)).unwrap();
        let secs = sections(&bytes);
        let dynamic = body(&bytes, secs.iter().find(|s| kind(s) == 6).unwrap());
        let tag = |tag| dynamic.as_chunks::<16>().0.iter().find(|e| word(*e, 0) == tag).map(|e| word(e, 8)).unwrap();
        let (jmprel, plt_size) = (tag(23), tag(2));
        let (rela, mut rela_size) = (tag(7), tag(8));
        if (rela..rela + rela_size).contains(&jmprel) {
            rela_size = jmprel - rela; // Records from DT_JMPREL on belong to the PLT.
        }
        let dynamic = records(&bytes, rela, rela_size);
        assert!(dynamic.iter().all(|r| matches!(r.1, 1 | 6 | 8)), "{name}: {dynamic:x?}");
        let ifunc = dynamic.iter().position(|r| r.1 == 1).unwrap();
        assert!(dynamic[ifunc..].iter().all(|r| r.1 != 6), "{name}: {dynamic:x?}");
        let slots = records(&bytes, jmprel, plt_size);
        assert_eq!(slots.len(), 3, "{name}");
        assert!(slots.iter().all(|r| r.1 == 7) && slots.is_sorted_by_key(|r| r.0), "{name}: {slots:x?}");
    }
}
