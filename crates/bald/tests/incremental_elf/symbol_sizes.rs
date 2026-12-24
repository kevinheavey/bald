use bald_test_support_incremental::{compile, fixture, fresh_equal, link, linked_output, null_link};

fn assert_sizes(dir: &std::path::Path, expected: &[(&str, u64)]) {
    let bytes = linked_output(dir);
    let view = bald_elf64_view::Elf64View::parse(&bytes).unwrap();
    for (name, size) in expected {
        let mut found = 0;
        for table in (0..view.section_count()).filter_map(|i| view.section(i)) {
            if !matches!(table.section_type(), bald_elf_types::SHT_SYMTAB | bald_elf_types::SHT_DYNSYM) {
                continue;
            }
            let strings = view.section(table.link() as usize).unwrap();
            let strings = &bytes[strings.file_range(bytes.len()).unwrap()];
            for entry in bytes[table.file_range(bytes.len()).unwrap()].as_chunks::<24>().0 {
                let at = u32::from_le_bytes(entry[..4].try_into().unwrap()) as usize;
                if strings[at..].split(|&b| b == 0).next() == Some(name.as_bytes()) {
                    assert_eq!(u64::from_le_bytes(entry[16..24].try_into().unwrap()), *size, "{name}");
                    found += 1;
                }
            }
        }
        assert!(found > 0, "missing {name}");
    }
}

fn size_edits(
    triple: &str,
    extra: &[&str],
    source: impl Fn(usize, u64) -> String,
    expected: impl Fn(u64) -> Vec<(&'static str, u64)>,
) {
    for shared in [false, true] {
        let temp = fixture();
        let dir = temp.path();
        let mut args = vec!["--no-fork", "--threads=1", "--stats", "--incremental"];
        args.extend(extra);
        args.extend(["-e", "foo", "entry.o"]);
        if shared {
            args.extend(["-shared", "-Bsymbolic"]);
        }
        for (step, size) in [32, 36, 40, 32].into_iter().enumerate() {
            compile(dir, triple, "entry", &source(step, size), false);
            let log = link(dir, &args, false);
            if step != 0 {
                assert!(log.contains("patch-link:"), "{log}");
            }
            fresh_equal(dir, &args);
            assert_sizes(dir, &expected(size));
            null_link(dir, &args);
        }
    }
}

#[test]
fn defsym_aliases_keep_zero_sizes_while_their_definitions_change() {
    size_edits(
        "x86_64-linux-gnu",
        &["--defsym=alias=foo", "--defsym=other=foo"],
        |step, size| {
            format!(
                ".text\n.globl foo\n.type foo,@function\nfoo: mov ${step},%eax; ret\n\
                 .space 64-(.-foo)\n.size foo,{size}\n"
            )
        },
        |size| vec![("foo", size), ("alias", 0), ("other", 0)],
    );
}

#[test]
fn relaxed_symbol_size_repairs_use_output_coordinates() {
    // The call contracts from eight bytes to four. Keep symbol values
    // and relocation windows fixed while changing code and st_size.
    size_edits(
        "riscv64-linux-gnu",
        &[],
        |step, size| {
            format!(
                ".option nopic\n.text\n.globl foo\n.type foo,@function\n\
                 foo: call foo\n.space 32-(.-foo)\n.globl bar\nbar: .byte {step}\n\
                 .space 64-(.-foo)\n.size foo,{size}\n.size bar,{}\n",
                size - 28
            )
        },
        |size| vec![("foo", size - 4), ("bar", size - 28)],
    );
}

#[test]
fn an_indirect_function_named_by_its_stub_keeps_size_zero() {
    // Taking the address of `pick` makes its symbol a function of size zero at the stub.
    let temp = fixture();
    let dir = temp.path();
    let shared = ["-shared", "-Bsymbolic"];
    for output in [&["-static"][..], &["-pie"], &shared] {
        let mut args = vec!["--no-fork", "--threads=1", "--stats", "--incremental", "-e", "foo", "entry.o"];
        args.extend(output);
        for (step, size) in [8, 12, 8].into_iter().enumerate() {
            let source = format!(
                ".text\n.globl foo\nfoo: lea pick(%rip),%rax; ret\n.globl pick\n.type pick,@gnu_indirect_function\n\
                 pick: lea foo(%rip),%rax; ret\n.fill {size}-(.-pick),1,0x90\n.size pick,{size}\n"
            );
            compile(dir, "x86_64-linux-gnu", "entry", &source, false);
            let log = link(dir, &args, false);
            assert!(step == 0 || log.contains("patch-link:"), "{log}");
            fresh_equal(dir, &args);
        }
    }
}
