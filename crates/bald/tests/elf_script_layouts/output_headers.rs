#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host};
use bald_test_support_base::elf_tools::readelf_stdout;

const START: &str = ".globl _start\n_start: nop\n.section .note.GNU-stack,\"\",@progbits\n";

fn section<'a>(headers: &'a str, name: &str) -> Vec<&'a str> {
    headers
        .lines()
        .filter_map(|line| line.split_once(']'))
        .map(|(_, row)| row.split_whitespace().collect::<Vec<_>>())
        .find(|fields| fields.first() == Some(&name))
        .unwrap_or_else(|| panic!("missing {name} in {headers}"))
}

#[test]
fn gnu_readonly_reservation_preserves_text_permissions() {
    if !elf_x86_64_host() {
        return;
    }
    let mut t = TestDir::new();
    t.compile("start.s", START, &[]);
    let script = t.path("reserve.ld");
    for (attr, flags, load) in [("(READONLY)", "A", " R E "), ("", "WA", " RWE ")] {
        std::fs::write(
            &script,
            format!("SECTIONS {{ . = 0x400000; .text : {{ *(.text) }} .reserve {attr} : {{ . += 8; }} }}"),
        )
        .unwrap();
        for mode in ["-static", "-r"] {
            let file = t.link_ok(&["-flavor", "ld.bfd", mode, "-T", script.to_str().unwrap()]);
            let headers = readelf_stdout(&["-SW"], &file);
            let row = section(&headers, ".reserve");
            assert_eq!(row[1], "NOBITS", "{headers}");
            assert_eq!(row[6], flags, "{headers}");
            if mode == "-static" {
                let ph = readelf_stdout(&["-lW"], &file);
                assert!(ph.lines().any(|line| line.trim_start().starts_with("LOAD") && line.contains(load)), "{ph}");
            }
        }
    }
}

#[test]
fn lld_nonallocated_sections_keep_input_types() {
    if !elf_x86_64_host() {
        return;
    }
    let mut t = TestDir::new();
    t.compile("start.s", START, &[]);
    t.compile(
        "typed.s",
        r#"
.bss
.space 4096
.section .zero,"aw",@nobits
.space 8
.data
.long 1
.section .note.example,"a",@note
.long 4,4,1
.asciz "XYZ"
.long 0x123
.section .init_array,"aw",@init_array
.quad 0
.section .note.GNU-stack,"",@progbits
"#,
        &[],
    );
    let script = t.path("types.ld");
    for attr in ["INFO", "COPY", "OVERLAY"] {
        std::fs::write(
            &script,
            format!(
                "SECTIONS {{ . = 0x400000; .text : {{ *(.text) }}
            .reserve ({attr}) : {{ *(.bss) }}
            .mixed ({attr}) : {{ *(.zero) *(.data) }}
            .meta ({attr}) : {{ *(.note.example) }}
            .callbacks ({attr}) : {{ *(.init_array) }} }}"
            ),
        )
        .unwrap();
        for mode in ["-static", "-r"] {
            let file = t.link_ok(&["-flavor", "ld.lld", mode, "-T", script.to_str().unwrap()]);
            let headers = readelf_stdout(&["-SW"], &file);
            for (name, ty) in
                [(".reserve", "NOBITS"), (".mixed", "PROGBITS"), (".meta", "NOTE"), (".callbacks", "INIT_ARRAY")]
            {
                let row = section(&headers, name);
                assert_eq!(row[1], ty, "{headers}");
                assert!(!row[6].contains('A'), "{headers}");
            }
            assert_eq!(section(&headers, ".callbacks")[5], "08", "{headers}");
        }
    }
}

/// A writable LOAD on the entry page would replace the executable mapping.
#[test]
fn ppc32_got2_orphan_shares_the_data_load() {
    use bald_test_support_base::elf_tools::{available, clang_object, tools_available};

    if !tools_available(&["clang", "readelf"]) {
        return;
    }
    let mut t = TestDir::new();
    let obj = clang_object(
        &t.path("start.s"),
        ".globl _start\n_start:\n li 3,42\n li 0,1\n sc\n.section .got2,\"aw\",@progbits\n.long 1\n.data\n.long 2\n",
        &["--target=powerpc-linux-gnu"],
    );
    t.objects.push(obj);
    let script = t.path("layout.ld");
    std::fs::write(&script, "SECTIONS { . = 0x10000; .text : { *(.text) } . = 0x48000; .data : { *(.data) } }")
        .unwrap();
    let file = t.link_ok(&["-flavor", "ld.lld", "-static", "-T", script.to_str().unwrap()]);
    let headers = readelf_stdout(&["-lW"], &file);
    assert!(headers.contains(".data .got2"), "{headers}");
    assert!(!headers.contains("GNU_RELRO"), "{headers}");
    if available("qemu-ppc") {
        let status = std::process::Command::new("qemu-ppc").arg(file).status().unwrap();
        assert_eq!(status.code(), Some(42));
    }
}
