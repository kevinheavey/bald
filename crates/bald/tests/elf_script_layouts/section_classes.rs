//! LLD section classes: members that spill to a later region keep working, and
//! classes work beside other scripts and `--defsym`.
#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;

/// Exits with 42 when the spilled code runs, and finds its strings and data.
const PROGRAM: &str = r#".globl _start
.section .text.start,"ax"
_start: call check
mov %eax, %edi
mov $60, %eax
syscall
.section .text.check,"ax"
.globl check
check: movzbl word(%rip), %eax
add number(%rip), %eax
mov $spilled, %ecx
cmp seen(%rip), %rcx
je 1f
xor %eax, %eax
1: ret
.section .rodata.pad,"a"
.fill 0x18,1,1
.section .rodata.str1.1,"aMS",@progbits,1
.asciz "the first string"
word: .asciz "\012 second"
.section .rodata.number,"a"
.globl spilled
spilled:
number: .long 32
.section .seen,"a"
.quad seen_by_script
.set seen, .seen
.section .note.GNU-stack,"",@progbits
"#;

/// Code, merged strings and data all leave the regions they do not fit in.
/// The output that got the code was not executable, merged strings never
/// moved ("region `r1` overflowed"), and a script expression kept reading the
/// address that a symbol had before.
#[test]
fn spilled_members_still_run() {
    for r1 in [0x10, 0x18, 0x20, 0x30, 0x40, 0x100] {
        let Some(mut t) = TestDir::x86_64_quiet() else { return };
        t.add_source("a.s", PROGRAM);
        let script = t.write(
            "s.ld",
            format!(
                "MEMORY {{ h : ORIGIN = 0x400000, LENGTH = 0x1000 r1 : ORIGIN = 0x410000, LENGTH = {r1}
                 r2 : ORIGIN = 0x420000, LENGTH = 0x1000 x1 : ORIGIN = 0x430000, LENGTH = 0x18
                 x2 : ORIGIN = 0x440000, LENGTH = 0x1000 }}
                 SECTIONS {{ . = 0x400000 + SIZEOF_HEADERS; .seen : {{ *(.seen) }} >h
                 CLASS(ro) {{ *(.rodata.*) }} CLASS(code) {{ *(.text.*) }}
                 .ro1 : {{ CLASS(ro) }} >r1 .ro2 : {{ CLASS(ro) }} >r2
                 .tx1 : {{ CLASS(code) }} >x1 .tx2 : {{ CLASS(code) }} >x2
                 seen_by_script = spilled; }}"
            ),
        );
        let (image, output) = t.link(&["-flavor", "ld.lld", "-T", script.to_str().unwrap()]);
        assert!(output.status.success(), "{r1:#x}: {}", String::from_utf8_lossy(&output.stderr));
        let sections = readelf_stdout(&["-SW"], &image);
        let flags = |name: &str| {
            let line = sections.lines().find(|line| line.contains(&format!("] {name} "))).expect(name);
            line.split_whitespace().rev().nth(3).unwrap().to_owned()
        };
        assert_eq!([flags(".tx1"), flags(".tx2")], ["AX", "AX"], "{sections}");
        let status = std::process::Command::new(&image).status().unwrap();
        assert_eq!(status.code(), Some(42), "{r1:#x}: {sections}");
    }
}

/// Anything that adds commands to the script renumbered its patterns, but not
/// the classes': members went to the wrong output or crashed the link. Results
/// are those of LLD 23.1.5.
#[test]
fn classes_keep_their_members_beside_other_commands() {
    const MAIN: &str = "SECTIONS { .first 0x1000 : { *(.first) } CLASS(k) { *(.k.*) } CLASS(l) { *(.l) }
        .a 0x2000 : { *(.a) CLASS(k) } .b 0x3000 : { CLASS(l) *(.b) } }";
    let source: String = [".first", ".a", ".b", ".k.1", ".k.2", ".l", ".late"]
        .iter()
        .map(|name| format!(".section {name},\"a\"\n.quad 1\n"))
        .collect();
    let overwrite = format!("{MAIN} OVERWRITE_SECTIONS {{ .late : {{ *(.late) }} }}");
    for (script, extra, late) in [
        (MAIN, None, None),
        (MAIN, Some(("--defsym=x=1", "")), None),
        (MAIN, Some(("-T", "SECTIONS { .z 0x5000 : { *(.late) *(.k.*) } }")), Some((".z", 0x5000))),
        (MAIN, Some(("", "SECTIONS { .z 0x5000 : { *(.late) *(.k.*) } }")), Some((".z", 0x5000))),
        (overwrite.as_str(), None, None),
    ] {
        let Some(mut t) = TestDir::x86_64_quiet() else { return };
        t.add_source("a.s", &source);
        let script = t.write("s.ld", script);
        let mut args = vec!["-flavor".to_owned(), "ld.lld".into(), "-T".into(), script.to_str().unwrap().into()];
        if let Some((option, second)) = extra {
            args.extend((!option.is_empty()).then(|| option.to_owned()));
            if !second.is_empty() {
                args.push(t.write("second.ld", second).to_str().unwrap().into());
            }
        }
        let (image, output) = t.link(&args.iter().map(String::as_str).collect::<Vec<_>>());
        assert!(output.status.success(), "{extra:?}: {}", String::from_utf8_lossy(&output.stderr));
        let table = readelf_stdout(&["-SW"], &image);
        let at = |name: &str| {
            let fields: Vec<_> = table
                .lines()
                .filter_map(|line| Some(line.split_once("] ")?.1.split_whitespace().collect::<Vec<_>>()))
                .find(|fields| fields.first() == Some(&name))
                .expect(name);
            let hex = |field: &str| u64::from_str_radix(field, 16).unwrap();
            (hex(fields[2]), hex(fields[4]))
        };
        assert_eq!([at(".first"), at(".a"), at(".b")], [(0x1000, 8), (0x2000, 24), (0x3000, 16)], "{extra:?}: {table}");
        if let Some((name, address)) = late {
            assert_eq!(at(name), (address, 8), "{table}");
        }
    }
}
