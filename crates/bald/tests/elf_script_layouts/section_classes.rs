//! LLD section classes: members that spill to a later region keep working, and
//! classes work beside other scripts and `--defsym`.
#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;

use super::target_harness::{Personality, TARGETS, check_output, each_target};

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

/// Calls between regions out of a branch's reach need thunks, whose room can
/// make more members spill. Thunks went where their callers were before the
/// spill: links failed ("aarch64 branch changed its section or symbol during
/// thunk layout", "region `R0` overflowed"), or their programs crashed. Code that
/// spilled behind the read-only data of another class was not executable.
#[test]
fn spilled_members_reach_each_other_through_thunks() {
    let mut source = String::from(
        "typedef unsigned long U; void _start(void);
         #define F(n, call) __attribute__((noinline, section(\".text.f\" #n))) U f##n(U a) { \\
             __asm__(\"\" : \"+r\"(a)); a = a * 3 + n; call; __asm__(\"\" : \"+r\"(a)); return a ^ n; }
         F(0, ) F(1, a += f0(a)) F(2, a += f1(a)) F(3, a += f0(a) + f2(a)) F(4, a += f3(a)) F(5, a += f1(a) + f4(a))
         __attribute__((section(\".rodata.t\"))) const volatile U table[2] = {5, 7};\n",
    );
    source.push_str(
        "__attribute__((section(\".start\"))) void _start(void) {
             U bad = f5(1) + f3(2) + f0(3) + table[1] != 0x1102;
             register U nr __asm__(\"x8\") = 93;
             register U code __asm__(\"x0\") = bad;
             __asm__ volatile(\"svc 0\" : : \"r\"(code), \"r\"(nr)); __builtin_unreachable(); }\n",
    );
    for near in [0x20, 0x40, 0x60, 0x80, 0xa0, 0xc0, 0x100, 0x140, 0x1000] {
        let script = format!(
            "ENTRY(_start) MEMORY {{ s : ORIGIN = 0x300000, LENGTH = 0x1000 r0 : ORIGIN = 0x400000, LENGTH = {near}
             r1 : ORIGIN = 0x9400000, LENGTH = {near} r2 : ORIGIN = 0x12400000, LENGTH = 0x10000 }}
             SECTIONS {{ .start : {{ *(.start) }} >s CLASS(code) {{ *(.text.f*) }}
             .t0 : {{ CLASS(code) }} >r0 CLASS(data) {{ *(.rodata.t) }} .t1 : {{ CLASS(data) CLASS(code) }} >r1 .t2 : {{ CLASS(code) *(.text) }} >r2
             /DISCARD/ : {{ *(.comment .note* .eh_frame) }} }}"
        );
        for option in ["-Wl,-O1", "-Wl,--fix-cortex-a53-843419", "-Wl,--emit-relocs"] {
            let args =
                ["-O1", "-static", "-nostdlib", "-ffreestanding", "-fno-pic", "-no-pie", option, "-T", "s.ld", "a.c"];
            check_output(&TARGETS[1..2], Personality::Lld, &[("a.c", &source), ("s.ld", &script)], &args, "");
        }
    }
}

/// Calls `hot`, reads `table`, and exits with 0 when `CHECK` holds too.
const SELF_CHECKING: &str = r#"
    extern const char a[], b[];
    __attribute__((section(".text.hot"), noinline)) int hot(int x) { __asm__("" : "+r"(x)); return x + 1; }
    __attribute__((section(".data.table"))) volatile int table = 41;
    __attribute__((section(".text.start"))) void _start(void) {
        long bad = !(hot(table) == 42 && (CHECK));
        __asm__ volatile("syscall" : : "a"(60L), "D"(bad));
        __builtin_unreachable();
    }"#;

fn check_classes(script: &str, check: &str) {
    let check = format!("-DCHECK={check}");
    let args = ["-O1", "-static", "-nostdlib", "-ffreestanding", "-fno-pic", "-no-pie", &check, "-T", "s.ld", "a.c"];
    let files = [("a.c", SELF_CHECKING), ("s.ld", script)];
    check_output(&TARGETS[..1], Personality::Lld, &files, &args, "");
}

/// An output that only lists a class was dropped when a pattern of the script
/// also matches its name, as `.text` with `*(.text .text.*)`: code spilled to
/// it was at address 0, and the data the script writes there vanished.
#[test]
fn class_outputs_named_like_their_members_stay() {
    for spill in [".text", ".text.slow", ".slow"] {
        for near in [1, 16, 4096] {
            check_classes(
                &format!(
                    "ENTRY(_start) MEMORY {{ FAST : ORIGIN = 0x400000, LENGTH = {near} SLOW : ORIGIN = 0x500000, LENGTH = 1M }}
                     SECTIONS {{ CLASS(code) {{ *(.text .text.*) }} .fast : {{ CLASS(code) }} >FAST
                     {spill} : {{ a = .; CLASS(code) }} >SLOW .data ALIGN(0x1000) : {{ *(.data .data.*) }} >SLOW
                     /DISCARD/ : {{ *(.comment .note* .eh_frame) }} }}"
                ),
                "(long)a == 0x500000",
            );
        }
    }
    check_classes(
        "ENTRY(_start) SECTIONS { . = 0x400000 + SIZEOF_HEADERS; CLASS(tables) { *(.data.table*) }
         .text : { *(.text*) } . = ALIGN(0x1000); .ram : { CLASS(tables) }
         .data.tables : { CLASS(tables) a = .; LONG(0x12345678) } }",
        "*(const int *)a == 0x12345678",
    );
}

/// `OVERWRITE_SECTIONS` beside classes failed with "script input-spec rank 2
/// has no command". Its patterns are tried in the order written there, not
/// in that of the descriptions they replace: `.text.hot` came out empty.
#[test]
fn overwrite_sections_patterns_match_in_their_own_order() {
    const MAIN: &str = "ENTRY(_start) SECTIONS { . = 0x400000 + SIZEOF_HEADERS; CLASS";
    const DATA: &str = ". = ALIGN(0x1000); .data : { *(.data .data.*) } }";
    check_classes(
        &format!(
            "{MAIN}(hot) {{ *(.text.hot) }} .text : {{ CLASS(hot) *(.text .text.*) }} {DATA}
             OVERWRITE_SECTIONS {{ .data : {{ a = .; *(.data .data.*) b = .; }} }}"
        ),
        "(long)a <= (long)&table && (long)&table < (long)b",
    );
    for described in ["", ".text.hot : { *(.text.hot) }"] {
        for before in ["", described] {
            let after = if before.is_empty() { described } else { "" };
            check_classes(
                &format!(
                    "ENTRY(_start) SECTIONS {{ . = 0x400000 + SIZEOF_HEADERS; {before} .text : {{ *(.text .text.*) }} {after} {DATA}
                     OVERWRITE_SECTIONS {{ .text.hot : {{ a = .; *(.text.hot) b = .; }} .text : {{ *(.text .text.*) }} }}"
                ),
                "(long)a <= (long)hot && (long)hot < (long)b",
            );
        }
    }
}

/// A class that no output lists is an error only when it has members.
#[test]
fn unlisted_classes_may_be_empty() {
    let script = |pattern| {
        format!(
            "ENTRY(_start) SECTIONS {{ . = 0x400000 + SIZEOF_HEADERS; CLASS(none) {{ *({pattern}) }}
             .text : {{ *(.text .text.*) }} . = ALIGN(0x1000); .data : {{ *(.data .data.*) }} }}"
        )
    };
    check_classes(&script(".absent"), "1");
    let files = [("a.c", SELF_CHECKING), ("s.ld", &script(".text.hot"))];
    let args = ["-static", "-nostdlib", "-no-pie", "-DCHECK=1", "-T", "s.ld", "a.c"];
    each_target(&TARGETS[..1], Personality::Lld, &files, &args, |_, reference, bald| {
        assert!(reference.is_none_or(|r| r.is_err_and(|e| e.contains("unreferenced"))));
        assert!(bald.is_err_and(|e| e.contains("section class 'none' is unreferenced")));
    });
}
