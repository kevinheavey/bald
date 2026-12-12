#![cfg(target_os = "linux")]
use crate::target_harness::check_gnu_output;

/// GNU ld 2.44 links `SECTIONS { .hooks : { . = ALIGN(64); __hooks_start = .;
/// KEEP(*(.hooks)) __hooks_end = .; } } INSERT AFTER .init_array;` into a PIE
/// when no object contributes a `.hooks` entry (the feature is configured out):
/// the section stays as an empty RELRO section and the program prints `hooks=0`
/// (x86-64, AArch64, RISC-V 64; also `-z now`, `-static`, `-static-pie`, and
/// `INSERT BEFORE .got` / `BEFORE .dynamic` / `AFTER .data.rel.ro`).
#[test]
fn gnu_empty_relro_insert_section_with_a_leading_align_links() {
    let main = "#include <stdio.h>\ntypedef void (*hook)(void);\nextern hook __hooks_start[], __hooks_end[];\n\
        int main(void) {\n  int n = 0;\n  for (hook *p = __hooks_start; p < __hooks_end; p++) { (*p)(); n++; }\n\
        \x20 printf(\"hooks=%d\\n\", n);\n  return 0;\n}\n";
    let script = "SECTIONS { .hooks : { . = ALIGN(64); __hooks_start = .; KEEP(*(.hooks)) __hooks_end = .; } } \
        INSERT AFTER .init_array;\n";
    check_gnu_output(
        &[("e.c", main), ("hooks.ld", script)],
        &["-pie", "e.c", "-Wl,-T,hooks.ld"],
        "rc=Some(0) hooks=0\n",
        "links and prints hooks=0",
    );
}

/// GNU ld 2.44 places an orphan input section into the script's output section
/// of the same name (`ldlang` finds the existing output statement before any
/// orphan placement), so the plain `hooks` entry joins the sorted `hooks`
/// output section after `hooks.1` and `hooks.2`, the
/// `__start_hooks`..`__stop_hooks` bounds cover all three, and the program
/// prints `h1 h2 h0` (x86-64, AArch64, RISC-V 64; `-pie` and `-static`). With
/// the same section in a full `-T` script bald merges it too; LLD 23 also
/// merges it. (The ld.lld personality merges the non-empty case; when the
/// script's own patterns match nothing it also puts the orphan elsewhere.)
#[test]
fn gnu_orphan_joins_the_insert_section_of_its_own_name() {
    let source = "#include <stdio.h>\ntypedef void (*hook)(void);\n\
        static void h0(void) { puts(\"h0\"); }\nstatic void h1(void) { puts(\"h1\"); }\n\
        static void h2(void) { puts(\"h2\"); }\n\
        __attribute__((section(\"hooks.1\"), used)) static hook a1 = h1;\n\
        __attribute__((section(\"hooks.2\"), used)) static hook a2 = h2;\n\
        __attribute__((section(\"hooks\"), used)) static hook a0 = h0;\n\
        extern hook __start_hooks[], __stop_hooks[];\n\
        int main(void) { for (hook *p = __start_hooks; p < __stop_hooks; p++) (*p)(); return 0; }\n";
    let script = "SECTIONS { hooks : { KEEP(*(SORT(hooks.*))) } } INSERT AFTER .data;\n";
    check_gnu_output(
        &[("p.c", source), ("p.ld", script)],
        &["-pie", "p.c", "-Wl,-T,p.ld"],
        "rc=Some(0) h1\nh2\nh0\n",
        "runs h1 h2 h0",
    );
}

/// GNU ld 2.44 removes an output section that ends up empty (no bytes, no
/// `KEEP`, no assignment) before mapping sections to segments, whatever its
/// input flags: with `SECTIONS { .tls_hooks : { *(.tls_hooks) } } INSERT AFTER
/// .data;` and only `__thread char tls_hooks_start[0]` in `.tls_hooks` (flags
/// `WAT`), it links on x86-64, AArch64 and RISC-V 64 (`-pie`, `-no-pie`,
/// `-static`) and the program prints `3 1`; the same holds with the section in
/// a full `-T` copy of the built-in script.
#[test]
fn gnu_empty_tls_script_section_is_removed_before_the_tls_adjacency_check() {
    let source = "#include <stdio.h>\n\
        __attribute__((section(\".tls_hooks\"), used)) __thread char tls_hooks_start[0];\n\
        __thread int tv = 3;\nint counter = 1;\n\
        int main(void) { printf(\"%d %d\\n\", tv, counter); return 0; }\n";
    let script = "SECTIONS { .tls_hooks : { *(.tls_hooks) } } INSERT AFTER .data;\n";
    check_gnu_output(
        &[("t.c", source), ("t.ld", script)],
        &["-pie", "t.c", "-Wl,-T,t.ld"],
        "rc=Some(0) 3 1\n",
        "links and prints `3 1`",
    );
}
