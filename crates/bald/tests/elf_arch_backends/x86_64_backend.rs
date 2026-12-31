#![cfg(target_os = "linux")]
use crate::support::{function_bytes, link, tool};
use bald_test_support_drivers::{CheckedCommand, scratch_dir, write_fixture};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn assemble(dir: &Path, name: &str, source: &str) -> PathBuf {
    let src =
        write_fixture(dir.join(format!("{name}.s")), format!("{source}\n.section .note.GNU-stack,\"\",@progbits\n"));
    let obj = dir.join(format!("{name}.o"));
    Command::new("as").arg("--64").arg(&src).arg("-o").arg(&obj).checked_output();
    obj
}

fn linked_as(dir: &Path, personality: &str, args: &[&str]) -> Output {
    let out = link(dir, personality, args);
    assert!(out.status.success(), "bald as {personality} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    out
}

/// A run of PC-relative fields can end at another relocation on the
/// same bytes. Complete the run in order and resume at the first
/// unhandled field, including when that field is out of range.
#[test]
fn pc_relative_prefix_preserves_overlap_and_reports_the_first_bad_field() {
    let dir = &scratch_dir();
    assemble(
        dir,
        "mixed",
        "
.text
.globl _start, target
.type target,@function
_start:
    .reloc ., R_X86_64_PLT32, target-4
    .long 0
    .reloc ., R_X86_64_PC32, target+7
    .long 0
    .reloc .-2, R_X86_64_16, small
    .reloc ., R_X86_64_PC32, target-2
    .long 0
target:
    ret
",
    );
    assemble(dir, "small", ".globl small\n.set small, 0x1327");
    assemble(
        dir,
        "far",
        "
.text
.globl _start, target
_start:
    .reloc ., R_X86_64_PC32, target-4
    .long 0
    .reloc ., R_X86_64_PC32, target+0x80000000
    .long 0
target:
    ret
",
    );
    for personality in ["ld", "ld.lld"] {
        linked_as(dir, personality, &["mixed.o", "small.o", "-o", "mixed"]);
        // Displacements 8, 15 and 2. The halfword overwrites the high
        // two bytes of the second displacement.
        let dump = tool("readelf", &["-x", ".text"], &dir.join("mixed"));
        assert!(dump.contains("08000000 0f002713 02000000 c3"), "{personality}\n{dump}");
        let out = link(dir, personality, &["far.o", "-o", "far"]);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success());
        assert!(stderr.contains("R_X86_64_PC32") && stderr.contains("out of range"), "{personality}\n{stderr}");
    }
}

/// GNU ld 2.44 (`elf_x86_64_convert_load_reloc`) and LLD 23
/// (`X86_64::relaxGot`) relax an `R_X86_64_REX_GOTPCRELX` (and the APX
/// `R_X86_64_CODE_4_GOTPCRELX`) whose REX prefix lacks `REX.W` — a 32-bit
/// operation on `%r8d`-`%r15d` — exactly like the non-REX and REX.W forms:
/// `movl foo@GOTPCREL(%rip), %r9d` becomes `lea foo(%rip), %r9d`
/// (`44 8d 0d`) in a PIE, and outside PIC `subl`/`testl` become
/// `subl $foo, %r11d` (`41 81 eb`) / `testl $foo, %r10d` (`41 f7 c2`).
#[test]
fn a34_x86_64_01_rex_gotpcrelx_without_rex_w_is_relaxed() {
    let dir = &scratch_dir();
    assemble(
        dir,
        "a",
        ".globl _start\n_start:\n movl foo@GOTPCREL(%rip), %r9d\n ret\n.data\n.globl foo\nfoo: .quad 0\n",
    );
    assemble(
        dir,
        "b",
        ".globl _start\n_start:\n subl foo@GOTPCREL(%rip), %r11d\n ret\n.data\n.globl foo\nfoo: .quad 0\n",
    );
    for personality in ["ld", "ld.lld"] {
        linked_as(dir, personality, &["-pie", "a.o", "-o", "pie"]);
        let code = function_bytes(&dir.join("pie"), "_start");
        assert!(code[0].starts_with("44 8d 0d"), "{personality} -pie: {code:?}");
        let relocs = tool("readelf", &["-rW"], &dir.join("pie"));
        assert!(!relocs.contains("R_X86_64_RELATIVE"), "{personality} -pie:\n{relocs}");
        linked_as(dir, personality, &["b.o", "-o", "exe"]);
        let code = function_bytes(&dir.join("exe"), "_start");
        assert!(code[0].starts_with("41 81 eb"), "{personality}: {code:?}");
    }
}

/// GNU ld 2.44 and 2.42 print "type and size of dynamic symbol `x' are not
/// defined" only for a *defined* untyped zero-sized dynamic symbol; a shared
/// library's ordinary undefined references (`call foo@PLT`, GOT loads, data
/// words, undefined weak names — and gcc's own `__gmon_start__`,
/// `__cxa_finalize`, `_ITM_*TMCloneTable` in every `gcc -shared` link) get no
/// warning, and `--fatal-warnings` links.
#[test]
fn a34_x86_64_02_gnu_shared_undefined_references_do_not_warn_about_type_and_size() {
    let dir = &scratch_dir();
    assemble(
        dir,
        "a",
        ".text\n.globl f\nf: call foo@PLT\n mov bar@GOTPCREL(%rip), %rax\n ret\n.weak w\n.data\n.quad w\n",
    );
    let out = link(dir, "ld", &["-shared", "--fatal-warnings", "a.o", "-o", "liba.so"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success() && !stderr.contains("type and size"), "{stderr}");
}

/// The same PC32 and PLT32 run can mix calls bound to the image,
/// IFUNCs that require a resolver and a call through the dynamic linker.
#[test]
fn pc_relative_calls_keep_local_and_global_ifunc_slots() {
    let dir = &scratch_dir();
    assemble(dir, "lib", ".globl outside\n.type outside,@function\noutside: ret");
    assemble(
        dir,
        "calls",
        "
.text
.globl _start, regular, global_resolver
.hidden regular, global_resolver
.type regular,@function
.type local_resolver,@gnu_indirect_function
.type global_resolver,@gnu_indirect_function
_start:
    call regular@PLT
    lea regular(%rip), %rax
    call local_resolver@PLT
    lea local_resolver(%rip), %rax
    call global_resolver@PLT
    lea global_resolver(%rip), %rax
    call outside@PLT
    ret
regular: ret
local_resolver: lea regular(%rip), %rax
    ret
global_resolver: lea regular(%rip), %rax
    ret
",
    );
    for driver in ["ld", "ld.lld"] {
        linked_as(dir, driver, &["-shared", "lib.o", "-o", "lib.so"]);
        linked_as(dir, driver, &["-pie", "calls.o", "lib.so", "-o", "out"]);
        let relocs = tool("readelf", &["-rW"], &dir.join("out"));
        assert_eq!(relocs.matches("R_X86_64_IRELATIVE").count(), 2, "{driver}: {relocs}");
        assert_eq!(relocs.matches("R_X86_64_JUMP_SLOT").count(), 1, "{driver}: {relocs}");
        assert!(relocs.contains("outside") && !relocs.contains("regular"), "{driver}: {relocs}");
    }
}

/// GNU ld 2.44 links an `-shared -Bsymbolic` (or
/// `-Bsymbolic-functions`) library whose code takes a global IFUNC's address
/// PC-relatively (`lea gi(%rip), %rax`, `R_X86_64_PC32`): `-Bsymbolic` binds
/// the IFUNC locally, so the reference is the IFUNC's PLT entry (GNU keeps
/// its `JUMP_SLOT gi`/`R_X86_64_64 gi` records, as bald does). LLD 23 links
/// it under `-Bsymbolic` too, and bald's ld.lld personality agrees.
#[test]
fn a34_x86_64_03_gnu_bsymbolic_pc32_to_a_global_ifunc_links() {
    let dir = &scratch_dir();
    assemble(
        dir,
        "a",
        ".globl _start, gi\n.text\n.type gi,@gnu_indirect_function\ngi: lea impl(%rip), %rax\n ret\nimpl: ret\n\
         _start:\n call gi@PLT\n lea gi(%rip), %rax\n ret\n",
    );
    for symbolic in ["-Bsymbolic", "-Bsymbolic-functions"] {
        linked_as(dir, "ld", &["-shared", symbolic, "a.o", "-o", "liba.so"]);
    }
}

/// GNU ld 2.44 (`elf_x86_64_relocate_section` /
/// `_bfd_x86_elf_link_report_relative_reloc`) reports every relative
/// dynamic relocation it writes, not only data words: a GOT slot's
/// `R_X86_64_RELATIVE` ("R_X86_64_RELATIVE (offset: 0x2fe0, ...) against
/// 'foo' for section '.text' in g.o") and each `R_X86_64_IRELATIVE` (data
/// words naming an IFUNC, and `.rela.plt` slots).
#[test]
fn a34_x86_64_04_report_relative_reloc_lists_got_slots_and_irelative() {
    let dir = &scratch_dir();
    assemble(
        dir,
        "g",
        ".globl _start\n_start: mov foo@GOTPCREL(%rip), %rax\n call li@PLT\n ret\n\
         .type li,@gnu_indirect_function\nli: ret\n.data\nfoo: .quad 0\n.quad li\n",
    );
    let out = linked_as(dir, "ld", &["-pie", "--no-relax", "-z", "report-relative-reloc", "g.o", "-o", "g"]);
    let report = String::from_utf8_lossy(&out.stderr);
    assert!(report.contains("R_X86_64_RELATIVE") && report.contains("'foo'"), "{report}");
    assert!(report.contains("R_X86_64_IRELATIVE") && report.contains("'li'"), "{report}");
}

/// GNU ld 2.44 and 2.42 size the x86-64 `.got.plt` away when no PLT entry, GOT
/// slot or `_GLOBAL_OFFSET_TABLE_` reference survives: a static link whose only
/// GOT-type references are `R_X86_64_GOTPCRELX`/ `REX_GOTPCRELX` loads and
/// calls that were all relaxed (`mov $foo`, `addr32 call foo`) has no `.got`,
/// no `.got.plt`, no `_GLOBAL_OFFSET_TABLE_` and two `LOAD` segments.
#[test]
fn a34_x86_64_05_gnu_fully_relaxed_gotpcrelx_link_has_no_got_plt() {
    let dir = &scratch_dir();
    assemble(dir, "a", ".globl _start\n_start: mov foo@GOTPCREL(%rip), %rax\n call *foo@GOTPCREL(%rip)\n ret\n");
    assemble(dir, "b", ".globl foo\nfoo: ret\n");
    linked_as(dir, "ld", &["a.o", "b.o", "-o", "out"]);
    let sections = tool("readelf", &["-SW"], &dir.join("out"));
    assert!(!sections.contains(".got"), "{sections}");
    let code = function_bytes(&dir.join("out"), "_start");
    assert!(code[0].starts_with("48 c7 c0"), "{code:?}");
}

/// GNU ld 2.44 links a GOT load of a symbol defined by an
/// expression (`--defsym ab=_start+16`, or `ab = _start + 16;` in an
/// implicit script) and relaxes it (`mov $0x401010, %rax`); LLD 23 and
/// bald's ld.lld mode link it too.
#[test]
fn a34_x86_64_06_gnu_gotpcrel_to_an_expression_symbol_links() {
    let dir = &scratch_dir();
    assemble(dir, "a", ".globl _start\n_start:\n mov ab@GOTPCREL(%rip), %rax\n ret\n");
    linked_as(dir, "ld", &["a.o", "--defsym", "ab=_start+16", "-o", "out"]);
    let code = function_bytes(&dir.join("out"), "_start");
    assert_eq!(code[0], "48 c7 c0 10 10 40 00", "{code:?}");
}

/// A non-PIC `mov sym@GOTPCREL(%rip), %rax` (`R_X86_64_REX_GOTPCRELX`) may
/// become `mov $sym, %rax` only when the address fits the sign-extended
/// 32-bit immediate. With `-Ttext=0x80000000` the hidden `target` lies above
/// 2 GiB: LLD 23 writes `lea target(%rip), %rax`, and GNU ld 2.44 refuses the
/// link ("failed to convert GOTPCREL relocation; relink with --no-relax"),
/// so LLD and the program's own check (the load must equal
/// `movabs $target`) are the reference. From Wild's
/// `gotpcrelx-immediate-range/high-address`.
#[test]
fn a34_x86_64_07_gotpcrelx_mov_above_2gib_is_not_a_sign_extended_immediate() {
    let dir = &scratch_dir();
    let source = ".globl _start\n_start:\n movabs $target, %rdx\n mov target@GOTPCREL(%rip), %rax\n cmp %rdx, %rax\n \
                  jne failed\n mov $42, %edi\n jmp exit\nfailed:\n mov $43, %edi\nexit:\n mov $60, %eax\n syscall\n\
                  .hidden target\n.data\ntarget: .quad 42\n";
    assemble(dir, "a", source);
    let mut linkers: Vec<(&str, Option<&str>)> = vec![("ld", None), ("ld.lld", None)];
    if bald_test_support_base::tool_runs("ld.lld") {
        linkers.push(("LLD", Some("ld.lld")));
    }
    for (name, reference) in linkers {
        let output = format!("out-{name}");
        let args = ["-static", "-Ttext=0x80000000", "a.o", "-o", &output];
        match reference {
            Some(lld) => {
                Command::new(lld).current_dir(dir).args(args).checked_output();
            }
            None => {
                linked_as(dir, name, &args);
            }
        }
        let image = dir.join(&output);
        let load = &function_bytes(&image, "_start")[1];
        assert!(load.starts_with("48 8d 05") || load.starts_with("48 8b 05"), "{name}: the load became {load}");
        let status = Command::new(&image).status().unwrap();
        assert_eq!(status.code(), Some(42), "{name}: the load does not give target's address");
    }
}

/// An APX `lea sym@TLSDESC(%rip), %r16` (`R_X86_64_CODE_4_GOTPC32_TLSDESC`)
/// and its `call *sym@TLSCALL(%rax)`, as GNU ld 2.44 links them: in an
/// executable a shared library's variable becomes initial-exec (`mov
/// disp(%rip), %r16` from a `R_X86_64_TPOFF64` slot, the call a two-byte
/// nop), the executable's own one local-exec (`mov $-8, %r16`), and a shared
/// library keeps the descriptor (`R_X86_64_TLSDESC`). From Wild's
/// `tlsdesc-apx-initial-exec`.
#[test]
fn a34_x86_64_08_apx_tlsdesc_relaxes_as_gnu_ld_does() {
    let dir = &scratch_dir();
    let code =
        ".globl _start\n_start:\n lea tlsvar@TLSDESC(%rip), %r16\n mov %r16, %rax\n call *tlsvar@TLSCALL(%rax)\n ret\n";
    let data = ".section .tdata,\"awT\",@progbits\n.globl tlsvar\n.type tlsvar, @tls_object\ntlsvar: .quad 42\n";
    let source = dir.join("probe.s");
    std::fs::write(&source, code).unwrap();
    if !Command::new("as").arg("--64").arg(&source).arg("-o").arg(dir.join("probe.o")).status().unwrap().success() {
        eprintln!("skipping: the assembler has no APX");
        return;
    }
    assemble(dir, "code", code);
    assemble(dir, "data", data);
    linked_as(dir, "ld", &["-shared", "data.o", "-o", "libdata.so"]);
    let gnu = bald_test_support_host_tools::gnu_ld();
    let links: [(&str, &[&str]); 3] = [
        ("initial-exec", &["-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "code.o", "libdata.so"]),
        ("local-exec", &["-static", "code.o", "data.o"]),
        ("shared", &["-shared", "code.o"]),
    ];
    for (kind, args) in links {
        let bald = format!("{kind}.bald");
        linked_as(dir, "ld", &[args, &["-o", &bald]].concat());
        let bald_code = function_bytes(&dir.join(&bald), "_start");
        let bald_relocs = tool("readelf", &["-rW"], &dir.join(&bald));
        let expected = match kind {
            "initial-exec" => ["d5 48 8b 05", "d5 48 89 c0", "66 90"],
            "local-exec" => ["d5 18 c7 c0 f8 ff ff ff", "d5 48 89 c0", "66 90"],
            _ => ["d5 48 8d 05", "d5 48 89 c0", "ff 10"],
        };
        for (got, want) in bald_code.iter().zip(expected) {
            assert!(got.starts_with(want), "{kind}: {bald_code:?}");
        }
        let record = match kind {
            "initial-exec" => "R_X86_64_TPOFF64",
            "shared" => "R_X86_64_TLSDESC",
            _ => "",
        };
        assert!(bald_relocs.contains(record) && !bald_relocs.contains("R_X86_64_DTPMOD64"), "{kind}:\n{bald_relocs}");
        if gnu.exists() {
            let reference = format!("{kind}.gnu");
            Command::new(&gnu).current_dir(dir).args(args).args(["-o", &reference]).checked_output();
            let gnu_code = function_bytes(&dir.join(&reference), "_start");
            let shape =
                |code: &[String]| code.iter().map(|bytes| bytes[..11.min(bytes.len())].to_owned()).collect::<Vec<_>>();
            assert_eq!(shape(&bald_code), shape(&gnu_code), "{kind}: Bald and GNU ld 2.44 differ");
        }
    }
}
