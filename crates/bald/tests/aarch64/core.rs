use bald_test_support_base::elf_tools::{AARCH64_PIC, bald_ok, clang_object, read_at_va, readelf_stdout, sym_addr};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use bald_test_support_elf::aarch64::{A, objdump, tools};
use bald_test_support_host_tools::skip_unless;
use bald_test_support_lld::{Flavor, reference_lld};
use std::process::Command;

#[test]
fn safe_icf_disables_folding_for_malformed_address_significance() {
    if !tools() || Command::new("llvm-objcopy").arg("--version").output().is_err() {
        eprintln!("skipping: LLVM tools unavailable");
        return;
    }
    let t = A::new();
    let object = t.cc(
        "addrsig.s",
        r#"
.section .text.a,"ax",@progbits
.globl a
.type a,@function
a: ret
.size a, .-a
.section .text.b,"ax",@progbits
.globl b
.type b,@function
b: ret
.size b, .-b
.addrsig
.addrsig_sym a
"#,
    );
    for (name, payload, folds) in [
        ("original", None, false),
        ("empty", Some(&[][..]), true),
        ("padded_null", Some(&[0x80, 0][..]), true),
        ("truncated", Some(&[0x80][..]), false),
        ("overlong", Some(&[0x80; 11][..]), false),
        ("overflow", Some(&[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 2][..]), false),
    ] {
        let input = if let Some(payload) = payload {
            let data = write_fixture(t.path(&format!("{name}.bin")), payload);
            let patched = t.path(&format!("{name}.o"));
            Command::new("llvm-objcopy")
                .arg("--update-section")
                .arg(format!(".llvm_addrsig={}", data.display()))
                .arg(&object)
                .arg(&patched)
                .checked_output();
            patched
        } else {
            object.clone()
        };
        let image = t.path(&format!("{name}.elf"));
        bald_ok(&image, &["--icf=safe", "-e", "a"], &[&input]);
        // A folded `b` stays in .symtab at `a`'s address (Mold #1762); an
        // unfolded one keeps its own.
        let (a, b) = (sym_addr(&image, "a"), sym_addr(&image, "b"));
        assert_eq!(a == b, folds, "{name}: a {a:#x}, b {b:#x}");
    }
}

#[test]
fn static_executable_is_valid_aarch64_elf() {
    skip_unless!(tools(), "skipping: llvm/clang tools not available");
    let t = A::new();
    let o = t.cc(
        "m.c",
        r#"
typedef unsigned long u64;
static long table[8];
static int helper(int x) { return x*3; }
int compute(int x) {
    for (int i=0;i<8;i++) table[i]=x+i;
    return helper(x) + (int)table[3];
}
void _start(void) {
    int r = compute(10);
    register long x8 asm("x8")=93;
    register long x0 asm("x0")=r;
    asm volatile("svc #0"::"r"(x8),"r"(x0));
}
"#,
    );
    let (exe, out) = t.link_bald("m.elf", "_start", &[&o]);
    assert!(out.status.success(), "bald aarch64 link failed:\n{}", String::from_utf8_lossy(&out.stderr));

    let text = readelf_stdout(&["-h", "-l", "-W"], &exe);
    assert!(text.contains("AArch64"), "not AArch64:\n{text}");
    assert!(text.contains("EXEC"), "not ET_EXEC:\n{text}");
    assert!(text.contains("LOAD"), "no LOAD segments:\n{text}");
    assert!(!text.contains("Error") && !text.contains("Warning"), "readelf complained:\n{text}");
}

/// Only matching halves can share a symbol lookup. Relaxation to NOP/ADR
/// also requires zero addends and the same register in both instructions.
#[test]
fn adrp_add_preserves_distinct_symbols_and_addends() {
    let Some(t) = A::with_tools() else { return };
    let object = t.cc(
        "pairs.s",
        r"
.text
.globl _start
_start:
  adrp x0, item
  add x0, x0, :lo12:item
  adrp x1, item+4103
  add x2, x1, :lo12:item+4103
  adrp x3, item+4096
  add x3, x3, :lo12:item+31
  adrp x4, item
  add x4, x4, :lo12:other
  adrp x5, item
  nop
  add x5, x5, :lo12:item
  ret
.data
.balign 4096
.globl item, other
item:
  .space 43
other:
  .space 8192
",
    );
    let image = t.path("pairs");
    for relax in [true, false] {
        let mode = if relax { "--relax" } else { "--no-relax" };
        bald_ok(&image, &["-flavor", "ld.lld", mode, "-e", "_start"], &[&object]);
        let start = sym_addr(&image, "_start");
        let item = sym_addr(&image, "item");
        let text = read_at_va(&image, start, 48);
        let word = |at: usize| u32::from_le_bytes(text[at..at + 4].try_into().unwrap());
        let delta = |insn: u32| {
            let raw = (((insn >> 5) & 0x7ffff) << 2) | ((insn >> 29) & 3);
            i64::from((raw << 11) as i32 >> 11)
        };
        let address = |hi: usize, lo: usize| {
            assert_eq!(word(hi) & 0x9f00_0000, 0x9000_0000);
            assert_eq!(word(lo) & 0xffc0_0000, 0x9100_0000);
            let page = ((start + hi as u64) & !0xfff).wrapping_add_signed(delta(word(hi)) << 12);
            page + u64::from((word(lo) >> 10) & 0xfff)
        };
        if relax {
            assert_eq!(word(0), 0xd503_201f);
            assert_eq!(word(4) & 0x9f00_001f, 0x1000_0000);
            assert_eq!((start + 4).wrapping_add_signed(delta(word(4))), item);
        } else {
            assert_eq!(address(0, 4), item);
        }
        assert_eq!(address(8, 12), item + 4103);
        assert_eq!(word(12) & 0x3ff, 1 << 5 | 2);
        assert_eq!(address(16, 20), item + 4096 + 31);
        assert_eq!(address(24, 28), item + 43);
        assert_eq!(word(36), 0xd503_201f);
        assert_eq!(address(32, 40), item);
    }
}

#[test]
fn relocations_resolve_to_correct_addresses() {
    skip_unless!(tools(), "skipping: llvm/clang tools not available");
    let t = A::new();
    // Exercises ADRP+ADD (address of data), ADRP+LDST_LO12 (load), CALL26
    // (cross-object call), CONDBR19 (loop branch), ABS64 (function pointer).
    let a = t.cc(
        "ra.c",
        r"
extern int add3(int);
static long tbl[4] = {10,20,30,40};
int (*fnptr)(int) = add3;
int use(int x) {
    long acc = 0;
    for (int i=0;i<4;i++) acc += tbl[i] + x;
    return add3((int)acc) + fnptr(x);
}
",
    );
    let b = t.cc("rb.c", "int add3(int x){ return x+3; }\n");
    let (exe, out) = t.link_bald("r.elf", "use", &[&a, &b]);
    assert!(out.status.success(), "bald failed:\n{}", String::from_utf8_lossy(&out.stderr));

    let add3 = sym_addr(&exe, "add3");
    let fnptr = sym_addr(&exe, "fnptr");
    let dis = objdump(&exe, "use");

    // CALL26: llvm-objdump resolves the `bl`'s 26-bit offset from the bytes;
    // it must name add3, proving the branch offset is correct.
    assert!(
        dis.lines().any(|l| l.contains("\tbl\t") && l.contains("<add3>")),
        "CALL26 did not resolve to add3:\n{dis}"
    );

    // ADRP + ADD to the local `tbl`: parse the resolved page and the ADD's
    // 12-bit immediate; their sum must equal tbl's address. Objdump may append
    // a " <sym>" annotation when the operand lands on a symbol's page, so read
    // only the leading hex run of each operand.
    let hex_after = |s: &str| -> Option<u64> {
        let h: String = s.trim().trim_start_matches("0x").chars().take_while(|c| c.is_ascii_hexdigit()).collect();
        (!h.is_empty()).then(|| u64::from_str_radix(&h, 16).ok()).flatten()
    };
    let page = dis
        .lines()
        .find_map(|l| l.contains("\tadrp\t").then(|| hex_after(l.rsplit(", ").next().unwrap())).flatten())
        .expect("no adrp in use()");
    let add_imm = dis
        .lines()
        .find_map(|l| {
            (l.contains("\tadd\t") && l.contains("#0x")).then(|| hex_after(l.rsplit("#0x").next().unwrap())).flatten()
        })
        .expect("no add #imm in use()");
    assert_eq!(page + add_imm, sym_addr(&exe, "tbl"), "ADRP+ADD_LO12 mis-resolved tbl");

    // ABS64: fnptr's 8 stored bytes must equal add3's address.
    let bytes = read_at_va(&exe, fnptr, 8);
    assert_eq!(u64::from_le_bytes(bytes.try_into().unwrap()), add3, "ABS64 fnptr != add3");
}

#[test]
fn branch_out_of_range_is_diagnosed() {
    // Only the in-range half: an in-range CALL26 links. The out-of-range
    // diagnostic is covered by veneers.rs.
    let Some(t) = A::with_tools() else { return };
    let o = t.cc("ok.c", "extern int e(void); int f(void){return e();}\n");
    let g = t.cc("g.c", "int e(void){return 1;}\n");
    let (_, out) = t.link_bald("ok.elf", "f", &[&o, &g]);
    assert!(out.status.success(), "in-range link failed:\n{}", String::from_utf8_lossy(&out.stderr));
}

#[test]
fn got_relative_relocations_resolve() {
    // -fpic access to an external global goes through the GOT (ADR_GOT_PAGE
    // + LD64_GOT_LO12_NC). A static link knows the address, so it relaxes
    // the ADRP+LDR pair to ADRP+ADD; decode the pair and confirm it computes
    // the symbol's address.
    let Some(t) = A::with_tools() else { return };
    let cc_pic = |name: &str, src: &str| clang_object(&t.path(name), src, AARCH64_PIC);
    let a = cc_pic(
        "ga.c",
        r"
extern int shared_global;
extern int shared_fn(int);
int access(int x){ return shared_fn(x) + shared_global; }
",
    );
    let b = cc_pic("gb.c", "int shared_global = 77;\nint shared_fn(int x){ return x*10; }\n");
    let (exe, out) = t.link_bald("got.elf", "access", &[&a, &b]);
    assert!(out.status.success(), "bald failed:\n{}", String::from_utf8_lossy(&out.stderr));

    let dis = objdump(&exe, "access");
    let hex = |text: &str| u64::from_str_radix(text.trim().trim_start_matches("0x"), 16).ok();
    let mut lines = dis.lines().skip_while(|l| !l.contains("\tadrp\t"));
    let adrp = lines.next().expect("adrp");
    let page = adrp.rsplit(", ").next().and_then(|operand| hex(operand.split_whitespace().next()?)).expect("adrp page");
    let second = lines.next().expect("instruction after adrp");
    let offset = hex(second.rsplit("#0x").next().unwrap().trim_end_matches(']')).expect("offset");
    assert!(second.contains("\tadd\t"), "a static link relaxes the GOT load: {second}");
    assert_eq!(page + offset, sym_addr(&exe, "shared_global"), "ADRP+ADD != shared_global address");
}

#[test]
fn pie_executable_emits_relative_relocs() {
    // A PIE (ET_DYN, base 0) bakes link-time addresses into ABS64 data; the
    // loader slides them via R_AARCH64_RELATIVE records whose addend is the
    // link-time address. Verify the record count, type, and that each addend
    // equals the target symbol's address.
    let Some(t) = A::with_tools() else { return };
    let a = t.cc(
        "pa.c",
        r"
extern int target(int);
int (*gptr)(int) = target;
static long arr[4] = {1,2,3,4};
long *arrptr = arr;
int call_it(int x){ return gptr(x) + (int)*arrptr; }
",
    );
    let b = t.cc("pb.c", "int target(int x){ return x+1; }\n");
    let exe = t.path("pie.elf");
    bald_ok(&exe, &["-pie", "-e", "call_it"], &[&a, &b]);

    assert!(readelf_stdout(&["-h"], &exe).contains("DYN"), "PIE must be ET_DYN");

    let rtext = readelf_stdout(&["-r", "-W"], &exe);
    assert!(rtext.contains("R_AARCH64_RELATIV"), "no RELATIVE records:\n{rtext}");
    // The two pointers (gptr→target, arrptr→arr) each get a RELATIVE addend.
    let target = sym_addr(&exe, "target");
    let arr = sym_addr(&exe, "arr");
    let addends: Vec<u64> = rtext
        .lines()
        .filter(|l| l.contains("R_AARCH64_RELATIV"))
        .filter_map(|l| u64::from_str_radix(l.split_whitespace().last().unwrap(), 16).ok())
        .collect();
    assert!(addends.contains(&target), "no RELATIVE addend for target ({target:#x}): {addends:?}");
    assert!(addends.contains(&arr), "no RELATIVE addend for arr ({arr:#x}): {addends:?}");

    assert!(readelf_stdout(&["-d", "-W"], &exe).contains("(RELA)"), "no DT_RELA");
}

#[test]
fn dynamic_link_against_shared_library() {
    // Link an aarch64 PIE against a shared library: a call to an imported
    // function routes through a PLT entry (JUMP_SLOT), and a read of imported
    // data goes through a GLOB_DAT GOT slot. Validate the PLT encoding, the
    // relocations, and that the call/GOT-load target the right slots.
    let Some(t) = A::with_tools() else { return };
    // Build the DSO with lld (bald building aarch64 .so is a later phase).
    let libo = clang_object(&t.path("libfoo.c"), "int foo(int x){ return x*7; }\nint foo_data = 123;\n", AARCH64_PIC);
    let so = t.path("libfoo.so");
    assert!(
        reference_lld(Flavor::LdLld)
            .args(["-m", "aarch64linux", "-shared", "-o"])
            .arg(&so)
            .arg(&libo)
            .args(["-soname", "libfoo.so"])
            .output()
            .unwrap()
            .status
            .success()
    );

    // -fpic so the imported data read goes through the GOT (GLOB_DAT).
    let cli = clang_object(
        &t.path("client.c"),
        "extern int foo(int);\nextern int foo_data;\nint run(int x){ return foo(x) + foo_data; }\n",
        AARCH64_PIC,
    );
    let exe = t.path("client.elf");
    bald_ok(&exe, &["-pie", "-e", "run"], &[&cli, &so]);

    // DT_NEEDED records the soname.
    assert!(readelf_stdout(&["-d", "-W"], &exe).contains("libfoo.so"), "no DT_NEEDED");

    // JUMP_SLOT for foo, GLOB_DAT for foo_data.
    let rtext = readelf_stdout(&["-r", "-W"], &exe);
    assert!(rtext.contains("R_AARCH64_JUMP_SLO") && rtext.contains("foo"), "no JUMP_SLOT:\n{rtext}");
    assert!(rtext.contains("R_AARCH64_GLOB_DA") && rtext.contains("foo_data"), "no GLOB_DAT:\n{rtext}");

    // PLT0 begins with the standard stp x16,x30,[sp,#-16]! trampoline prologue.
    let plt = objdump(&exe, ".plt");
    assert!(plt.contains("stp") && plt.contains("br"), "malformed PLT0:\n{plt}");

    // run() calls foo through its PLT entry.
    let run = objdump(&exe, "run");
    assert!(run.lines().any(|l| l.contains("\tbl\t") && l.contains("<foo")), "run does not call foo@plt:\n{run}");

    // The foo@plt stub loads from the .got.plt slot the JUMP_SLOT targets.
    let plt_off = objdump(&exe, "foo@plt")
        .lines()
        .find_map(|l| {
            let operands = l.split_once("\tldr\t")?.1;
            let Some((_, immediate)) = operands.split_once('#') else {
                return operands.contains("[x16]").then_some(0);
            };
            let immediate = immediate.split(']').next()?.trim();
            match immediate.strip_prefix("0x") {
                Some(hex) => u64::from_str_radix(hex, 16).ok(),
                None => immediate.parse().ok(),
            }
        })
        .expect("no ldr in foo@plt");
    let plt_page = objdump(&exe, "foo@plt")
        .lines()
        .find_map(|l| {
            l.contains("\tadrp\t")
                .then(|| {
                    u64::from_str_radix(
                        // The page, without the `<sym+off>` llvm-objdump
                        // may annotate it with.
                        l.rsplit(", ").next().unwrap().split_whitespace().next().unwrap().trim_start_matches("0x"),
                        16,
                    )
                    .ok()
                })
                .flatten()
        })
        .expect("no adrp in foo@plt");
    let slot_va = plt_page + plt_off;
    let jump_slot_off = rtext
        .lines()
        .find(|l| l.contains("JUMP_SLO"))
        .map(|l| u64::from_str_radix(l.split_whitespace().next().unwrap(), 16).unwrap())
        .unwrap();
    assert_eq!(slot_va, jump_slot_off, "foo@plt loads from a slot other than its JUMP_SLOT");
}

#[test]
fn position_independent_outputs_refuse_what_no_dynamic_relocation_can_fix() {
    // No dynamic relocation fills a 32-bit word, a MOVW sequence, or an
    // adrp to a fixed address: ld.lld, GNU ld and mold refuse these in a
    // shared library. Each object links as a position-dependent executable.
    let Some(t) = A::with_tools() else { return };
    let cases: [(&str, &str, &str, &str); 5] = [
        (
            "movw.s",
            "f: movz x0, #:abs_g1:var\n movk x0, #:abs_g0_nc:var\n ret\n .data\nvar: .long 0\n",
            "-pie",
            "R_AARCH64_MOVW_UABS_G1 against `.data` cannot be used in a position-independent output",
        ),
        (
            "word.s",
            "f: ret\n .data\n .globl var\nvar: .long 0\n .word var\n",
            "-pie",
            "R_AARCH64_ABS32 against `var` cannot be used in a position-independent output",
        ),
        ("word-shared.s", "f: ret\n .data\n .word ext\n", "-shared", "R_AARCH64_ABS32 against `ext` cannot be used"),
        (
            "abs.s",
            "f: adrp x0, abs1\n add x0, x0, :lo12:abs1\n ret\n",
            "-pie",
            "R_AARCH64_ADR_PREL_PG_HI21 cannot refer to absolute symbol `abs1`",
        ),
        (
            "preempt.s",
            " .globl f\nf: adrp x0, var\n ldr w0, [x0, :lo12:var]\n ret\n .data\n .globl var\nvar: .long 0\n",
            "-shared",
            "R_AARCH64_ADR_PREL_PG_HI21 against `var` cannot bind to a preemptible symbol",
        ),
    ];
    // Defined apart, or the assembler folds the fixed value in.
    let ext = t.cc("ext.s", " .data\n .globl ext\next: .long 0\n .globl abs1\n abs1 = 0x5000\n");
    for (name, src, mode, error) in cases {
        let object = t.cc(name, &format!(" .text\n .globl f\n{src}"));
        let out = Command::new(bald_test_support_base::bald_bfd_executable())
            .args(["--no-fork", mode, "-o"])
            .arg(t.path(&format!("{name}.out")))
            .args([&object, &ext])
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && stderr.contains(error), "{name} {mode}: {stderr}");
        let (_, out) = t.link_bald(&format!("{name}.exe"), "f", &[&object, &ext]);
        assert!(out.status.success(), "{name} as an executable: {}", String::from_utf8_lossy(&out.stderr));
    }

    // What a PIC image can carry out: a fixed value in a 32-bit word or
    // through the GOT, and adrp to a symbol the library binds itself.
    let fine = t.cc(
        "fine.s",
        " .text\n .globl f\nf: adrp x0, :got:abs1\n ldr x0, [x0, :got_lo12:abs1]\n adrp x1, hid\n ldr w1, [x1, :lo12:hid]\n ret\n .data\n .globl hid\n .hidden hid\nhid: .long 0\n .word abs1\n",
    );
    for mode in ["-pie", "-shared"] {
        let image = t.path(&format!("fine{mode}"));
        bald_ok(&image, &[mode, "-e", "f"], &[&fine, &ext]);
        let relocs = readelf_stdout(&["-rW"], &image);
        assert!(
            !relocs.lines().any(|l| l.contains("RELATIV") && l.ends_with("5000")),
            "abs1's GOT slot must not move with the image:\n{relocs}"
        );
    }
}

#[test]
fn text_relocations_follow_explicit_z_text_policy() {
    // An ABS64 literal in .text needs a dynamic relocation in read-only
    // bytes: ld.lld refuses it unless -z notext; the last of -z text and
    // -z notext wins.
    let Some(t) = A::with_tools() else { return };
    let object =
        t.cc("lit.s", " .text\n .globl f\nf: ldr x0, lit\n ret\nlit: .xword var\n .data\n .globl var\nvar: .long 0\n");
    let link = |mode: &str, extra: &[&str]| {
        let out_path = t.path(&format!("lit{mode}{}", extra.len()));
        let out = Command::new(bald_test_support_base::bald_bfd_executable())
            .args(["--no-fork", mode, "-e", "f", "-o"])
            .arg(&out_path)
            .args(extra)
            .arg(&object)
            .output()
            .unwrap();
        (out_path, out)
    };
    for mode in ["-pie", "-shared"] {
        for extra in [&["-z", "text"][..], &["-z", "notext", "-z", "text"]] {
            let (_, out) = link(mode, extra);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                !out.status.success()
                    && stderr.contains(
                        "lit.o:(.text+0x8): relocation R_AARCH64_ABS64 cannot be used against symbol `var' in read-only section; recompile with -fPIC, or pass -z notext"
                    ),
                "{mode} {extra:?}: {stderr}"
            );
        }
        let (image, out) = link(mode, &["-z", "text", "-z", "notext"]);
        assert!(out.status.success(), "{mode}: {}", String::from_utf8_lossy(&out.stderr));
        let dynamic = readelf_stdout(&["-dW"], &image);
        assert!(dynamic.contains("(TEXTREL)"), "{mode}: {dynamic}");
    }
}

fn insn_at(image: &std::path::Path, address: u64) -> u32 {
    u32::from_le_bytes(read_at_va(image, address, 4).try_into().unwrap())
}

#[test]
fn direct_branches_keep_their_addends_across_an_undefined_weak_call() {
    let Some(t) = A::with_tools() else { return };
    let caller = t.cc(
        "caller.s",
        r"
.text
.weak absent
.globl _start
_start:
  bl destination+4
  bl absent
  b destination-4
",
    );
    let callee = t.cc(
        "callee.s",
        r"
.text
.globl destination
  ret
destination:
  nop
  ret
",
    );
    let image = t.path("branches");
    for objects in [[caller.as_path(), callee.as_path()], [callee.as_path(), caller.as_path()]] {
        bald_ok(&image, &["-static", "-e", "_start"], &objects);
        let start = sym_addr(&image, "_start");
        let target = sym_addr(&image, "destination");
        let branch = |at: u64, to: u64| (to.wrapping_sub(at) >> 2) as u32 & 0x03ff_ffff;
        assert_eq!(insn_at(&image, start), 0x9400_0000 | branch(start, target + 4));
        assert_eq!(insn_at(&image, start + 4), 0xd503_201f);
        assert_eq!(insn_at(&image, start + 8), 0x1400_0000 | branch(start + 8, target - 4));
    }
}

#[test]
fn branches_to_unresolved_weak_symbols_become_nops() {
    // A B/BL to an undefined weak symbol with no PLT entry to stand in for
    // it goes nowhere (AAELF64; GNU ld writes a NOP, lld a branch to the
    // next instruction) rather than to address zero. A dynamic executable
    // still routes the call through a PLT entry the loader may bind.
    let Some(t) = A::with_tools() else { return };
    let object = t.cc("weak.s", " .weak wf\n .text\n .globl _start\n_start: bl wf\n b wf\n ret\n");
    for (name, flags) in [("static", &[][..]), ("static-pie", &["-pie", "--no-dynamic-linker"][..])] {
        let image = t.path(name);
        bald_ok(&image, &[&["-e", "_start"], flags].concat(), &[&object]);
        let start = sym_addr(&image, "_start");
        for at in [start, start + 4] {
            assert_eq!(insn_at(&image, at), 0xd503_201f, "{name}: {at:#x}");
        }
    }
    let library = t.cc("lib.s", " .text\n .globl other\nother: ret\n");
    let shared = t.path("libother.so");
    bald_ok(&shared, &["-shared"], &[&library]);
    let image = t.path("pie");
    bald_ok(&image, &["-pie", "-e", "_start", "--dynamic-linker", "/lib/ld.so"], &[&object, &shared]);
    let dis = objdump(&image, "_start");
    assert!(dis.contains("bl\t") && dis.contains("<wf@plt>"), "pie:\n{dis}");
}

#[test]
fn adrp_to_an_unresolved_weak_symbol_is_null_in_reach_and_its_own_page_beyond() {
    // In a fixed-address executable an ADRP to an undefined weak symbol
    // addresses page 0, so `&w` reads as null (GNU ld PR 22589). Where page
    // 0 is out of reach, from code above 4 GiB, it addresses its own page
    // instead, as GNU ld and lld always do.
    let Some(t) = A::with_tools() else { return };
    let object =
        t.cc("weakpage.s", " .weak wv\n .text\n .globl _start\n_start: adrp x0, wv\n add x0, x0, :lo12:wv\n ret\n");
    for (name, flags, null) in [("low", &[][..], true), ("high", &["-Ttext=0x200000000"][..], false)] {
        let image = t.path(name);
        bald_ok(&image, &[&["-e", "_start"], flags].concat(), &[&object]);
        let start = sym_addr(&image, "_start");
        let adrp = insn_at(&image, start);
        let pages = ((adrp >> 29) & 3) | ((adrp >> 5) & 0x7_ffff) << 2;
        // Sign-extend the 21-bit page count.
        let pages = (i64::from(pages) << 43) >> 43;
        let target = (start & !0xfff).wrapping_add((pages << 12) as u64);
        assert_eq!(target, if null { 0 } else { start & !0xfff }, "{name}: adrp {adrp:#x}");
        assert_eq!((insn_at(&image, start + 4) >> 10) & 0xfff, 0, "{name}");
    }
}

#[test]
fn literal_loads_reach_their_target_within_a_megabyte() {
    // `ldr x0, label` (R_AARCH64_LD_PREL_LO19, -mcmodel=tiny): a signed
    // word offset from P in ±1 MiB. Farther or misaligned targets are
    // refused.
    let Some(t) = A::with_tools() else { return };
    let object = t.cc(
        "lit.s",
        " .text\n .globl _start\n_start: ldr x0, d\n ldr w1, d\n ret\n\
         .data\n .p2align 3\n .globl d\nd: .quad 1\n",
    );
    let image = t.path("lit");
    bald_ok(&image, &["-e", "_start"], &[&object]);
    let (start, d) = (sym_addr(&image, "_start"), sym_addr(&image, "d"));
    for at in [start, start + 4] {
        let imm19 = i64::from((insn_at(&image, at) >> 5) & 0x7_ffff);
        assert_eq!(at as i64 + ((imm19 << 45) >> 43), d as i64, "{at:#x}");
    }
    for (name, data, error) in
        [("far", ".zero 0x100000\n", "out of ±1MB range"), ("odd", ".byte 0\n", "not 4-byte aligned")]
    {
        let object = t.cc(
            &format!("{name}.s"),
            &format!(
                " .text\n .globl _start\n_start: ldr x0, d\n ret\n\
                 .data\n .p2align 3\n{data} .globl d\nd: .quad 1\n"
            ),
        );
        let out = Command::new(bald_test_support_base::bald_bfd_executable())
            .args(["--no-fork", "-e", "_start", "-o"])
            .arg(t.path(name))
            .arg(&object)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && stderr.contains(error), "{name}: {stderr}");
    }
}

/// An initial-exec pair naming `v+8` relaxes to MOVZ/MOVK of v's TP offset
/// plus 8 in an executable, as GNU ld and lld do.
#[test]
fn initial_exec_pairs_with_an_addend_relax() {
    let Some(t) = A::with_tools() else { return };
    let object = t.cc(
        "ie.s",
        " .text\n .globl _start\n_start: mrs x1, tpidr_el0\n\
         adrp x0, :gottprel:v+8\n ldr x0, [x0, :gottprel_lo12:v+8]\n\
         add x0, x0, x1\n ret\n\
         .section .tbss,\"awT\",@nobits\n .space 0x20\nv: .space 16\n",
    );
    let image = t.path("ie");
    bald_ok(&image, &["-e", "_start"], &[&object]);
    let start = sym_addr(&image, "_start");
    // TP offset: the 16-byte TCB, then 0x20 bytes before v, then 8.
    assert_eq!(insn_at(&image, start + 4), 0xd2a0_0000);
    assert_eq!(insn_at(&image, start + 8), 0xf280_0000 | (0x38 << 5));
}
