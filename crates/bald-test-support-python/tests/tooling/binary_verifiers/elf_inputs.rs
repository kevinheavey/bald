use std::fs;
use std::path::Path;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_lld::{Flavor, reference_lld};
use serde_json::{Value, json};

use super::super::{evaluate, successful};
use super::{clean, compile, rules};

const START: &str = ".globl _start\n_start: ret\n";

fn link(root: &Path, args: &[&str]) {
    successful(reference_lld(Flavor::LdLld).current_dir(root).args(args));
}

/// The rules `out` breaks as the output of `args`.
fn broken(root: &Path, args: &[&str]) -> Vec<String> {
    let report: Value = evaluate(
        r#"
import elf_inputs
result = sorted({rule for rule, _ in elf_inputs.check(data["args"], data["root"], data["root"] + "/out")})
"#,
        json!({"root": root, "args": args}),
    );
    report.as_array().unwrap().iter().map(|rule| rule.as_str().unwrap().to_owned()).collect()
}

/// Checked as the output of a command line it was not made by, a good file
/// lacks what that command line's objects ask for.
#[test]
#[ignore = "requires Clang, reference LLD, and managed Python"]
fn an_output_answers_for_every_object_on_its_command_line() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let note = |kind: u32| {
        format!(".section .note.gnu.property,\"a\"\n.p2align 3\n.long 4,16,5\n.asciz \"GNU\"\n.long {kind},4,1,0\n")
    };
    let folded = |align: u32| {
        format!(
            ".section .rodata.pad,\"a\"\n.balign 64\n.skip 4\n.section .rodata.f,\"a\"\n.balign {align}\n.globl f\nf: .long 1\n"
        )
    };
    let twin = ".section .text.w,\"axG\",@progbits,w,comdat\n.weak w\nw: ret\n";
    for (name, source) in [
        ("start", START.to_owned()),
        ("loose", folded(4)),
        ("strict", folded(64)),
        ("ended", ".section .fini_array.200,\"aw\",@fini_array\n.quad 0\n".to_owned()),
        ("twin", twin.to_owned()),
        ("marked", format!("{START}{}", note(0xc000_0002))),
        ("unmarked", ".text\nret\n".to_owned()),
    ] {
        compile(root, "x86_64-linux-gnu", &format!("{name}.s"), &format!("{name}.o"), &source, false);
    }
    for (made, claimed, rule) in [
        (&["start.o", "loose.o"][..], &["start.o", "strict.o"][..], "input-alignment"),
        (&["start.o"], &["start.o", "ended.o"], "startup-array"),
        (&["start.o", "-shared"], &["start.o", "twin.o", "-shared"], "lost-export"),
        (&["marked.o"], &["marked.o", "unmarked.o"], "gnu-property"),
    ] {
        link(root, &[made, &["-o", "out"]].concat());
        assert_eq!(broken(root, made), [""; 0], "{made:?}");
        assert_eq!(broken(root, claimed), [rule], "{claimed:?}");
        link(root, &[claimed, &["-o", "out"]].concat());
        assert_eq!(broken(root, claimed), [""; 0], "{claimed:?}");
    }

    // The erratum's sequence, which only the option asks to be moved.
    let sequence = ".text\n.balign 4096\n.globl _start\n_start:\n.org 0xffc\nadrp x0, v\nldr x1, [x1]\nnop\n\
                    ldr x2, [x0, :lo12:v]\n.data\n.balign 8\nv: .quad 1\n";
    compile(root, "aarch64-linux-gnu", "erratum.s", "erratum.o", sequence, false);
    let (plain, fixed) = (["erratum.o", "-o", "out"], ["--fix-cortex-a53-843419", "erratum.o", "-o", "out"]);
    link(root, &plain);
    assert_eq!(broken(root, &plain), [""; 0]);
    assert_eq!(broken(root, &fixed), ["cortex-a53-843419"]);
    link(root, &fixed);
    assert_eq!(broken(root, &fixed), [""; 0]);
}

#[test]
#[ignore = "requires Clang, reference LLD, and managed Python"]
fn weak_versions_and_uncompressed_regions_are_held_to_their_marks() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    compile(root, "x86_64-linux-gnu", "lib.s", "lib.o", ".globl f\nf: ret\n", false);
    compile(root, "x86_64-linux-gnu", "main.s", "main.o", ".globl _start\n_start: call f@PLT\n", false);
    fs::write(root.join("lib.map"), "V { global: f; };\n").unwrap();
    link(root, &["-shared", "-soname=lib.so", "--version-script=lib.map", "lib.o", "-o", "lib.so"]);
    link(root, &["main.o", "lib.so", "-o", "out"]);
    clean("elf_verify", &[&root.join("out")]);
    let mut weak = fs::read(root.join("out")).unwrap();
    let needs = evaluate(
        "from elf_facts import Elf\nresult = [s['offset'] for s in Elf(open(data, 'rb').read()).sections if s['name'] == '.gnu.version_r']",
        json!(root.join("out")),
    );
    let needs = usize::try_from(needs[0].as_u64().unwrap()).unwrap();
    // The first Vernaux follows its Verneed; its flags follow its hash.
    Le::put_at(&mut weak, needs + 16 + 4, 2u16);
    assert!(rules("elf_verify", root, &weak).contains("verneed-weak"));

    for (isa, allowed) in [("rv64i2p1_c2p0", true), ("rv64i2p1_zca1p0", true), ("rv64i2p1_zicsr2p0", false)] {
        let source =
            format!(".option norelax\n.globl _start\n_start:\nnop\n\"$x{isa}\":\naddi a0, a0, 100\nc.nop\nc.nop\n");
        compile(root, "riscv64-linux-gnu", "region.s", "region.o", &source, false);
        link(root, &["region.o", "-o", "region"]);
        let found = rules("elf_verify", root, &fs::read(root.join("region")).unwrap());
        assert_eq!(found.contains("riscv-norvc"), !allowed, "{isa}: {found:?}");
    }
}
