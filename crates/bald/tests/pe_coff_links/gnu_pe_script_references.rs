//! What GNU PE scripts name in the inputs: symbols in expressions, archive
//! members, commons and writable sections.
use bald_test_support_drivers::write_fixture;
use bald_test_support_pe::pe::{P, pe_section, run, run_err};

const GNU: &str = "x86_64-windows-gnu";
const HEAD: &str = ". = SIZEOF_HEADERS; . = ALIGN(__section_alignment__);
.text __image_base__ + __section_alignment__ : { *(.text) }";

/// Bald as GNU ld, whose script language `ld.lld` does not share.
fn bald(entry: &str, out: &std::path::Path) -> std::process::Command {
    let mut command = bald_test_support_pe::pe::bald(entry, out);
    command.args(["-m", "i386pep"]);
    command
}

fn names(image: &std::path::Path) -> Vec<String> {
    let file = std::fs::read(image).unwrap();
    let u16_at = |at: usize| usize::from(u16::from_le_bytes(file[at..at + 2].try_into().unwrap()));
    let pe = u32::from_le_bytes(file[60..64].try_into().unwrap()) as usize;
    let table = pe + 24 + u16_at(pe + 20);
    let headers = file[table..].chunks(40).take(u16_at(pe + 6));
    headers.map(|header| String::from_utf8_lossy(&header[..8]).trim_end_matches('\0').to_owned()).collect()
}

/// A name that only a script's expression reads keeps its section under
/// --gc-sections, and loads its archive member.
#[test]
fn script_expressions_refer_to_functions() {
    let Some(t) = P::with_tools() else { return };
    let start = t.assemble("start", GNU, ".text\n.globl start\nstart: leaq v(%rip), %rax\nret\n");
    let foo = t.assemble("foo", GNU, ".section .text$foo,\"x\"\n.globl foo\nfoo: movl $42, %eax\nret\n");
    t.llvm_ar("libfoo.a", &[&foo]);
    let exe = t.path("refs.exe");
    for script in ["v = foo;", "PROVIDE(v = foo + 0);", "v = DEFINED(foo) ? foo : 7;", "v = MAX(foo, 4);"] {
        let script = write_fixture(t.path("refs.ld"), script);
        run(bald("start", &exe).arg("--gc-sections").args([&start, &foo, &script]));
        let text = pe_section(&exe, b".text").1;
        assert!(text.windows(5).any(|code| code == [0xb8, 42, 0, 0, 0]), "{script:?}: {text:x?}");
    }
    let script = write_fixture(t.path("refs.ld"), "v = foo;");
    run(bald("start", &exe).args([&start, &script]).arg(t.path("libfoo.a")));
    // Asking whether a name is defined does not define it.
    let script = write_fixture(t.path("refs.ld"), "v = DEFINED(nope) ? nope : 7;");
    let wide = t.assemble("wide", GNU, ".text\n.globl start\nstart: movabsq $v, %rax\nret\n");
    run(bald("start", &exe).args([&wide, &script]).arg(t.path("libfoo.a")));
    let script = write_fixture(t.path("refs.ld"), "v = nope;");
    assert!(run_err(bald("start", &exe).args([&start, &script])).contains("nope"));
}

#[test]
fn keep_names_archive_members_under_gc() {
    let Some(t) = P::with_tools() else { return };
    let start = t.assemble("start", GNU, ".text\n.globl start\nstart: ret\n");
    let kept = t.assemble("kept", GNU, ".section .foo,\"w\"\n.long 5\n");
    t.llvm_ar("libkept.a", &[&kept]);
    let exe = t.path("keep.exe");
    for pattern in ["*libkept.a:(.foo)", "*kept.obj(.foo)", "*(.foo)"] {
        let script = format!("SECTIONS {{ {HEAD} .foo BLOCK(__section_alignment__) : {{ KEEP({pattern}) }} }}");
        let script = write_fixture(t.path("keep.ld"), script);
        let mut command = bald("start", &exe);
        command.args(["--gc-sections", "-T"]).args([&script, &start]).arg("--whole-archive").arg(t.path("libkept.a"));
        run(&mut command);
        assert_eq!(pe_section(&exe, b".foo").1[..4], 5u32.to_le_bytes(), "{pattern}");
    }
}

#[test]
fn an_empty_section_still_moves_dot_to_its_address() {
    let Some(t) = P::with_tools() else { return };
    let data = t.assemble("data", GNU, ".data\n.globl foo\nfoo: .long 1, 2\n");
    let script = format!("SECTIONS {{ {HEAD} .data BLOCK(__section_alignment__) : {{ *(.data) }} }}");
    let script = write_fixture(t.path("data.ld"), script);
    let dll = t.path("data.dll");
    run(bald("0", &dll).args(["-shared", "--exclude-all-symbols", "-T"]).args([&script, &data]));
    assert_eq!(pe_section(&dll, b".data").1[..8], [1, 0, 0, 0, 2, 0, 0, 0]);
}

#[test]
fn only_if_constraints_choose_a_section() {
    let Some(t) = P::with_tools() else { return };
    let start = t.assemble("start", GNU, ".text\n.globl start\nstart: ret\n");
    let exe = t.path("only.exe");
    for (outputs, expected) in [([".roset", ".rwset"], [".roset", ".rwset"]), ([".set", ".set"], [".set", ".set"])] {
        let script = format!(
            "SECTIONS {{ {HEAD} {} BLOCK(__section_alignment__) : ONLY_IF_RO {{ *(.foo) }}
             {} BLOCK(__section_alignment__) : ONLY_IF_RW {{ *(.foo) }} }}",
            outputs[0], outputs[1]
        );
        let script = write_fixture(t.path("only.ld"), script);
        for (flags, expected) in ["r", "w"].into_iter().zip(expected) {
            let input = t.assemble("set", GNU, &format!(".section .foo,\"{flags}\"\n.long 7\n"));
            run(bald("start", &exe).arg("-T").args([&script, &start, &input]));
            let names = names(&exe);
            assert!(names.iter().any(|name| name == expected), "{flags}: {names:?}");
            assert_eq!(names.iter().filter(|name| name.ends_with("set")).count(), 1, "{flags}: {names:?}");
        }
    }
}

/// A pattern for a file without any common symbols takes none.
#[test]
fn commons_go_where_their_own_file_does() {
    let Some(t) = P::with_tools() else { return };
    let start = t.assemble("start", GNU, ".text\n.globl start\nstart: leaq cx(%rip), %rax\nret\n");
    let first = t.assemble("first", GNU, ".comm cx,16,3\n");
    let second = t.assemble("second", GNU, ".comm cy,16,3\n");
    let exe = t.path("commons.exe");
    let link = |pattern: &str, inputs: &[&std::path::PathBuf]| {
        let script = format!(
            "SECTIONS {{ {HEAD} .fast BLOCK(__section_alignment__) : {{ {pattern}(COMMON) }}
             .bss BLOCK(__section_alignment__) : {{ *(.bss) *(COMMON) }} }}"
        );
        let script = write_fixture(t.path("commons.ld"), script);
        let mut command = bald("start", &exe);
        command.arg("-T").args([&script, &start]).args(inputs);
        command
    };
    for (pattern, expected) in [("*first.obj", ".fast"), ("*other.obj", ".bss"), ("*", ".fast")] {
        run(&mut link(pattern, &[&first]));
        assert!(names(&exe).iter().any(|name| name == expected), "{pattern}: {:?}", names(&exe));
    }
    run(&mut link("*first.obj", &[&first, &second]));
    let both = names(&exe);
    assert!([".fast", ".bss"].iter().all(|wanted| both.iter().any(|name| name == wanted)), "{both:?}");
}

/// Layout has to see the value that a PROVIDE gives a weak reference, not the
/// null that the reference would fall back to without it.
#[test]
fn a_provide_for_a_weak_reference_moves_sections() {
    let Some(t) = P::with_tools() else { return };
    let start = ".text\n.globl start\nstart: ret\n.data\n.quad 1\n.quad gap\n";
    let strong = t.assemble("strong", GNU, start);
    let weak = t.assemble("weak", GNU, &format!("{start}.weak gap\n"));
    let [strong_exe, weak_exe] = ["strong.exe", "weak.exe"].map(|name| t.path(name));
    for data in [".data : { . = . + gap; *(.data) }", ".data . + gap * 0x1000 : { *(.data) }"] {
        let script = format!("SECTIONS {{ {HEAD} PROVIDE(gap = 16); {data} }}");
        let script = write_fixture(t.path("gap.ld"), script);
        for (input, exe) in [(&strong, &strong_exe), (&weak, &weak_exe)] {
            run(bald("start", exe).arg("-T").args([&script, input]));
        }
        assert_eq!(pe_section(&weak_exe, b".data"), pe_section(&strong_exe, b".data"), "{data}");
    }
}

#[test]
fn just_symbols_is_refused() {
    let Some(t) = P::with_tools() else { return };
    let start = t.assemble("start", GNU, ".text\n.globl start\nstart: ret\n");
    let mut command = bald("start", &t.path("just.exe"));
    let error = run_err(command.arg("--just-symbols").args([&start, &start]));
    assert!(error.contains("--just-symbols"), "{error}");
}
