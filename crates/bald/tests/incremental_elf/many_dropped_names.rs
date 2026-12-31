//! An edited object stops using thousands of names that another object defines, and uses them again. Whether something
//! else still refers to one was read from every object that may do so anew for each name: at 6,000 names the relink took
//! over a hundred times as long as a full link.

use bald_test_support_base::elf_core::{TestDir, run};
use bald_test_support_elf::elf_harness::{assert_success, bald_ld, readelf_ok, x86_64_host};
use std::fmt::Write as _;

const COUNT: usize = 3_000;
const STACK: &str = ".section .note.GNU-stack,\"\",@progbits\n";

fn link(t: &TestDir, name: &str, flags: &[&str], fresh: bool) -> std::path::PathBuf {
    let image = t.path(name);
    let cache = if fresh { "0".into() } else { t.path("cache").into_os_string() };
    let mut command = bald_ld();
    command.args(["--no-fork", "--incremental"]).args(flags).arg("-o").arg(&image).args(&t.objects);
    assert_success(&command.env("BALD_CACHE", cache).output().unwrap());
    image
}

/// `edited` calls each `step`th of the functions `f`.
fn calls(name: &str, step: usize) -> String {
    let mut source = format!(".text\n.globl {name}\n.type {name},@function\n{name}: xor %eax,%eax\n");
    for i in (0..COUNT).step_by(step) {
        writeln!(source, "call f{i}@PLT").unwrap();
    }
    source + "ret\n"
}

/// The functions, each of which adds its number and `more` to `%eax`.
fn functions(step: usize, more: usize, grouped: bool) -> String {
    let mut source = String::new();
    for i in (0..COUNT).step_by(step) {
        let section = if grouped { format!("\"axG\",@progbits,f{i},comdat\n.weak") } else { "\"ax\"\n.globl".into() };
        let value = i + more;
        writeln!(source, ".section .text.f{i},{section} f{i}\n.type f{i},@function\nf{i}: add ${value},%eax\nret")
            .unwrap();
    }
    source
}

#[test]
fn a_shared_librarys_object_stops_using_anothers_functions() {
    bald_test_support_host_tools::skip_unless!(x86_64_host());
    let mut t = TestDir::new();
    let defined = functions(1, 0, false) + STACK;
    for step in [1, COUNT, 2, 1, 3] {
        t.objects.clear();
        t.compile("edited.s", &(calls("edited", step) + STACK), &[]);
        t.compile("defined.s", &defined, &[]);
        let names = |image| {
            let table = readelf_ok(&["-W", "--dyn-syms"], image);
            let mut names: Vec<_> = table.lines().filter_map(|line| line.split_whitespace().nth(7)).collect();
            names.sort_unstable();
            names.iter().map(ToString::to_string).collect::<Vec<_>>()
        };
        let slots = |image| readelf_ok(&["-W", "-r"], image).matches("JUMP_SLO").count();
        let (patched, fresh) = (link(&t, "warm", &["-shared"], false), link(&t, "fresh", &["-shared"], true));
        assert!(names(&patched) == names(&fresh), "step {step}");
        assert!(slots(&patched) >= slots(&fresh), "step {step}");
    }
}

/// A program for each edit of an object whose groups two others have too, though with other code. The first object's win.
#[test]
fn an_object_drops_groups_that_others_have() {
    bald_test_support_host_tools::skip_unless!(x86_64_host());
    for flags in [&["--gc-sections"][..], &["--no-gc-sections"]] {
        let mut t = TestDir::new();
        let start = ".text\n.globl _start\n_start: call edited\nmov %eax,%ebx\ncall other\nadd %ebx,%eax\n\
                     mov %eax,%edi\nshr $8,%eax\nadd %eax,%edi\nmovzbl %dil,%edi\nmov $60,%eax\nsyscall\n";
        let mut other = calls("other", 1) + &functions(1, 9, true);
        other += STACK;
        for (generation, (step, defined)) in [(1, 1), (COUNT, COUNT), (1, 1), (2, 2), (3, 1)].into_iter().enumerate() {
            t.objects.clear();
            t.compile("start.s", &format!("{start}{STACK}"), &[]);
            t.compile("edited.s", &(calls("edited", step) + &functions(defined, 0, true) + STACK), &[]);
            t.compile("other.s", &other, &[]);
            let value = |i: usize| if i.is_multiple_of(defined) { i } else { i + 9 };
            let sum: usize = (0..COUNT).step_by(step).map(value).sum::<usize>() + (0..COUNT).map(value).sum::<usize>();
            let code = run(&link(&t, "warm", flags, false)).status.code();
            assert_eq!(code, Some(((sum + (sum >> 8)) & 255) as i32), "{flags:?}, edit {generation}");
        }
    }
}
