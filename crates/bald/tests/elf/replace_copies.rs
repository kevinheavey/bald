//! Edits of programs whose objects share inline functions: which object's
//! copy the link keeps, before and after.
use super::{FLAGS, TestDir, compile_cxx, link, personality_link, relink_and_compare, route, stdout};
use bald_test_support_base::elf_core::output_ok;
use bald_test_support_incremental::loader_view::assert_loads_like;
use std::path::PathBuf;
use std::process::Command;

/// What a header shared by all the objects defines. Each function refers to
/// others, so that no copy is one by its bytes alone.
const HEADER: &str = "extern \"C\" int printf(const char *, ...);\n\
    inline long total = 1;\n\
    template<class T> struct Cell { T at; Cell(T at) : at(at) { total += at; } ~Cell() { total -= at / 2; }\n\
    T get() const; };\n\
    template<class T> T Cell<T>::get() const { return at + (T)total; }\n\
    template<class T> T twice(T x) { return Cell<T>(x).get() * 2; }\n\
    inline long label(long x) { static long calls = 5; return ++calls + twice(x); }\n";

/// The program's main, which calls `f0` to `f{count - 1}`.
fn main_of(count: usize) -> String {
    let mut text = String::from("extern \"C\" int printf(const char *, ...);\n");
    (0..count).for_each(|i| text += &format!("long f{i}(long);\n"));
    text += "int main() {\n  long h = 1;\n";
    (0..count).for_each(|i| text += &format!("  h = h * 31 + f{i}(h); printf(\"{i} %ld\\n\", h);\n"));
    text + "  return 0;\n}\n"
}

fn unit(header: &str, i: usize, body: &str) -> String {
    format!("{header}long f{i}(long x) {{ {body} }}\n")
}

/// A program of `count` objects with the same inline functions, linked.
fn shared_program(t: &TestDir, count: usize) -> Vec<PathBuf> {
    let mut inputs = vec![compile_cxx(t, "main.cc", &main_of(count))];
    let body = |i: usize| format!("return label(x) + twice((int)x) + {i};");
    inputs.extend((0..count).map(|i| compile_cxx(t, &format!("f{i}.cc"), &unit(HEADER, i, &body(i)))));
    link(t, &inputs, false);
    inputs
}

/// More objects than a patch lays out define the functions the edited one
/// uses: they and their users stay where they are.
#[test]
fn an_edit_of_one_of_many_objects_with_the_same_inline_functions_is_re_placed() {
    let Some(t) = TestDir::x86_64() else { return };
    let inputs = shared_program(&t, 80);
    let edits = [
        (40, "long y = twice(x); return label(x + y) + twice((int)y) + label(y);"),
        // One more instance, which no other object has.
        (41, "return label(x) + twice((short)x) + twice((int)x);"),
        // One use less.
        (42, "return label(x);"),
        (40, "return label(x) + twice((int)x) + 7;"),
    ];
    for (i, body) in edits {
        compile_cxx(&t, &format!("f{i}.cc"), &unit(HEADER, i, body));
        relink_and_compare(&t, &inputs, "replace");
    }
}

/// The first object's copies are the ones the link kept. Without them, the
/// next object's take their place, and all the other objects stay.
#[test]
fn many_objects_inline_functions_outlive_the_copy_the_link_kept() {
    let Some(t) = TestDir::x86_64() else { return };
    let inputs = shared_program(&t, 80);
    for i in 0..2 {
        compile_cxx(&t, &format!("f{i}.cc"), &unit(HEADER, i, "return label(x);"));
        relink_and_compare(&t, &inputs, "replace");
    }
    compile_cxx(&t, "f0.cc", "long f0(long x) { return x * 3; }\n");
    relink_and_compare(&t, &inputs, "replace");
}

/// An edited object that comes first now, with the copy the image has from
/// a later one, leaves that where it is. An edit of the later one's copy
/// then changes nothing the program runs, and one of the first's does.
#[test]
fn an_edit_of_a_copy_that_stood_for_an_earlier_one_is_not_the_programs() {
    let Some(t) = TestDir::x86_64() else { return };
    let copy = |add: i32| format!("extern long total;\ninline long shared(long x) {{ return x + total + {add}; }}\n");
    let main = main_of(2) + "long total = 5;\n";
    let inputs = [
        compile_cxx(&t, "main.cc", &main),
        compile_cxx(&t, "f0.cc", &unit("", 0, "return x;")),
        compile_cxx(&t, "f1.cc", &unit(&copy(1), 1, "return shared(x);")),
    ];
    link(&t, &inputs, false);
    let edit = |i: usize, add: i32| {
        compile_cxx(&t, &format!("f{i}.cc"), &unit(&copy(add), i, "return shared(x);"));
        let (image, log) = link(&t, &inputs, false);
        let (fresh, _) = link(&t, &inputs, true);
        assert_eq!(stdout(&image, &[]), stdout(&fresh, &[]), "{log}");
        assert_loads_like(&image, &fresh);
        route(&log)
    };
    assert_eq!(edit(0, 1), "replace");
    assert_eq!(edit(1, 2), "replace");
    assert_eq!(edit(0, 3), "replace");
    assert_eq!(edit(1, 3), "replace");
    assert_eq!(edit(1, 4), "replace");
}

/// The image keeps the last object's copy for the first's, which is the
/// same. The second's lost to the first's alone: once that goes, the second's
/// is the program's, also if an edit of the second or the last comes with it.
#[test]
fn a_copy_that_lost_to_one_the_image_stands_for_is_next_when_that_goes() {
    let Some(t) = TestDir::x86_64() else { return };
    let copy = |add: i32| format!("inline long shared(long x) {{ return x * 3 + {add}; }}\n");
    for along in [None, Some((1, 5)), Some((2, 6))] {
        let main = compile_cxx(&t, "main.cc", &main_of(3));
        let with = |i: usize, add: i32| {
            compile_cxx(&t, &format!("f{i}.cc"), &unit(&copy(add), i, &format!("return shared(x) + {i};")))
        };
        let without = |i: usize| compile_cxx(&t, &format!("f{i}.cc"), &unit("", i, "return x;"));
        let inputs = [main, without(0), without(1), with(2, 1)];
        link(&t, &inputs, false);
        let same = |expected: Option<&str>| {
            let (image, log) = link(&t, &inputs, false);
            let (fresh, _) = link(&t, &inputs, true);
            assert_eq!(stdout(&image, &[]), stdout(&fresh, &[]), "{along:?}: {log}");
            assert!(expected.is_none_or(|expected| route(&log) == expected), "{log}");
        };
        with(0, 1);
        same(Some("replace"));
        with(1, 2);
        same(Some("replace"));
        without(0);
        if let Some((i, add)) = along {
            with(i, add);
        }
        same(None);
    }
}

/// The image keeps the last object's copy for the first's, which is the
/// same. The second gains that copy as the last is edited: a later edit of
/// the second's is not the program's. (A link that collects sections looks
/// for the first copy at every edit, and does not show this.)
#[test]
fn a_copy_that_stands_for_an_earlier_one_does_not_go_to_another_edited_object() {
    let copy =
        |add: i32| format!("inline long added = {add};\ninline long shared(long x) {{ return x * 3 + added; }}\n");
    for personality in ["bfd", "lld"] {
        let Some(t) = TestDir::x86_64() else { return };
        let object = |i: usize, header: &str, body: &str| compile_cxx(&t, &format!("f{i}.cc"), &unit(header, i, body));
        let inputs = [
            compile_cxx(&t, "main.cc", &main_of(3)),
            object(0, "", "return x;"),
            object(1, "", "return x;"),
            object(2, &copy(1), "return shared(x);"),
        ];
        let image = |cold: bool| personality_link(&t, personality, &["-Wl,--no-gc-sections"], &inputs, cold);
        image(false);
        let same = || {
            let (output, log) = image(false);
            assert_eq!(output, image(true).0, "{personality}: {log}");
            route(&log)
        };
        object(0, &copy(1), "return shared(x);");
        assert_eq!(same(), "replace");
        object(1, &copy(1), "return shared(x);");
        object(2, &copy(1), "return shared(x) + 7;");
        same();
        object(1, &copy(2), "return shared(x);");
        same();
    }
}

/// The same choice of a hidden function's copy, which the image holds as a
/// local symbol: a patch bound the edited object, whose copy is the first,
/// to the later one's.
#[test]
fn a_hidden_inline_function_an_earlier_object_comes_to_define_is_the_one_kept() {
    let Some(t) = TestDir::x86_64() else { return };
    let copy = |add: i32| {
        format!("__attribute__((visibility(\"hidden\"))) inline long shared(long x) {{ return x + {add}; }}\n")
    };
    for personality in ["bfd", "lld"] {
        let inputs = [
            compile_cxx(&t, "main.cc", &main_of(2)),
            compile_cxx(&t, "f0.cc", &unit("", 0, "return x;")),
            compile_cxx(&t, "f1.cc", &unit(&copy(1), 1, "return shared(x);")),
        ];
        personality_link(&t, personality, &[], &inputs, false);
        compile_cxx(&t, "f0.cc", &unit(&copy(20), 0, "return shared(x);"));
        let (output, log) = personality_link(&t, personality, &[], &inputs, false);
        let (fresh, _) = personality_link(&t, personality, &[], &inputs, true);
        assert_eq!(output, fresh, "{log}");
        assert_eq!(route(&log), "replace", "{log}");
    }
}

/// A link copies a shared library's variable into the program while any
/// object reads it directly: one that no longer does leaves the copy to
/// the others.
#[test]
fn a_librarys_variable_another_object_still_reads_stays_copied() {
    let Some(t) = TestDir::x86_64() else { return };
    let reads = "extern \"C\" char **environ;\n";
    let inputs = [
        compile_cxx(&t, "main.cc", &main_of(3)),
        compile_cxx(&t, "f0.cc", &unit(reads, 0, "return x + (environ != 0);")),
        compile_cxx(&t, "f1.cc", &unit(reads, 1, "return x + (environ == 0);")),
        compile_cxx(&t, "f2.cc", &unit("", 2, "return x;")),
    ];
    link(&t, &inputs, false);
    compile_cxx(&t, "f0.cc", &unit("", 0, "return x * 5 + 1;"));
    relink_and_compare(&t, &inputs, "replace");
    // The last one's gone: a full link imports the variable, or drops it.
    compile_cxx(&t, "f1.cc", &unit("", 1, "return x * 7 + 1;"));
    relink_and_compare(&t, &inputs, "full");
}

/// With debug information, whose units each describe their own copies.
#[test]
fn a_debugger_finds_the_inline_functions_an_edit_moved() {
    let Some(t) = TestDir::x86_64() else { return };
    let compile = |name: &str, source: &str| {
        let object = compile_cxx(&t, name, source);
        let mut command = Command::new("c++");
        output_ok(command.args(FLAGS).args(["-g", "-c", "-o"]).arg(&object).arg(t.path(name)), "compile C++");
        object
    };
    let mut inputs = vec![compile("main.cc", &main_of(4))];
    let body = |i: usize, extra: &str| unit(HEADER, i, &format!("{extra}return label(x) + twice((int)x) + {i};"));
    inputs.extend((0..4).map(|i| compile(&format!("f{i}.cc"), &body(i, ""))));
    let image = |cold: bool| personality_link(&t, "lld", &[], &inputs, cold);
    image(false);
    let line = |image: &str, function: &str| {
        let symbols = Command::new("nm").arg(t.path(image)).output().unwrap();
        let symbols = String::from_utf8(symbols.stdout).unwrap();
        let row = symbols.lines().find(|row| row.ends_with(&format!(" {function}"))).unwrap();
        let address = format!("0x{}", row.split(' ').next().unwrap());
        let found = Command::new("addr2line").arg("-fe").arg(t.path(image)).arg(address).output().unwrap();
        String::from_utf8(found.stdout).unwrap()
    };
    for (i, extra) in [(2, "x += label(x);\n"), (0, "x += label(x);\n"), (0, "x += twice(x);\n")] {
        compile(&format!("f{i}.cc"), &body(i, extra));
        let (output, log) = image(false);
        assert_eq!(route(&log), "replace", "{log}");
        assert_eq!(output, image(true).0);
        for function in ["_Z5twiceIlET_S0_", "_Z5labell", "_ZNK4CellIlE3getEv", &format!("_Z2f{i}l")] {
            assert_eq!(line("out", function), line("fresh", function), "{function}");
        }
    }
}

/// A link that collects sections drops an inline function only unused code
/// calls. Once an edited object calls it, the copy is still the first
/// input's, not the edited object's own.
#[test]
fn a_collected_inline_function_an_edit_uses_is_the_first_inputs() {
    let Some(t) = TestDir::x86_64() else { return };
    let copy = |add: i32| format!("inline long shared(long x) {{ return x * x + {add}; }}\n");
    let unused = format!("{}long unused(long x) {{ return shared(x); }}\n", copy(1));
    let inputs = [
        compile_cxx(&t, "main.cc", &main_of(2)),
        compile_cxx(&t, "f0.cc", &unit(&unused, 0, "return x;")),
        compile_cxx(&t, "f1.cc", &unit("", 1, "return x;")),
    ];
    for personality in ["bfd", "lld"] {
        compile_cxx(&t, "f1.cc", &unit("", 1, "return x;"));
        personality_link(&t, personality, &[], &inputs, false);
        compile_cxx(&t, "f1.cc", &unit(&copy(20), 1, "return shared(x);"));
        let (output, log) = personality_link(&t, personality, &[], &inputs, false);
        let (fresh, _) = personality_link(&t, personality, &[], &inputs, true);
        assert_eq!(output, fresh, "{log}");
        assert_eq!(route(&log), "replace", "{log}");
    }
}

/// Many inline functions at once, of several objects: those one edit starts
/// to use, which a link that collects sections had dropped, are the first
/// input's each, and those another drops go to the next object that has them.
#[test]
fn many_inline_functions_each_go_to_their_first_object() {
    let Some(t) = TestDir::x86_64() else { return };
    let copies = |of: std::ops::Range<i32>, add: &dyn Fn(i32) -> i32| -> String {
        of.map(|i| format!("inline long s{i}(long x) {{ return x * {i} + {}; }}\n", add(i))).collect()
    };
    let uses = |of: std::ops::Range<i32>| of.map(|i| format!(" + s{i}(x)")).collect::<String>();
    let unused = |of: std::ops::Range<i32>, add: i32, i: usize| {
        let all = copies(of.clone(), &|_| add);
        unit(&format!("{all}long unused{i}(long x) {{ return x{}; }}\n", uses(of)), i, "return x;")
    };
    let inputs = [
        compile_cxx(&t, "main.cc", &main_of(4)),
        compile_cxx(&t, "f0.cc", &unused(20..60, 1, 0)),
        compile_cxx(&t, "f1.cc", &unused(0..40, 2, 1)),
        compile_cxx(&t, "f2.cc", &unit("", 2, "return x;")),
        compile_cxx(&t, "f3.cc", &unit(&copies(0..70, &|_| 4), 3, "return x;")),
    ];
    personality_link(&t, "lld", &[], &inputs, false);
    // Every third copy is the same as the first object's.
    let own = copies(0..70, &|i| if i % 3 == 0 { 1 + i32::from(i < 20) } else { 9 });
    let edits = [(2, &own, 0..70), (3, &copies(0..70, &|_| 4), 0..70), (2, &own, 0..5)];
    for (i, header, used) in edits {
        compile_cxx(&t, &format!("f{i}.cc"), &unit(header, i, &format!("return x{};", uses(used))));
        let (output, log) = personality_link(&t, "lld", &[], &inputs, false);
        let (fresh, _) = personality_link(&t, "lld", &[], &inputs, true);
        assert_eq!(output, fresh, "{log}");
        assert_eq!(route(&log), "replace", "{log}");
    }
}

/// An edited object that names a library's variables through the GOT alone
/// leaves each copied while another object reads it directly.
#[test]
fn many_library_variables_stay_copied_for_the_objects_that_read_them() {
    let Some(t) = TestDir::x86_64() else { return };
    let names = ["environ", "stdin", "optarg", "stdout", "optind", "opterr", "stderr", "optopt"];
    let direct = |names: &[&str]| -> (String, String) {
        let declared = names.iter().map(|name| format!("extern \"C\" char {name};\n")).collect();
        (declared, names.iter().map(|name| format!(" + ((long)&{name} == 5)")).collect())
    };
    let reads = |i: usize, names: &[&str]| {
        let (declared, read) = direct(names);
        compile_cxx(&t, &format!("f{i}.cc"), &unit(&declared, i, &format!("return x{read};")))
    };
    let through_got = |body: &str| {
        let loads: String = names
            .iter()
            .map(|name| format!("asm volatile(\"movq {name}@GOTPCREL(%%rip), %%rax\" ::: \"rax\"); "))
            .collect();
        compile_cxx(&t, "f0.cc", &unit("", 0, &format!("{loads}{body}")))
    };
    let inputs = [
        compile_cxx(&t, "main.cc", &main_of(3)),
        through_got("return x;"),
        reads(1, &names[..5]),
        reads(2, &names[3..]),
    ];
    link(&t, &inputs, false);
    through_got("return x * 3 + 1;");
    relink_and_compare(&t, &inputs, "replace");
    // The other still reads these two, and none the third.
    reads(1, &names[..3]);
    relink_and_compare(&t, &inputs, "replace");
    reads(1, &names[..2]);
    let (_, log) = link(&t, &inputs, false);
    assert_eq!(route(&log), "full", "{log}");
    assert!(log.contains("the last direct read of optarg may have gone"), "{log}");
}
