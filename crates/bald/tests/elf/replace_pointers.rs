//! Functions an edit moves that the program has pointers to. It may read
//! their code through one, which is not to find the jump a patch leaves
//! for calls, and it compares them. What points to one is written over
//! where it is: the objects that do are not laid out again.
use super::{ReplacementObject, TestDir, checked_log, link, relink_and_compare, route, stdout};
use bald_test_support_incremental::loader_view::assert_loads_like;
use std::path::PathBuf;
use std::process::Command;

/// Prints the first bytes of each function given to it. At `-O0` those are
/// the same in every link: they set up the frame.
const SHOW: &str = "#include <stdio.h>\n\
    void show(const char *name, void *function) {\n  const unsigned char *code = function;\n  printf(\"%s\", name);\n\
    for (int i = 0; i < 8; i++) printf(\" %02x\", code[i]);\n  puts(\"\");\n}\n";

/// The function that outgrows its place, in a unit that hands it out too.
fn moving(statements: usize) -> String {
    let body = "x = x * 7 + (x >> 3) + calls++;\n".repeat(statements);
    format!("static int calls;\nint moving(int x) {{ {body} return x; }}\nvoid *own(void) {{ return moving; }}\n")
}

/// Patch, and compare the output with that of a fresh link.
fn relink(t: &TestDir, inputs: &[PathBuf]) -> String {
    let (image, log) = link(t, inputs, false);
    let (fresh, _) = link(t, inputs, true);
    assert_eq!(route(&log), "replace", "{log}");
    assert!(log.contains("1 objects changed, 0 added"), "{log}");
    assert_eq!(stdout(&image, &[]), stdout(&fresh, &[]), "{log}");
    assert_loads_like(&image, &fresh);
    log
}

/// A pointer in another object's code, one in its data and the edited
/// object's own all find the function, and are equal.
#[test]
fn pointers_to_a_function_follow_it_where_edits_move_it() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = "#include <stdio.h>\nint moving(int);\nvoid *own(void);\nvoid show(const char *, void *);\n\
        int (*table[])(int) = {moving, 0};\n\
        int main(void) {\n  int (*volatile here)(int) = moving;\n  show(\"code\", here);\n  show(\"data\", table[0]);\n\
        show(\"own\", own());\n  printf(\"%d %d %d\\n\", here == table[0], (void *)here == own(), here(3) + moving(4));\n\
        return 0;\n}\n";
    let mut inputs = vec![t.pie("main.c", main), t.pie("show.c", SHOW), t.pie("moving.c", &moving(1))];
    inputs.push(t.pie("caller.c", "int moving(int);\nint caller(void) { return moving(1); }\n"));
    link(&t, &inputs, false);
    for statements in [40, 90, 200, 3] {
        t.pie("moving.c", &moving(statements));
        relink(&t, &inputs);
    }
}

/// While the program only calls the function, calls go through the jump.
/// An edit of another object that comes to point to it finds the function.
#[test]
fn a_pointer_an_edit_adds_finds_a_function_that_moved_before() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let user = |expression: &str| {
        format!("int moving(int);\nvoid show(const char *, void *);\nint user(void) {{ {expression} }}\n")
    };
    let main = "#include <stdio.h>\nint moving(int);\nint user(void);\n\
        void show(const char *, void *);\n\
        int main(void) { show(\"show\", show); printf(\"%d\\n\", user() + moving(4)); return 0; }\n";
    let plain = moving(1).replace("return moving;", "return 0;");
    let mut inputs = vec![t.pie("main.c", main), t.pie("show.c", SHOW), t.pie("moving.c", &plain)];
    inputs.push(t.pie("user.c", &user("return moving(1);")));
    link(&t, &inputs, false);
    let grown = moving(40).replace("return moving;", "return 0;");
    t.pie("moving.c", &grown);
    relink(&t, &inputs);
    t.pie("user.c", &user("show(\"user\", moving); return moving(1);"));
    relink(&t, &inputs);
    t.pie("user.c", &user("return moving(2);"));
    relink(&t, &inputs);
}

/// What loads a shared library asks for its functions' addresses by name.
#[test]
fn a_shared_librarys_moved_function_is_found_by_its_name() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let library = |t: &mut TestDir, statements| {
        let source = moving(statements) + "int twice(int x) { return moving(x) * 2; }\n";
        t.obj("moving.c", &source, &["-O0", "-fPIC", "-ffunction-sections"])
    };
    let object = library(&mut t, 1);
    let main = "#include <stdio.h>\nint moving(int);\nint twice(int);\nvoid *own(void);\nvoid show(const char *, void *);\n\
        int main(void) {\n  int (*volatile here)(int) = moving;\n  show(\"main\", here);\n  show(\"own\", own());\n\
        printf(\"%d %d\\n\", (void *)here == own(), twice(3) + moving(4));\n  return 0;\n}\n";
    let program = [t.pie("main.c", main), t.pie("show.c", SHOW)];
    let link = |t: &TestDir, name: &str| {
        let flags = ["-shared", "-Wl,-soname,libmoving.so"];
        checked_log(super::incremental_driver(t, "cc", &flags, "out.so", name).arg(&object))
    };
    let run = |t: &TestDir, name: &str| {
        let directory = t.path(&format!("run-{name}"));
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::copy(t.path(name), directory.join("libmoving.so")).unwrap();
        let image = directory.join("program");
        let mut command = Command::new("cc");
        command.args(&program).arg("-pie").arg("-o").arg(&image).arg(directory.join("libmoving.so"));
        bald_test_support_base::elf_core::output_ok(
            command.arg(format!("-Wl,-rpath,{}", directory.display())),
            "link the program",
        );
        stdout(&image, &[])
    };
    link(&t, "out.so");
    for statements in [40, 90] {
        library(&mut t, statements);
        let log = link(&t, "out.so");
        link(&t, "fresh.so");
        assert_eq!(route(&log), "replace", "{log}");
        assert_eq!(run(&t, "out.so"), run(&t, "fresh.so"), "{log}");
    }
}

/// More objects than a patch lays out call the function: all by the jump,
/// also where they call through its slot, and one or all may point to it.
#[test]
fn a_function_many_objects_name_moves_with_its_pointers() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let plain = |statements| moving(statements).replace("return moving;", "return 0;");
    let calls: String = (0..80).map(|i| format!("  sum += call{i}();\n")).collect();
    let names: String = (0..80).map(|i| format!("int call{i}(void);\n")).collect();
    let main = format!(
        "#include <stdio.h>\n{names}int main(void) {{\n  int sum = 0;\n{calls}  printf(\"%d\\n\", sum);\n  return 0;\n}}\n"
    );
    let mut inputs = vec![t.pie("main.c", &main), t.pie("moving.c", &plain(1))];
    for i in 0..80 {
        let source = format!("int moving(int);\nint call{i}(void) {{ return moving({i}); }}\n");
        let slots: &[&str] = if i % 2 == 0 { &["-fno-plt"] } else { &[] };
        inputs.push(t.obj(&format!("call{i}.c"), &source, &[super::FLAGS, slots].concat()));
    }
    link(&t, &inputs, false);
    t.pie("moving.c", &plain(40));
    relink_and_compare(&t, &inputs, "replace");
    let points = "int moving(int);\nint (*volatile pointer)(int) = moving;\nint call7(void) { return pointer(7); }\n";
    t.pie("call7.c", points);
    relink_and_compare(&t, &inputs, "replace");
    t.pie("moving.c", &plain(150));
    relink_and_compare(&t, &inputs, "replace");
}

/// A reference of each kind to a function is one to where it is, however
/// the link wrote it: an address in code by its distance, an immediate or
/// a slot, which calls read too, and words of data that the loader
/// relocates, or that hold a distance.
#[test]
fn each_kind_of_pointer_finds_a_moved_function() {
    let main = "#include <stdio.h>\nint moving(int), again(int);\nvoid *own(void);\nvoid show(const char *, void *);\n\
        int (*table[])(int) = {again, moving, 0};\nint (*const fixed[])(int) = {moving, 0};\nextern const int apart;\n\
        __asm__(\".section .rodata\\n.p2align 2\\napart: .long moving - .\\n.previous\\n\");\n\
        static void *loaded(void) { void *p; __asm__(\"mov moving@GOTPCREL(%%rip), %0\" : \"=r\"(p)); return p; }\n\
        static int same(void *p) {\n  int same;\n\
        \x20 __asm__(\"cmp moving@GOTPCREL(%%rip), %1; sete %b0; movzbl %b0, %0\" : \"=q\"(same) : \"r\"(p) : \"cc\");\n  return same;\n}\n\
        int main(void) {\n  int (*volatile here)(int) = moving;\n  show(\"code\", here);\n  show(\"data\", table[0]);\n\
        show(\"fixed\", fixed[0]);\n  show(\"loaded\", loaded());\n  show(\"apart\", (char *)&apart + apart);\n\
        printf(\"%d %d %d %d %d %d\\n\", here == again, here == table[0], here == table[1], here == loaded(),\n\
        (void *)here == own(), same(own()));\n  printf(\"%d %d\\n\", here(3) + moving(4), again(5));\n  return 0;\n}\n";
    let source = |statements| moving(statements) + "int again(int) __attribute__((alias(\"moving\")));\n";
    for (code, image) in [
        ("-fPIE", &["-pie"][..]),
        ("-fPIE", &["-pie", "-Wl,--no-relax"]),
        ("-fPIE", &["-pie", "-Wl,-z,pack-relative-relocs"]),
        ("-fPIE", &["-pie", "-Wl,-z,pack-relative-relocs,--no-relax"]),
        ("-fno-pie", &["-no-pie"]),
        ("-fno-pie", &["-no-pie", "-Wl,--no-relax"]),
        ("-fno-pie", &["-no-pie", "-rdynamic"]),
    ] {
        let Some(mut t) = TestDir::x86_64() else { return };
        let flags = ["-O0", code, "-ffunction-sections", "-fdata-sections"];
        let calls = [&flags[..], &["-fno-plt"]].concat();
        t.obj("moving.c", &source(1), &flags);
        let caller = t.obj("caller.c", "int moving(int);\nint caller(void) { return moving(1); }\n", &calls);
        let main = t.obj("main.c", main, &calls);
        let inputs = [main, t.obj("show.c", SHOW, &flags), t.path("moving.o"), caller];
        super::driver_relink(&t, image, "out", "out", &inputs);
        // (With as little to do again it may go back to where it was.)
        for statements in [40, 90, 1, 90, 200] {
            t.obj("moving.c", &source(statements), &flags);
            let log = super::driver_relink(&t, image, "out", "out", &inputs);
            super::driver_relink(&t, image, "out", "fresh", &inputs);
            assert_eq!(route(&log), "replace", "{image:?}: {log}");
            assert!(log.contains("1 objects changed, 0 added"), "{image:?}: {log}");
            let [out, fresh] = ["out", "fresh"].map(|name| stdout(&t.path(name), &[]));
            assert_eq!(out, fresh, "{image:?} {statements}: {log}");
            assert!(out.contains("\n1 1 1 1 1 1\n"), "{out}");
            assert_loads_like(&t.path("out"), &t.path("fresh"));
        }
    }
}

/// Of a pointer the patch cannot write over where it is, a distance from
/// the table of slots or another name the command line gives the function,
/// all pointers still change or none: what names the function is laid out
/// again, or the link runs in full.
#[test]
fn a_pointer_not_written_over_in_place_equals_the_others() {
    let apart = "static void *apart(void) {\n  char *base, *distance;\n\
        \x20 __asm__(\"lea _GLOBAL_OFFSET_TABLE_(%%rip), %0; movabs $moving@GOTOFF, %1\" : \"=r\"(base), \"=r\"(distance));\n\
        \x20 return base + (long)distance;\n}\n";
    let named = "int other(int);\nstatic void *apart(void) { return other; }\n";
    for (apart, link) in [(apart, &["-pie"][..]), (named, &["-pie", "-Wl,--defsym=other=moving"])] {
        let Some(mut t) = TestDir::x86_64() else { return };
        let main = format!(
            "#include <stdio.h>\nint moving(int);\nvoid *own(void);\nvoid show(const char *, void *);\n{apart}\
             int (*table[])(int) = {{moving, 0}};\nint main(void) {{\n  show(\"table\", table[0]);\n\
             printf(\"%d %d %d\\n\", apart() == own(), apart() == (void *)table[0], table[0](3));\n  return 0;\n}}\n"
        );
        let inputs = [t.pie("main.c", &main), t.pie("show.c", SHOW), t.pie("moving.c", &moving(1))];
        super::driver_relink(&t, link, "out", "out", &inputs);
        for statements in [40, 90] {
            t.pie("moving.c", &moving(statements));
            let log = super::driver_relink(&t, link, "out", "out", &inputs);
            super::driver_relink(&t, link, "out", "fresh", &inputs);
            let [out, fresh] = ["out", "fresh"].map(|name| stdout(&t.path(name), &[]));
            assert_eq!(out, fresh, "{link:?}: {log}");
            assert!(out.contains("\n1 1 "), "{out}");
            assert!(!log.contains("1 objects changed, 0 added") || route(&log) == "full", "{link:?}: {log}");
        }
    }
}
