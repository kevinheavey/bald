//! Which file's copy of an inline function a patched program has. A full link keeps the first one.
#![cfg(target_os = "linux")]
use crate::support::{checked, scratch, stdout_of};
use bald_test_support_base::elf_tools::available;
use bald_test_support_host_tools::skip_unless;

/// An inline function `name` that returns `value`.
fn copy(name: &str, value: &str) -> String {
    format!("__attribute__((noinline)) inline int {name}() {{ return {value}; }}\n")
}

/// Link `main.cc` and the other files of the first of `steps`, and again with what each further step gives anew. Each
/// one prints the text that goes with it, as a full link's program does, and all after the first are patches.
fn follow(main: &str, steps: &[(&[(&str, String)], &str)]) {
    skip_unless!(available("g++"), "skipping: g++ not available");
    for (linker, collect) in [("bfd", ""), ("lld", ""), ("bfd", ",--gc-sections"), ("lld", ",--gc-sections")] {
        let temp = scratch(&["ld.bfd", "ld.lld"]);
        let dir = temp.path();
        let compile = |name: &str, text: &str| {
            std::fs::write(dir.join(format!("{name}.cc")), text).unwrap();
            checked(dir, "g++", "0", &["-w", "-O1", "-fPIE", "-ffunction-sections", "-c", &format!("{name}.cc")]);
        };
        compile("main", &format!("#include <cstdio>\n{main}"));
        let (path, cache) = (format!("-B{}", dir.display()), dir.join("cache"));
        let objects: Vec<String> = steps[0].0.iter().map(|(name, _)| format!("{name}.o")).collect();
        let link = |out: &str, cache: &str, more: &str| {
            let (linker, more) = (format!("-fuse-ld={linker}"), format!("-Wl,--no-fork{collect}{more}"));
            let mut options = vec![path.as_str(), &linker, "-pie", "main.o"];
            options.extend(objects.iter().map(String::as_str));
            checked(dir, "g++", cache, &[&options[..], &["-o", out, &more]].concat())
        };
        for (at, (edits, printed)) in steps.iter().enumerate() {
            edits.iter().for_each(|(name, text)| compile(name, text));
            let stats = link("prog", cache.to_str().unwrap(), ",--incremental,--stats");
            link("fresh", "0", "");
            assert_eq!(stdout_of(&dir.join("fresh")), *printed, "the full link of step {at}");
            assert_eq!(stdout_of(&dir.join("prog")), *printed, "step {at} with {linker}{collect}\n{stats}");
            assert_eq!(stats.contains("replace-link"), at > 0, "{stats}");
        }
    }
}

const MAIN: &str =
    "int a(), b(), z();\nint k(int x) { return x; }\nint main() { printf(\"%d %d %d\\n\", a(), b(), z()); }\n";

/// `z` has the program's copy of `f`, and the equal one of `a` is ahead of it. An edit gives `b`, between the two, another
/// `f` and another `g`. It takes `g` from `z`, but not `f`.
#[test]
fn a_file_behind_an_equal_copy_does_not_take_the_name() {
    let of_a = copy("f", "1") + "int a() { return f(); }\n";
    let of_z = copy("f", "1") + &copy("g", "1") + "int z() { return f() * 10 + g(); }\n";
    let of_b = copy("f", "2") + &copy("g", "2") + "int b() { return f() * 10 + g(); }\n";
    follow(
        MAIN,
        &[
            (
                &[("a", "int a() { return 0; }\n".into()), ("b", "int b() { return 0; }\n".into()), ("z", of_z)],
                "0 0 11\n",
            ),
            (&[("a", of_a)], "1 0 11\n"),
            (&[("b", of_b)], "1 12 12\n"),
        ],
    );
}

/// As above, but `z` is laid out again because `b` no longer has the first copy of `g`.
#[test]
fn nor_does_it_when_another_name_moves_to_the_holder() {
    let of_a = copy("f", "1") + "int a() { return f(); }\n";
    let of_z = copy("f", "1") + &copy("g", "3") + "int z() { return f() * 10 + g(); }\n";
    let before = copy("g", "4") + "int b() { return g(); }\n";
    let after = copy("f", "2") + "int b() { return f(); }\n";
    follow(
        MAIN,
        &[
            (&[("a", "int a() { return 0; }\n".into()), ("b", before), ("z", of_z)], "0 4 14\n"),
            (&[("a", of_a)], "1 4 14\n"),
            (&[("b", after)], "1 1 13\n"),
        ],
    );
}

/// `f` moves from `a` to `z`, whose copy is longer, and leaves a jump for `b`. Then `g` moves to `z` as well, and a last
/// edit has `z` laid out again. The jump stays.
#[test]
fn the_jump_to_a_moved_copy_stays_while_its_file_gets_more_names() {
    let of_a = |more: String, value: &str| format!("{more}int a() {{ return {value}; }}\n");
    let of_z = copy("f", "k(1) + k(2) + k(3)") + &copy("g", "7") + &copy("h", "8");
    let of_z = format!("int k(int);\n{of_z}int z() {{ return f() + g() + h(); }}\n");
    let of_b = "int f();\nint b() { return f(); }\n".to_string();
    let all = copy("f", "1") + &copy("g", "2") + &copy("h", "8");
    follow(
        MAIN,
        &[
            (&[("a", of_a(all, "f() + g() + h()")), ("b", of_b), ("z", of_z)], "11 1 11\n"),
            (&[("a", of_a(copy("g", "2") + &copy("h", "8"), "g() + h()"))], "10 6 16\n"),
            (&[("a", of_a(copy("h", "8"), "h()"))], "8 6 21\n"),
            (&[("a", of_a(copy("g", "5") + &copy("h", "9"), "g() + h()"))], "14 6 20\n"),
        ],
    );
}
