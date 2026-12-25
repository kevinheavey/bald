#![cfg(target_os = "linux")]
use crate::support::{checked, scratch, stdout_of};
use bald_test_support_base::elf_tools::available;
use bald_test_support_host_tools::skip_unless;

fn sorted_lines(text: &str) -> Vec<&str> {
    let mut lines: Vec<&str> = text.lines().collect();
    lines.sort_unstable();
    lines
}

/// GNU ld loads archive members in the order the link comes to need them,
/// and that order is the order of their `.init_array` entries, so of their
/// constructors. `libreg.a` holds `m1.o` (defines `f1`, a constructor) before
/// `m2.o` (defines `f2`, which calls `f1`, a constructor). In the ld.lld
/// driver the constructors of different members may follow Bald's own member
/// load order (clanker-docs/output-order-policy.md). A patched program must
/// run them in a fresh link's order under either driver.
#[test]
fn patch_follows_the_archive_member_load_order_an_edit_changes() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    for (personality, driver, flags) in
        [("GNU", "gcc", vec!["-B", "-fuse-ld=bfd"]), ("ld.lld", "clang", vec!["-fuse-ld=lld", "--ld-path="])]
    {
        if !available(driver) {
            eprintln!("skipping: {personality}: {driver} not available");
            continue;
        }
        let temp = scratch(&["ld.bfd", "ld.lld"]);
        let dir = temp.path();
        let gnu = personality == "GNU";
        // GNU's order is exact. The ld.lld driver keeps main.o's output and
        // runs each member's constructor once.
        let expect = |actual: String, gnu_order: &str, context: &str| {
            if gnu {
                assert_eq!(actual, gnu_order, "{context}");
            } else {
                assert_eq!(sorted_lines(&actual), sorted_lines(gnu_order), "{context}");
            }
        };
        let flags: Vec<String> = (flags.iter())
            .map(|flag| match *flag {
                "-B" => format!("-B{}", dir.display()),
                "--ld-path=" => format!("--ld-path={}", dir.join("ld.lld").display()),
                other => other.to_owned(),
            })
            .collect();
        let cache = dir.join("cache");
        let cache = cache.to_str().unwrap();
        let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
        write(
            "m1.c",
            "#include <stdio.h>\nint f1(int x) { return x + 1; }\n\
             __attribute__((constructor)) static void init1(void) { puts(\"init m1\"); }\n",
        );
        write(
            "m2.c",
            "#include <stdio.h>\nint f1(int);\nint f2(int x) { return f1(x) + 2; }\n\
             __attribute__((constructor)) static void init2(void) { puts(\"init m2\"); }\n",
        );
        write(
            "main.c",
            "#include <stdio.h>\nint f1(int), f2(int);\nint main(void) { printf(\"%d %d\\n\", f1(1), f2(2)); return 0; }\n",
        );
        checked(dir, "gcc", "0", &["-O1", "-c", "m1.c", "m2.c", "main.c"]);
        checked(dir, "ar", "0", &["rcs", "libreg.a", "m1.o", "m2.o"]);
        let link = |out: &str, cache: &str, extra: &str| {
            let mut args: Vec<&str> = flags.iter().map(String::as_str).collect();
            args.extend(["main.o", "libreg.a", "-o", out, extra]);
            checked(dir, driver, cache, &args)
        };
        link("prog", cache, "-Wl,--incremental,--no-fork");
        expect(stdout_of(&dir.join("prog")), "init m1\ninit m2\n2 5\n", &format!("{personality}: the first link"));
        // The edit: main no longer calls f1 itself, and grows.
        write(
            "main.c",
            "#include <stdio.h>\nint f2(int);\nint main(void) { volatile int s = 0;\n\
             for (int i = 0; i < 9; i++) s += i;\nprintf(\"%d %d\\n\", s, f2(2)); return 0; }\n",
        );
        checked(dir, "gcc", "0", &["-O1", "-c", "main.c"]);
        let stats = link("prog", cache, "-Wl,--incremental,--no-fork,--stats");
        link("fresh", "0", "-Wl,--no-fork");
        let fresh = stdout_of(&dir.join("fresh"));
        expect(fresh.clone(), "init m2\ninit m1\n36 5\n", &format!("{personality}: the fresh link"));
        assert_eq!(
            stdout_of(&dir.join("prog")),
            fresh,
            "{personality}: the patched program runs the constructors in the fresh link's order\n{stats}"
        );
    }
}

/// b.c keeps a pointer to `five` in a constant table (`.data.rel.ro`), and the
/// changed a.o names the folded `other`: the unchanged b.o's table must follow
/// `five`'s new body.
#[test]
fn lld_icf_patch_repoints_a_table_at_a_changed_function_others_were_folded_into() {
    skip_unless!(available("gcc") && available("clang"), "skipping: gcc or clang not available");
    let temp = scratch(&["ld", "ld.lld"]);
    let dir = temp.path();
    let cache = dir.join("cache");
    let cache = cache.to_str().unwrap();
    let ld_path = format!("--ld-path={}", dir.join("ld.lld").display());
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    let a = |body: &str| {
        format!("int five(int x) {{ return {body}; }}\nint other(int);\nint run_a(int x) {{ return other(x); }}\n")
    };
    write("a.c", &a("x * 5 + 2"));
    write(
        "b.c",
        "int other(int x) { return x * 5 + 2; }\nint five(int);\n\
         int (*const table[])(int) = { five };\nint run_b(int x) { return table[0](x); }\n",
    );
    write(
        "main.c",
        "#include <stdio.h>\nint run_a(int), run_b(int);\n\
         int main(void) { printf(\"%d %d\\n\", run_a(4), run_b(4)); return 0; }\n",
    );
    checked(dir, "gcc", "0", &["-O1", "-fPIE", "-ffunction-sections", "-c", "a.c", "b.c", "main.c"]);
    let link = |out: &str, cache: &str, extra: &str| {
        checked(
            dir,
            "clang",
            cache,
            &["-fuse-ld=lld", &ld_path, "main.o", "a.o", "b.o", "-Wl,--icf=all", "-o", out, extra],
        )
    };
    link("prog", cache, "-Wl,--incremental,--no-fork");
    assert_eq!(stdout_of(&dir.join("prog")), "22 22\n");
    write("a.c", &a("x * 3 + 1"));
    checked(dir, "gcc", "0", &["-O1", "-fPIE", "-ffunction-sections", "-c", "a.c"]);
    let stats = link("prog", cache, "-Wl,--incremental,--no-fork,--stats");
    link("fresh", "0", "-Wl,--no-fork");
    assert_eq!(stdout_of(&dir.join("fresh")), "22 13\n", "the fresh link");
    assert_eq!(
        stdout_of(&dir.join("prog")),
        "22 13\n",
        "the patched program calls the old body of five through b.o's table\n{stats}"
    );
}

/// Edits `main.c` in turn, each linked through one cache and afresh: the
/// programs must print the same. `linker` picks the personality. Returns the statistics of each relink.
fn follow(linker: &str, eager: &str, members: &[(&str, &str)], edits: &[(&str, &str)]) -> Vec<String> {
    let temp = scratch(&["ld", "ld.bfd"]);
    let dir = temp.path();
    let cache = dir.join("cache");
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    let compile = |name: &str| checked(dir, "gcc", "0", &["-O1", "-fPIE", "-ffunction-sections", "-c", name]);
    write("eager.c", eager);
    compile("eager.c");
    let mut archive = vec!["rcs".to_owned(), "libreg.a".to_owned()];
    for (name, text) in members {
        write(name, text);
        compile(name);
        archive.push(name.replace(".c", ".o"));
    }
    checked(dir, "ar", "0", &archive.iter().map(String::as_str).collect::<Vec<_>>());
    let path = format!("-B{}", dir.display());
    let link = |out: &str, cache: &str, extra: &str| {
        let args = [&path, linker, "-pie", "-Wl,--gc-sections", "eager.o", "main.o", "libreg.a", "-o", out, extra];
        checked(dir, "gcc", cache, &args)
    };
    let mut stats = Vec::new();
    for (body, expected) in edits {
        write("main.c", &format!("#include <stdio.h>\nint base(int), extra(int), more(int), other(int);\n{body}\n"));
        compile("main.c");
        stats.push(link("prog", cache.to_str().unwrap(), "-Wl,--incremental,--no-fork,--stats"));
        link("fresh", "0", "-Wl,--no-fork");
        assert_eq!(stdout_of(&dir.join("fresh")), *expected, "the fresh link of {body}");
        assert_eq!(stdout_of(&dir.join("prog")), *expected, "the relink of {body}\n{}", stats.last().unwrap());
    }
    stats
}

const REGISTERS: &str = "#include <stdio.h>\nint base(int x) { return x + 1; }\nint extra(int x) { return x * 10; }\n\
    int more(int x) { return x * 100; }\n__attribute__((constructor)) static void init(void) { puts(\"init reg\"); }\n";

/// A member with a constructor, some functions of which nothing used, as
/// Rust's standard library is. A patch adds one of them; the next edit asks
/// for another. The member loads where it did, for an object before the
/// archive asks for it whatever the edited one does.
#[test]
fn a_member_with_a_constructor_gives_one_function_after_another_to_patches() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    for linker in ["-fuse-ld=bfd", "-O1"] {
        let stats = follow(
            linker,
            "int base(int);\nint first(int x) { return base(x); }\n",
            &[("reg.c", REGISTERS)],
            &[
                ("int main(void) { printf(\"%d\\n\", base(1)); }", "init reg\n2\n"),
                ("int main(void) { printf(\"%d\\n\", base(2)); }", "init reg\n3\n"),
                ("int main(void) { printf(\"%d\\n\", base(2) + extra(1)); }", "init reg\n13\n"),
                ("int main(void) { printf(\"%d\\n\", base(2) + extra(1) + more(1)); }", "init reg\n113\n"),
                ("int main(void) { printf(\"%d\\n\", base(2) + more(2)); }", "init reg\n203\n"),
            ],
        );
        for relink in &stats[2..] {
            assert!(relink.contains("replace-link"), "the relink did not patch\n{relink}");
        }
    }
}

/// Of two members with constructors, a patch has added a function of the one
/// loaded first when an edit asks only for the other, which asks for it.
#[test]
fn a_member_a_patch_added_to_loads_after_another_the_edit_asks_for_first() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let other = "#include <stdio.h>\nint base(int);\nint other(int x) { return base(x) * 1000; }\n\
        __attribute__((constructor)) static void init(void) { puts(\"init other\"); }\n";
    let main = |sum: &str| format!("int main(void) {{ int n = {sum}; printf(\"%d\\n\", n); }}");
    let bodies = [
        main("base(1)") + "\nint tail(void) { return other(1); }",
        main("base(2)") + "\nint tail(void) { return other(1); }",
        main("base(2) + extra(1)") + "\nint tail(void) { return other(1); }",
        main("113") + "\nint tail(void) { return other(1); }",
        main("base(2) + more(1)") + "\nint tail(void) { return other(1); }",
    ];
    let outputs = ["2\n", "3\n", "13\n", "113\n", "103\n"];
    let orders = ["init reg\ninit other\n", "init other\ninit reg\n"];
    let expected: Vec<String> =
        outputs.iter().enumerate().map(|(i, n)| orders[usize::from(i == 3)].to_owned() + n).collect();
    let edits: Vec<(&str, &str)> = bodies.iter().map(String::as_str).zip(expected.iter().map(String::as_str)).collect();
    // (Only GNU ld's driver promises an order between members.)
    follow("-fuse-ld=bfd", "int unrelated;\n", &[("reg.c", REGISTERS), ("other.c", other)], &edits);
}

/// Two members define a name weakly, and the link keeps the one that it loads first. The second member asks for the
/// first. An edit that asks for the first member directly has GNU ld load that before the second.
#[test]
fn an_edit_that_loads_a_member_sooner_binds_to_its_weak_definition() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let first = "int base(int x) { return x; }\n__attribute__((weak)) int extra(int x) { return x + 100; }\n";
    let second = |grouped: &str| {
        format!(
            "int base(int);\nint other(int x) {{ return base(x) * 2; }}\n\
             __attribute__((weak{grouped})) int extra(int x) {{ return x + 200; }}\n"
        )
    };
    // One of the two can be in a COMDAT group, which the other is not part of.
    for grouped in ["", ", section(\".text.extra,\\\"axG\\\",@progbits,extra,comdat#\")"] {
        let main = |sum: &str| {
            format!(
                "__attribute__((weak)) int extra(int);\nint main(void) {{ int n = {sum}; printf(\"%d\\n\", n + extra(0)); }}"
            )
        };
        let bodies = [main("other(1)"), main("other(2)"), main("other(3) + base(0)")];
        let edits = [(bodies[0].as_str(), "202\n"), (&bodies[1], "204\n"), (&bodies[2], "106\n")];
        let stats = follow("-fuse-ld=bfd", "int unrelated;\n", &[("a.c", first), ("b.c", &second(grouped))], &edits);
        assert!(!stats[2].contains("replace-link"), "{}", stats[2]);
    }
}

/// As in [`an_edit_that_loads_a_member_sooner_binds_to_its_weak_definition`], but both definitions are copies of one
/// group, as two files have of an inline function. A patch may keep the other copy if both are the same, though each
/// file has the text elsewhere. Files that are built with other macros have copies that differ.
#[test]
fn an_edit_that_loads_a_member_sooner_keeps_a_copy_that_is_the_same() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let copy = |text: &str, value: u32| {
        format!(
            "int puts(const char *);\n\
             __attribute__((weak, section(\".text.extra,\\\"axG\\\",@progbits,extra,comdat#\"))) int extra(int x)\n\
             {{ puts(\"{text}\"); return x + {value}; }}\n"
        )
    };
    let first = copy("text", 100) + "int base(int x) { return x; }\n";
    for (text, value) in [("text", 100), ("next", 100), ("text", 200)] {
        let second = "int puts(const char *);\nvoid unused(void) { puts(\"before\"); }\n\
            int base(int);\nint other(int x) { return base(x) * 2; }\n"
            .to_owned()
            + &copy(text, value);
        let main = |sum: &str| {
            format!(
                "__attribute__((weak)) int extra(int);\nint main(void) {{ int n = {sum}; printf(\"%d\\n\", n + extra(0)); }}"
            )
        };
        let bodies = [main("other(1)"), main("other(2)"), main("other(3) + base(0)")];
        let printed =
            [format!("{text}\n{}\n", value + 2), format!("{text}\n{}\n", value + 4), "text\n106\n".to_owned()];
        let edits: Vec<(&str, &str)> =
            bodies.iter().map(String::as_str).zip(printed.iter().map(String::as_str)).collect();
        let stats = follow("-fuse-ld=bfd", "int unrelated;\n", &[("a.c", &first), ("b.c", &second)], &edits);
        assert_eq!(stats[2].contains("replace-link"), (text, value) == ("text", 100), "{}", stats[2]);
    }
}

/// The image has a function from a member that the link loaded for another one. An edit that asks for the function
/// itself has the link load the first member that defines it, as LLD does, with that one's constructor.
#[test]
fn a_first_request_loads_the_first_member_that_defines_the_name() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let first = "#include <stdio.h>\n__attribute__((weak)) int extra(int x) { return x + 100; }\n\
        __attribute__((constructor)) static void init(void) { puts(\"init first\"); }\n";
    let second = "int other(int x) { return x * 2; }\nint extra(int x) { return x + 200; }\n";
    let main = |sum: &str| format!("int main(void) {{ int n = {sum}; printf(\"%d\\n\", n); }}");
    let bodies = [main("other(1)"), main("other(2)"), main("extra(0) + other(3)")];
    let edits = [(bodies[0].as_str(), "2\n"), (&bodies[1], "4\n"), (&bodies[2], "init first\n206\n")];
    follow("-O1", "int unrelated;\n", &[("a.c", first), ("b.c", second)], &edits);
}

/// A member that the link loads anyway gets a definition for which it loaded a later member before. A full link does not
/// load the later one then. An object after the archive that defines the name weakly does not change this.
#[test]
fn a_definition_in_an_earlier_member_drops_the_later_one() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let temp = scratch(&["ld"]);
    let dir = temp.path();
    let write = |name: &str, text: &str| {
        std::fs::write(dir.join(name), text).unwrap();
        checked(dir, "gcc", "0", &["-O1", "-fPIE", "-ffunction-sections", "-c", name]);
    };
    write(
        "main.c",
        "#include <stdio.h>\nint base(int), extra(int), late(int);\n\
         int main(void) { int n = base(1) + extra(1) + late(0); printf(\"%d\\n\", n); }\n",
    );
    write(
        "b.c",
        "#include <stdio.h>\nint extra(int x) { return x + 100; }\n\
         __attribute__((constructor)) static void init(void) { puts(\"init later\"); }\n",
    );
    write("late.c", "__attribute__((weak)) int extra(int x) { return x + 1000; }\nint late(int x) { return x; }\n");
    let path = format!("-B{}", dir.display());
    let link = |out: &str, cache: &str, extra: &str| {
        checked(dir, "gcc", cache, &[&path, "-pie", "main.o", "libreg.a", "late.o", "-o", out, extra])
    };
    let cache = dir.join("cache");
    let base = |body: &str| format!("int base(int x) {{ return x * {body}; }}\n");
    let defines = "__attribute__((weak)) int extra(int x) { return x + 200; }\n";
    for (first, expected) in [
        (base("2"), "init later\n103\n"),
        (base("3 + (x > 90 ? x * 7 : x / 5)"), "init later\n104\n"),
        (base("3") + defines, "204\n"),
    ] {
        write("a.c", &first);
        checked(dir, "ar", "0", &["rcs", "libreg.a", "a.o", "b.o"]);
        let stats = link("prog", cache.to_str().unwrap(), "-Wl,--incremental,--no-fork,--stats");
        link("fresh", "0", "-Wl,--no-fork");
        assert_eq!(stdout_of(&dir.join("fresh")), expected, "the fresh link");
        assert_eq!(stdout_of(&dir.join("prog")), expected, "{stats}");
    }
}

/// The link loads a member for its weak definition, which then loses to a strong one after the archive. Without that
/// definition a full link does not load the member. The image has the name from elsewhere, before and after.
#[test]
fn a_member_goes_with_the_losing_definition_that_loaded_it() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let temp = scratch(&["ld"]);
    let dir = temp.path();
    let write = |name: &str, text: &str| {
        std::fs::write(dir.join(name), text).unwrap();
        checked(dir, "gcc", "0", &["-O1", "-fPIE", "-c", name]);
    };
    write(
        "main.c",
        "#include <stdio.h>\nint extra(int);\nint main(void) { int n = extra(1); printf(\"%d\\n\", n); }\n",
    );
    write("late.c", "int extra(int x) { return x + 1000; }\n");
    let path = format!("-B{}", dir.display());
    let link = |out: &str, cache: &str, extra: &str| {
        checked(dir, "gcc", cache, &[&path, "-pie", "main.o", "libreg.a", "late.o", "-o", out, extra])
    };
    let cache = dir.join("cache");
    let member = |number: u32, weak: &str| {
        format!(
            "#include <stdio.h>\n{weak}\n\
             __attribute__((constructor)) static void init(void) {{ printf(\"init %d\\n\", {number}); }}\n"
        )
    };
    let weak = "__attribute__((weak)) int extra(int x) { return x + 100; }";
    for (text, expected) in [
        (member(1, weak), "init 1\n1001\n"),
        (member(2, weak), "init 2\n1001\n"),
        (member(3, "int unrelated(int x) { return x + 100; }"), "1001\n"),
    ] {
        write("a.c", &text);
        checked(dir, "ar", "0", &["rcs", "libreg.a", "a.o"]);
        let stats = link("prog", cache.to_str().unwrap(), "-Wl,--incremental,--no-fork,--stats");
        link("fresh", "0", "-Wl,--no-fork");
        assert_eq!(stdout_of(&dir.join("fresh")), expected, "the fresh link");
        assert_eq!(stdout_of(&dir.join("prog")), expected, "{stats}");
    }
}

/// The edit asks for a function of a member that the link loads anyway, and so loads it sooner. What this unchanged
/// member asks for is asked for sooner then, too: LLD loads the first member that defines it, which it did not before.
#[test]
fn a_member_that_loads_sooner_asks_for_its_names_sooner() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let first = "#include <stdio.h>\nint extra(int x) { return x + 100; }\n\
        __attribute__((constructor)) static void init(void) { puts(\"init first\"); }\n";
    let second = "int base(int);\nint other(int x) { return base(x) + 1; }\n\
        __attribute__((weak)) int extra(int x) { return x + 200; }\n";
    let third = "int extra(int);\nint base(int x) { return extra(x) * 2; }\n";
    let main = |sum: &str| format!("int main(void) {{ int n = {sum}; printf(\"%d\\n\", n); }}");
    let bodies = [main("other(1)"), main("other(2)"), main("base(0); n += other(3)")];
    let edits = [(bodies[0].as_str(), "403\n"), (&bodies[1], "405\n"), (&bodies[2], "init first\n407\n")];
    follow("-O1", "int unrelated;\n", &[("a.c", first), ("b.c", third), ("c.c", second)], &edits);
}

/// A function moves to a member that the link loads anyway, but later. As something asks for the function, GNU ld loads
/// the member sooner now, and then another one for what it asks for.
#[test]
fn a_member_that_gets_a_wanted_function_loads_sooner() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let temp = scratch(&["ld.bfd"]);
    let dir = temp.path();
    let write = |name: &str, text: &str| {
        std::fs::write(dir.join(name), text).unwrap();
        checked(dir, "gcc", "0", &["-O1", "-fPIE", "-c", name]);
    };
    write(
        "main.c",
        "#include <stdio.h>\nint more(int), other(int), kept(int);\n\
         int main(void) { int n = more(1); n += other(1) + kept(1); printf(\"%d\\n\", n); }\n",
    );
    let base = "int extra(int);\nint base(int x) { return extra(x) * 2; }\n";
    write(
        "n.c",
        "#include <stdio.h>\nint extra(int x) { return x + 300; }\n\
         __attribute__((constructor)) static void init(void) { puts(\"init n\"); }\n",
    );
    write(
        "q.c",
        "int base(int);\nint other(int x) { return base(x) + 1; }\n\
         __attribute__((weak)) int extra(int x) { return x + 200; }\n",
    );
    let path = format!("-B{}", dir.display());
    let link = |out: &str, cache: &str, extra: &str| {
        checked(dir, "gcc", cache, &[&path, "-fuse-ld=bfd", "-pie", "main.o", "libreg.a", "-o", out, extra])
    };
    let cache = dir.join("cache");
    let kept = "int kept(int x) { return x; }\n";
    let more = |factor: u32| format!("int more(int x) {{ return x * {factor}; }}\n");
    for (m, o, expected) in [
        (base.to_owned(), more(100) + kept, "504\n"),
        (base.to_owned(), more(1000) + kept, "1404\n"),
        (base.to_owned() + &more(10), kept.to_owned(), "init n\n614\n"),
    ] {
        write("m.c", &m);
        write("o.c", &o);
        checked(dir, "ar", "0", &["rcs", "libreg.a", "m.o", "n.o", "o.o", "q.o"]);
        let stats = link("prog", cache.to_str().unwrap(), "-Wl,--incremental,--no-fork,--stats");
        link("fresh", "0", "-Wl,--no-fork");
        assert_eq!(stdout_of(&dir.join("fresh")), expected, "the fresh link");
        assert_eq!(stdout_of(&dir.join("prog")), expected, "{stats}");
    }
}

/// Links `main.o value.o libreg.a ./libshared.so late.o` as `linker` after each edit of `files`. The archive has the
/// `members`. The program has to print what one of a full link prints. Returns the statistics of the last relink.
fn after_edits(linker: &str, members: [&str; 2], files: &[(&str, &str)], edits: &[(&[(&str, &str)], &str)]) -> String {
    let temp = scratch(&["ld", "ld.bfd"]);
    let dir = temp.path();
    let write = |(name, text): &(&str, &str)| {
        std::fs::write(dir.join(name), format!("#include <stdio.h>\n{text}")).unwrap();
        checked(dir, "gcc", "0", &["-O1", "-fPIE", "-ffunction-sections", "-c", name]);
    };
    files.iter().for_each(write);
    checked(dir, "gcc", "0", &["-shared", "-fPIC", "shared.c", "-Wl,-soname,libshared.so", "-o", "libshared.so"]);
    let (path, cache) = (format!("-B{}", dir.display()), dir.join("cache"));
    let link = |out: &str, cache: &str, extra: &str| {
        let inputs = ["main.o", "value.o", "libreg.a", "./libshared.so", "late.o"];
        let options = [path.as_str(), linker, "-pie", "-Wl,--gc-sections,--hash-style=gnu,-rpath,$ORIGIN"];
        checked(dir, "gcc", cache, &[&options[..], &inputs, &["-o", out, extra]].concat())
    };
    let mut stats = String::new();
    for (edited, expected) in edits {
        edited.iter().for_each(write);
        checked(dir, "ar", "0", &[&["rcs", "libreg.a"], &members[..]].concat());
        stats = link("prog", cache.to_str().unwrap(), "-Wl,--incremental,--no-fork,--stats");
        link("fresh", "0", "-Wl,--no-fork");
        assert_eq!(stdout_of(&dir.join("fresh")), *expected, "the fresh link");
        assert_eq!(stdout_of(&dir.join("prog")), *expected, "{stats}");
    }
    stats
}

/// [`after_edits`] of `value.c` and of the member `m.c`.
fn beside_a_library(linker: &str, members: [&str; 2], files: &[(&str, &str)], versions: &[(&str, &str, &str)]) {
    let edits: Vec<_> = versions.iter().map(|&(value, m, prints)| ([("value.c", value), ("m.c", m)], prints)).collect();
    let edits: Vec<(&[(&str, &str)], &str)> = edits.iter().map(|(edit, prints)| (&edit[..], *prints)).collect();
    after_edits(linker, members, files, &edits);
}

const TWO: &str = "int value(void), late(void);\nint main(void) { printf(\"%d %d\\n\", value(), late()); return 0; }\n";
const UNRELATED: &str = "static int unrelated __attribute__((unused));\n";

/// LLD takes a name from a library behind the archive if nothing ahead of the library asked for it. So an object behind
/// the library does not keep a member that defines the name.
#[test]
fn a_library_behind_the_archive_takes_a_name_from_its_member() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let member = "int zero = 3;\nint offered(void) { return 1; }\n";
    let files = [
        ("main.c", TWO),
        ("late.c", "int offered(void);\nint late(void) { return offered(); }\n"),
        ("shared.c", "int offered(void) { return 2; }\n"),
        ("n.c", UNRELATED),
    ];
    let asks = |more: u32| format!("extern int zero;\nint value(void) {{ return zero + {more}; }}\n");
    let versions = [
        (&*asks(0), member, "3 1\n"),
        (&asks(1), member, "4 1\n"),
        ("int value(void) { return 5; }\n", member, "5 2\n"),
    ];
    beside_a_library("-O1", ["m.o", "n.o"], &files, &versions);
}

/// A hidden definition that the link collected hides another object's copy, too. Without it, the link exports the copy to
/// the library that looks for it.
#[test]
fn a_copy_is_exported_once_the_hidden_definition_goes() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let files = [
        (
            "main.c",
            "int value(void), asks(void);\nint main(void) { printf(\"%d %d\\n\", value(), asks()); return 0; }\n",
        ),
        ("late.c", "__attribute__((weak)) int hook(void) { return 7; }\n"),
        ("shared.c", "extern int hook(void) __attribute__((weak));\nint asks(void) { return hook ? hook() : -1; }\n"),
        ("n.c", UNRELATED),
    ];
    let hides = "__attribute__((visibility(\"hidden\"))) int hook(void) { return 1; }\n";
    let value = |hides: &str, value: u32| format!("{hides}int value(void) {{ return {value}; }}\n");
    let versions = [
        (&*value(hides, 4), UNRELATED, "4 -1\n"),
        (&value(hides, 5), UNRELATED, "5 -1\n"),
        (&value("", 6), UNRELATED, "6 7\n"),
    ];
    for linker in ["-fuse-ld=bfd", "-O1"] {
        beside_a_library(linker, ["m.o", "n.o"], &files, &versions);
    }
}

/// A member gets a function that is asked for before the one that loaded it. Its constructor then runs before that of the
/// member after it.
#[test]
fn a_member_that_gets_a_wanted_function_runs_its_constructor_sooner() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let init =
        |name: &str| format!("__attribute__((constructor)) static void init(void) {{ puts(\"init {name}\"); }}\n");
    let files = [
        ("main.c", TWO),
        ("late.c", UNRELATED),
        ("shared.c", UNRELATED),
        ("n.c", &format!("int base(void);\nint late(void) {{ return base() + 1; }}\n{}", init("n"))),
    ];
    let member = format!("int base(void) {{ return 1; }}\n{}", init("m"));
    let value = |value: u32| format!("int value(void) {{ return {value}; }}\n");
    let moved = member.clone() + &value(6);
    let versions = [
        (&*value(4), &*member, "init n\ninit m\n4 2\n"),
        (&value(5), &member, "init n\ninit m\n5 2\n"),
        (UNRELATED, &moved, "init m\ninit n\n6 2\n"),
    ];
    beside_a_library("-fuse-ld=bfd", ["m.o", "n.o"], &files, &versions);
}

/// A function moves to a member that the link loads anyway. The member before it defines the function too, and LLD takes
/// the first one.
#[test]
fn a_function_that_moves_to_a_member_can_come_from_an_earlier_one() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let files = [
        ("main.c", TWO),
        ("late.c", "int more(void), base(void);\nint late(void) { return more() * 10 + base(); }\n"),
        ("shared.c", UNRELATED),
        ("n.c", "int more(void) { return 3; }\n"),
    ];
    let base = "int base(void) { return 1; }\n";
    let both = format!("{base}__attribute__((weak)) int more(void) {{ return 2; }}\n");
    let versions = [
        ("int more(void) { return 1; }\nint value(void) { return 4; }\n", base, "4 11\n"),
        ("int more(void) { return 1; }\nint value(void) { return 5; }\n", base, "5 11\n"),
        ("int value(void) { return 6; }\n", &both, "6 31\n"),
    ];
    beside_a_library("-O1", ["n.o", "m.o"], &files, &versions);
}

/// A member loses a function to an object behind the archive. The next member defines it too, and loads for it, as the
/// link comes to the archive first.
#[test]
fn a_function_that_moves_behind_the_archive_can_come_from_the_next_member() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let base = "int base(void) { return 1; }\n";
    let both = format!("{base}int more(void) {{ return 2; }}\n");
    let late = |more: &str, value: u32| format!("{more}int late(void) {{ return {value}; }}\n");
    let weak = "__attribute__((weak)) int more(void) { return 4; }\n";
    let strong = "int more(void) { return 4; }\n";
    let value = "int more(void), base(void);\nint value(void) { return more() * 10 + base(); }\n";
    // Without the other definition, a patch does.
    for (next, moves, prints) in [("int more(void) { return 3; }\n", weak, "31 7\n"), (UNRELATED, strong, "41 7\n")] {
        let files = [("main.c", TWO), ("value.c", value), ("shared.c", UNRELATED), ("n.c", next)];
        let edits: [(&[(&str, &str)], &str); 3] = [
            (&[("m.c", &both), ("late.c", &late("", 5))], "21 5\n"),
            (&[("late.c", &late("", 6))], "21 6\n"),
            (&[("m.c", base), ("late.c", &late(moves, 7))], prints),
        ];
        let stats = after_edits("-fuse-ld=bfd", ["m.o", "n.o"], &files, &edits);
        assert_eq!(stats.contains("replace-link"), next == UNRELATED, "{stats}");
    }
}

/// Two objects define a function that nothing used, so that the link collected both. An edit uses it in the object with
/// the weak definition, but the other object's strong one wins.
#[test]
fn a_collected_strong_definition_wins_over_the_weak_one_beside_a_new_use() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let files = [
        ("main.c", TWO),
        ("late.c", "int more(void) { return 3; }\nint late(void) { return 1; }\n"),
        ("shared.c", UNRELATED),
        ("n.c", UNRELATED),
    ];
    for grouped in ["", ", section(\".text.more,\\\"axG\\\",@progbits,more,comdat#\")"] {
        let value = |value: &str| {
            format!(
                "__attribute__((weak, noinline{grouped})) int more(void) {{ return 2; }}\nint value(void) {{ return {value}; }}\n"
            )
        };
        let versions = [
            (&*value("4"), UNRELATED, "4 1\n"),
            (&value("5"), UNRELATED, "5 1\n"),
            (&value("more() * 10"), UNRELATED, "30 1\n"),
        ];
        beside_a_library("-fuse-ld=bfd", ["m.o", "n.o"], &files, &versions);
    }
}

/// The program no longer calls `base` itself, but a member that it surely loads does. So `reg.o` is loaded as before,
/// and the relink has to be a patch. Lua's history has many such edits.
#[test]
fn a_member_that_another_member_still_asks_for_stays_in_a_patch() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    for linker in ["-fuse-ld=bfd", "-O1"] {
        let stats = follow(
            linker,
            UNRELATED,
            &[
                ("other.c", "int base(int);\nint other(int x) { return base(x) * 1000; }\n"),
                ("reg.c", "int base(int x) { return x + 1; }\n"),
            ],
            &[
                ("int main(void) { printf(\"%d\\n\", other(1) + base(1)); }", "2002\n"),
                ("int main(void) { printf(\"%d\\n\", other(2) + base(1)); }", "3002\n"),
                ("int main(void) { printf(\"%d\\n\", other(3)); }", "4000\n"),
            ],
        );
        assert!(stats[2].contains("replace-link"), "{linker}: the relink did not patch\n{}", stats[2]);
    }
}

/// Rust's `core` asks for `__udivti3`, which `compiler_builtins` defines, and so does `libgcc.a`, which only the script
/// `libgcc_s.so` names. The link comes to `libgcc.a` last, whichever members of `core` load. So an edit that uses
/// another function of `core` has to be a patch.
#[test]
fn a_second_definition_that_only_a_script_names_does_not_hinder_a_patch() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    for linker in ["-fuse-ld=bfd", "-O1"] {
        let temp = scratch(&["ld", "ld.bfd"]);
        let dir = temp.path();
        let compile = |name: &str, text: &str| {
            std::fs::write(dir.join(name), text).unwrap();
            checked(dir, "gcc", "0", &["-O1", "-fPIE", "-ffunction-sections", "-c", name]);
        };
        compile("core.c", "int divide(int);\nint shown(int x) { return divide(x); }\n");
        compile("more.c", "int divide(int);\nint more(int x) { return divide(x) + 1; }\n");
        compile("builtins.c", "int divide(int x) { return x / 2; }\n");
        compile("gcc.c", "int divide(int x) { return x / 2 + 100; }\n");
        for (archive, members) in
            [("libcore.a", &["core.o", "more.o"][..]), ("libbuiltins.a", &["builtins.o"]), ("libgccs.a", &["gcc.o"])]
        {
            checked(dir, "ar", "0", &[&["rcs", archive], members].concat());
        }
        std::fs::write(dir.join("libscript.so"), "GROUP ( -lgccs )\n").unwrap();
        let (path, cache) = (format!("-B{}", dir.display()), dir.join("cache"));
        let link = |out: &str, cache: &str, extra: &str| {
            let inputs = ["main.o", "libcore.a", "libbuiltins.a", "-L.", "-lscript", "-o", out, extra];
            checked(dir, "gcc", cache, &[&[&path, linker, "-pie", "-Wl,--gc-sections"][..], &inputs].concat())
        };
        let mut stats = String::new();
        for (value, expected) in [("shown(4)", "2\n"), ("shown(6)", "3\n"), ("shown(6) + more(8)", "8\n")] {
            let main = format!(
                "int printf(const char *, ...), shown(int), more(int);\nint main(void) {{ printf(\"%d\\n\", {value}); return 0; }}\n"
            );
            compile("main.c", &main);
            stats = link("prog", cache.to_str().unwrap(), "-Wl,--incremental,--no-fork,--stats");
            link("fresh", "0", "-Wl,--no-fork");
            assert_eq!(stdout_of(&dir.join("fresh")), expected, "the fresh link");
            assert_eq!(stdout_of(&dir.join("prog")), expected, "{stats}");
        }
        assert!(stats.contains("replace-link"), "{linker}: the relink did not patch\n{stats}");
    }
}

/// As in [`a_function_that_moves_to_a_member_can_come_from_an_earlier_one`], but only a function that the link collects
/// calls it. The link loads the earlier member all the same, and runs its constructor.
#[test]
fn a_collected_function_that_moves_to_a_member_has_an_earlier_one_load() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let files = [
        ("main.c", &*format!("int more(void);\nint unused(void) {{ return more(); }}\n{TWO}")),
        ("late.c", "int late(void) { return 5; }\n"),
        ("shared.c", UNRELATED),
        (
            "n.c",
            "int more(void) { return 3; }\n__attribute__((constructor)) static void init(void) { puts(\"init n\"); }\n",
        ),
    ];
    let base = "int base(void) { return 1; }\n";
    let both = format!("{base}__attribute__((weak)) int more(void) {{ return 2; }}\n");
    let value =
        |more: &str, value: u32| format!("{more}int base(void);\nint value(void) {{ return base() + {value}; }}\n");
    let more = "int more(void) { return 1; }\n";
    let versions =
        [(&*value(more, 3), base, "4 5\n"), (&value(more, 4), base, "5 5\n"), (&value("", 5), &both, "init n\n6 5\n")];
    for linker in ["-fuse-ld=bfd", "-O1"] {
        beside_a_library(linker, ["n.o", "m.o"], &files, &versions);
    }
}

/// An edit gives a member a function that was asked for before. The link can load the member sooner, but its constructor
/// is the only one, so nothing moves and the relink has to be a patch. Rust's `std` has the only one of most programs.
#[test]
fn the_only_constructor_of_an_archive_does_not_hinder_a_patch() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let files =
        [("main.c", TWO), ("late.c", "int late(void) { return 5; }\n"), ("shared.c", UNRELATED), ("n.c", UNRELATED)];
    let member = "int base(void) { return 1; }\n\
        __attribute__((constructor)) static void init(void) { puts(\"init m\"); }\n";
    let more = "int more(void) { return 2; }\n";
    let value = |more: &str, value: u32| {
        format!("{more}int base(void), more(void);\nint value(void) {{ return base() + more() + {value}; }}\n")
    };
    let both = format!("{member}{more}");
    let versions = [
        (value(more, 3), member, "init m\n6 5\n"),
        (value(more, 4), member, "init m\n7 5\n"),
        (value("", 5), &both, "init m\n8 5\n"),
    ];
    let edits = versions.iter().map(|(value, m, prints)| ([("value.c", value.as_str()), ("m.c", *m)], *prints));
    let edits: Vec<_> = edits.collect();
    let edits: Vec<(&[(&str, &str)], &str)> = edits.iter().map(|(edit, prints)| (&edit[..], *prints)).collect();
    for linker in ["-fuse-ld=bfd", "-O1"] {
        let stats = after_edits(linker, ["n.o", "m.o"], &files, &edits);
        assert!(stats.contains("replace-link"), "{linker}: the relink did not patch\n{stats}");
    }
}

/// As in [`an_edit_that_loads_a_member_sooner_binds_to_its_weak_definition`], but an object ahead of the archive has the first weak definition, so that the order of the members does not
/// matter: every crate of a Rust debug build defines `__rustc_debug_gdb_scripts_section__` like this. An edit that takes
/// that definition away has the link choose between the members.
#[test]
fn a_weak_definition_ahead_of_the_archives_leaves_edits_to_patches() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let first = "int base(int x) { return x; }\n__attribute__((weak)) int extra(int x) { return x + 100; }\n";
    let second = "int base(int);\nint other(int x) { return base(x) * 2; }\n\
        __attribute__((weak)) int extra(int x) { return x + 200; }\n";
    let main = |sum: &str| format!("int main(void) {{ int n = {sum}; printf(\"%d\\n\", n + extra(0)); }}");
    let own = "__attribute__((weak)) int extra(int x) { return x + 300; }\n";
    let declared = "__attribute__((weak)) int extra(int);\n";
    for linker in ["-fuse-ld=bfd", "-O1"] {
        let edited = |ahead: &str, last: &str| {
            let bodies = [
                format!("{ahead}{}", main("other(1)")),
                format!("{ahead}{}", main("other(2)")),
                format!("{ahead}{}", main("other(3) + base(0)")),
                format!("{declared}{}", main("other(4) + base(0)")),
            ];
            let edits =
                [(bodies[0].as_str(), "302\n"), (&bodies[1], "304\n"), (&bodies[2], "306\n"), (&bodies[3], last)];
            let eager = if ahead == own { "int unrelated;\n" } else { own };
            follow(linker, eager, &[("a.c", first), ("b.c", second)], &edits)
        };
        let stats = edited(declared, "308\n");
        assert!(stats[2].contains("replace-link") && stats[3].contains("replace-link"), "{}\n{}", stats[2], stats[3]);
        let stats = edited(own, "108\n");
        assert!(stats[2].contains("replace-link") && !stats[3].contains("replace-link"), "{}\n{}", stats[2], stats[3]);
    }
}

/// A linker script behind an archive names another one, as `libgcc_s.so` does `libgcc.a` in every Rust link. The second
/// also defines what a member of the first asks for, but comes too late to be loaded, before an edit and after it.
#[test]
fn an_archive_of_a_later_script_leaves_edits_to_patches() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let temp = scratch(&["ld"]);
    let dir = temp.path();
    let path = format!("-B{}", dir.display());
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    let compile = |name: &str, text: &str| {
        write(name, text);
        checked(dir, "gcc", "0", &["-O1", "-fPIE", "-ffunction-sections", "-c", name]);
    };
    compile("base.c", "int base(int x) { return x + 1; }\n");
    compile("other.c", "int base(int);\nint other(int x) { return base(x) * 2; }\n");
    compile("spare.c", "int base(int x) { return x + 1000; }\n");
    checked(dir, "ar", "0", &["rcs", "libreg.a", "base.o", "other.o"]);
    checked(dir, "ar", "0", &["rcs", "libspare.a", "spare.o"]);
    write("libscript.so", &format!("GROUP ( {} )\n", dir.join("libspare.a").display()));
    let link = |out: &str, cache: &str, extra: &str| {
        let args = [&path, "-O1", "-pie", "main.o", "libreg.a", "-L.", "-lscript", "-o", out, extra];
        checked(dir, "gcc", cache, &args)
    };
    let cache = dir.join("cache");
    for (at, (sum, expected)) in
        [("other(1)", "4\n"), ("other(2)", "6\n"), ("other(3) + base(0)", "9\n")].into_iter().enumerate()
    {
        compile(
            "main.c",
            &format!(
                "#include <stdio.h>\nint base(int), other(int);\nint main(void) {{ int n = {sum}; printf(\"%d\\n\", n); }}\n"
            ),
        );
        let stats = link("prog", cache.to_str().unwrap(), "-Wl,--incremental,--no-fork,--stats");
        link("fresh", "0", "-Wl,--no-fork");
        assert_eq!(stdout_of(&dir.join("fresh")), expected, "the fresh link of {sum}");
        assert_eq!(stdout_of(&dir.join("prog")), expected, "the relink of {sum}\n{stats}");
        assert!(at < 2 || stats.contains("replace-link"), "the relink of {sum} did not patch\n{stats}");
    }
}

/// A weak definition that nothing uses is collected, and an edit makes its object use it. Where another object defines
/// the name strongly, or weakly ahead of it, that definition serves, though the image does not have it either.
#[test]
fn a_collected_weak_definition_loses_to_anothers_when_an_edit_uses_it() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let weak = "__attribute__((weak)) int pick(void) { return 1; }\nint user(void) { return pick() * 10; }\n";
    let grouped = "__attribute__((weak, noinline, section(\".text.pick,\\\"axG\\\",@progbits,pick,comdat#\")))\n\
        int pick(void) { return 1; }\nint user(void) { return pick() * 10; }\n";
    let strong = "int pick(void) { return 2; }\nint base(void) { return 100; }\n";
    let earlier = "__attribute__((weak)) int pick(void) { return 3; }\n";
    let base = "int base(void) { return 100; }\n";
    let nothing = "int unrelated;\n";
    let other = grouped.replace("return 1", "return 4").replace("user", "other");
    let same = grouped.replace("user", "other");
    // What comes first, the object with the weak definition, the archive's member, and the edited program's output.
    let cases = [
        (&*other, grouped, base, "140\n", false),
        (&same, grouped, base, "110\n", true),
        (nothing, weak, strong, "120\n", false),
        (nothing, grouped, strong, "120\n", false),
        (earlier, weak, base, "130\n", false),
        (nothing, weak, base, "110\n", true),
    ];
    for linker in ["-fuse-ld=bfd", "-O1"] {
        for (first, second, member, expected, patched) in cases {
            let temp = scratch(&["ld", "ld.bfd"]);
            let dir = temp.path();
            let path = format!("-B{}", dir.display());
            let compile = |name: &str, text: &str| {
                std::fs::write(dir.join(name), text).unwrap();
                let sections = ["-ffunction-sections", "-fdata-sections"];
                checked(dir, "gcc", "0", &["-O1", "-fPIE", sections[0], sections[1], "-c", name]);
            };
            compile("first.c", first);
            compile("second.c", second);
            compile("member.c", member);
            checked(dir, "ar", "0", &["rcs", "libreg.a", "member.o"]);
            let cache = dir.join("cache");
            let link = |out: &str, cache: &str| {
                let gc = "-Wl,--gc-sections,--no-fork,--stats,--incremental";
                let inputs = ["main.o", "first.o", "second.o", "libreg.a"];
                let args = [&path, linker, "-pie", gc, inputs[0], inputs[1], inputs[2], inputs[3], "-o", out];
                checked(dir, "gcc", cache, &args)
            };
            for (sum, printed) in [("base()", "100\n"), ("base() + user()", expected)] {
                compile(
                    "main.c",
                    &format!(
                        "#include <stdio.h>\nint base(void), user(void);\nint main(void) {{ printf(\"%d\\n\", {sum}); }}\n"
                    ),
                );
                let stats = link("out", cache.to_str().unwrap());
                link("fresh", "0");
                assert_eq!(stdout_of(&dir.join("fresh")), printed, "{linker} fresh: {first}{second}{member}");
                assert_eq!(stdout_of(&dir.join("out")), printed, "{linker}: {first}{second}{member}\n{stats}");
                if printed == expected {
                    assert_eq!(stats.contains("replace-link"), patched, "{linker}: {first}{second}{member}\n{stats}");
                }
            }
        }
    }
}

/// Two archives of a group define a function, as `libc.a` and `libgcc.a` do a table in a static program, and GNU ld takes
/// the first that it comes to when something asks for it. It does not matter to the archives which of the objects ahead
/// of them ask for a name. An edit that asks for a new one can change which definition the link takes.
#[test]
fn a_name_that_another_object_asks_for_leaves_gnu_links_to_patches() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    // In a static program the scan of `libone.a` that loads `one` also finds `helper`, whenever that is. A shared library
    // could ask for `user` itself.
    for (shape, eager) in
        [("-pie", "int extra(int);\nint eager(void) { return extra(0); }\n"), ("-static", "int eager;\n")]
    {
        let temp = scratch(&["ld.bfd"]);
        let dir = temp.path();
        let compile = |name: &str, text: &str| {
            std::fs::write(dir.join(name), text).unwrap();
            checked(dir, "gcc", "0", &["-O1", "-fPIE", "-ffunction-sections", "-c", name]);
        };
        compile("eager.c", eager);
        compile(
            "one.c",
            "int helper(int), user(int), extra(int);\nint one(int x) { return helper(x) + user(x) + (extra(x) & 0); }\n",
        );
        compile("extra.c", "int helper(int);\nint extra(int x) { return helper(x) + 4; }\n");
        compile("helper.c", "int helper(int x) { return x + 1; }\n");
        compile("user.c", "int helper(int);\nint user(int x) { return helper(x) * 2; }\n");
        compile("copy.c", "int helper(int x) { return x + 1000; }\n");
        checked(dir, "ar", "0", &["rcs", "libone.a", "one.o", "extra.o", "helper.o"]);
        checked(dir, "ar", "0", &["rcs", "libtwo.a", "user.o", "copy.o"]);
        let (path, cache) = (format!("-B{}", dir.display()), dir.join("cache"));
        let link = |out: &str, cache: &str, extra: &str| {
            let group = "-Wl,--start-group,libtwo.a,libone.a,--end-group";
            let args = [&path, "-fuse-ld=bfd", shape, "eager.o", "main.o", group, "-o", out, extra];
            checked(dir, "gcc", cache, &args)
        };
        let sums = [
            ("one(1)", "6\n", false),
            ("one(2)", "9\n", false),
            ("one(3) + extra(0)", "17\n", true),
            ("one(4)", "15\n", true),
            ("one(3) + user(0)", "5009\n", false),
        ];
        for (at, (sum, expected, patched)) in sums.into_iter().enumerate() {
            compile(
                "main.c",
                &format!(
                    "#include <stdio.h>\nint one(int), user(int), extra(int);\n\
                 int main(void) {{ int n = {sum}; printf(\"%d\\n\", n); }}\n"
                ),
            );
            let stats = link("prog", cache.to_str().unwrap(), "-Wl,--incremental,--no-fork,--stats");
            link("fresh", "0", "-Wl,--no-fork");
            assert_eq!(stdout_of(&dir.join("fresh")), expected, "the fresh link of {sum}, {shape}");
            assert_eq!(stdout_of(&dir.join("prog")), expected, "the relink of {sum}, {shape}\n{stats}");
            assert!(at < 2 || stats.contains("replace-link") == patched, "the relink of {sum}, {shape}\n{stats}");
        }
    }
}

/// Two members have a copy of an inline function, and one of them is built without unwind tables, or catches another
/// type. An edit has the link load the other one first, and an exception reach the function. The bytes of the copies are
/// the same, but only the first one's records let the exception pass, or catch it. GCC leaves the exception table of the
/// destructor out of its group.
#[test]
fn a_copy_that_is_unwound_otherwise_does_not_stand_for_the_first() {
    skip_unless!(available("g++") && available("ar"), "skipping: g++ or ar not available");
    let temp = scratch(&["ld", "ld.bfd"]);
    let dir = temp.path();
    let cache = dir.join("cache");
    let compile = |name: &str, text: &str, flags: &[&str]| {
        std::fs::write(dir.join(name), text).unwrap();
        checked(dir, "g++", "0", &[&["-O1", "-fPIE", "-ffunction-sections", "-c", name], flags].concat());
    };
    let pass = "int thrower(int);\ninline __attribute__((noinline)) int pass(int x) { return thrower(x) + 1; }\n";
    let ends = |kind: &str| {
        format!(
            "int thrower(int);\nstruct Ends {{ int x; __attribute__((noinline)) ~Ends() noexcept(false) {{\n\
             try {{ thrower(x); }} catch ({kind}) {{}} }} }};\nstatic int pass(int x) {{ Ends ends{{x}}; return 1; }}\n"
        )
    };
    let (first, second) =
        ("int base(int x) { return pass(x); }\n", "int base(int);\nint other(int x) { return pass(x) + base(x); }\n");
    let path = format!("-B{}", dir.display());
    let without = ["-fno-exceptions", "-fno-asynchronous-unwind-tables"];
    let cases = [
        (pass.to_string(), pass.to_string(), &[][..], "caught 1\n"),
        (pass.to_string(), pass.to_string(), &without, "caught 1\n"),
        (ends("int"), ends("int"), &[], "3\n"),
        (ends("int"), ends("long"), &[], "3\n"),
    ];
    for (one, other, flags, last) in cases {
        let same = one == other && flags.is_empty();
        compile("a.cc", &format!("{one}{first}"), &[]);
        compile("b.cc", &format!("{other}{second}"), flags);
        let _ = std::fs::remove_file(dir.join("libreg.a"));
        checked(dir, "ar", "0", &["rcs", "libreg.a", "a.o", "b.o"]);
        let _ = std::fs::remove_dir_all(&cache);
        let mut stats = String::new();
        for (value, printed) in [("other(0)", "2\n"), ("other(0) + 1", "3\n"), ("other(0) + base(1)", last)] {
            let main = format!(
                "#include <cstdio>\nint base(int), other(int);\nint thrower(int x) {{ if (x) throw x; return 0; }}\n\
                 int main() {{ try {{ int n = {value}; printf(\"%d\\n\", n); }} catch (int x) {{ printf(\"caught %d\\n\", x); }} }}\n"
            );
            compile("main.cc", &main, &[]);
            let link = |out: &str, cache: &str, extra: &str| {
                let args = [&path, "-fuse-ld=bfd", "-pie", "main.o", "libreg.a", "-o", out, extra];
                checked(dir, "g++", cache, &args)
            };
            stats = link("prog", cache.to_str().unwrap(), "-Wl,--incremental,--no-fork,--stats");
            link("fresh", "0", "-Wl,--no-fork");
            assert_eq!(stdout_of(&dir.join("fresh")), printed, "the fresh link");
            assert_eq!(stdout_of(&dir.join("prog")), printed, "{other}{flags:?}\n{stats}");
        }
        assert_eq!(stats.contains("replace-link"), same, "{stats}");
    }
}

/// The program takes `value` from a library. An edit takes away the definition of `lost`, for which only a function that
/// the link collects asks, or `main` too. The link then loads the member that defines it, whose `value` wins over the
/// library's.
#[test]
fn a_member_that_loads_for_a_lost_name_wins_over_a_library() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    // Whether the program had `lost`, and whether `main` calls it.
    for (linker, had, called) in ["-fuse-ld=bfd", "-O1"]
        .into_iter()
        .flat_map(|linker| [(linker, false, false), (linker, true, false), (linker, true, true)])
    {
        let temp = scratch(&["ld", "ld.bfd"]);
        let dir = temp.path();
        let compile = |name: &str, text: &str| {
            std::fs::write(dir.join(name), text).unwrap();
            checked(dir, "gcc", "0", &["-O1", "-fPIE", "-fno-inline", "-ffunction-sections", "-c", name]);
        };
        let call = if called { "lost()" } else { "7" };
        compile(
            "main.c",
            &format!(
                "#include <stdio.h>\nint value(void), other(void), lost(void);\nint unused(void) {{ return lost(); }}\n\
                 int main(void) {{ printf(\"%d %d %d\\n\", value(), other(), {call}); return 0; }}\n"
            ),
        );
        compile("m.c", "int lost(void) { return 2; }\nint value(void) { return 2; }\n");
        checked(dir, "ar", "0", &["rcs", "libreg.a", "m.o"]);
        std::fs::write(dir.join("shared.c"), "int value(void) { return 1; }\n").unwrap();
        checked(dir, "gcc", "0", &["-shared", "-fPIC", "shared.c", "-Wl,-soname,libshared.so", "-o", "libshared.so"]);
        let (path, cache) = (format!("-B{}", dir.display()), dir.join("cache"));
        let options = [path.as_str(), linker, "-pie", "-Wl,--gc-sections,--hash-style=gnu,-rpath,$ORIGIN"];
        let link = |out: &str, cache: &str, extra: &str| {
            let inputs = ["main.o", "a.o", "./libshared.so", "libreg.a", "-o", out, extra];
            checked(dir, "gcc", cache, &[&options[..], &inputs].concat())
        };
        for (defines, value) in [(true, 3), (true, 4), (false, 5)] {
            let lost = if defines { "int lost(void) { return 1; }\n" } else { "" };
            let uses = if defines && had { "lost() - 1 + " } else { "" };
            compile("a.c", &format!("{lost}int other(void) {{ return {uses}{value}; }}\n"));
            let stats = link("prog", cache.to_str().unwrap(), "-Wl,--incremental,--no-fork,--stats");
            link("fresh", "0", "-Wl,--no-fork");
            let from = if defines { 1 } else { 2 };
            let printed = format!("{from} {value} {}\n", if called { from } else { 7 });
            assert_eq!(stdout_of(&dir.join("fresh")), printed, "the fresh link");
            assert_eq!(stdout_of(&dir.join("prog")), printed, "{linker} {had} {called}\n{stats}");
        }
    }
}

/// A function moves from an object ahead of an archive to one behind it. A member of the archive has it too, which a full
/// link then loads: the function is defined twice. Where the archive does not have it, the edit is patched.
#[test]
fn a_function_that_moves_behind_an_archive_that_has_it_is_a_duplicate() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    for linker in ["-fuse-ld=bfd", "-O1"] {
        for duplicate in [true, false] {
            let temp = scratch(&["ld", "ld.bfd"]);
            let dir = temp.path();
            let compile = |name: &str, text: &str| {
                std::fs::write(dir.join(name), text).unwrap();
                checked(dir, "gcc", "0", &["-O1", "-fPIE", "-ffunction-sections", "-c", name]);
            };
            compile("main.c", "#include <stdio.h>\nint moves(void);\nint main(void) { printf(\"%d\\n\", moves()); }\n");
            compile("member.c", if duplicate { "int moves(void) { return 2; }\n" } else { "int other;\n" });
            checked(dir, "ar", "0", &["rcs", "libreg.a", "member.o"]);
            compile("ahead.c", "int moves(void) { return 1; }\nint left;\n");
            compile("behind.c", "int unrelated;\n");
            let (path, cache) = (format!("-B{}", dir.display()), dir.join("cache"));
            let link = |out: &str, cache: &str| {
                let mut gcc = std::process::Command::new("gcc");
                gcc.current_dir(dir).env("BALD_CACHE", cache).args([&path, linker, "-pie", "-Wl,--gc-sections"]);
                gcc.args(["-Wl,--incremental,--no-fork,--stats", "main.o", "ahead.o", "libreg.a", "behind.o"]);
                let done = gcc.args(["-o", out]).output().unwrap();
                (done.status.success(), String::from_utf8_lossy(&done.stderr).into_owned())
            };
            let cache = cache.to_str().unwrap();
            for _ in 0..2 {
                let (linked, stats) = link("prog", cache);
                assert!(linked, "{linker}\n{stats}");
            }
            compile("ahead.c", "int left;\n");
            compile("behind.c", "int moves(void) { return 3; }\nint unrelated;\n");
            let ((fresh, _), (linked, stats)) = (link("fresh", "0"), link("prog", cache));
            assert_eq!((fresh, linked), (!duplicate, !duplicate), "{linker}\n{stats}");
            if !duplicate {
                assert_eq!(stdout_of(&dir.join("prog")), "3\n", "{linker}\n{stats}");
                assert!(stats.contains("replace-link"), "{linker}\n{stats}");
            }
        }
    }
}

/// Sources by name, archives with their members, and a linker script.
type Sources<'a> = (&'a [(&'a str, &'a str)], &'a [(&'a str, &'a [&'a str])], &'a str);

/// Links the C files with `inputs`, then again after each edit of `main.c`: a relink has to do what a fresh link does.
/// `archives` are made with `ar rcs`, or `ar rcsT` if the name starts with `libthin`, and `libscript.so` is a script.
/// An edit is what `main` prints, with what the program then writes, or none if the link fails.
fn relinks_as_fresh(
    linker: &str,
    (files, archives, script): Sources<'_>,
    inputs: &[&str],
    edits: &[(&str, Option<&str>)],
) {
    let temp = scratch(&["ld", "ld.bfd"]);
    let dir = temp.path();
    let compile = |name: &str, text: &str| {
        std::fs::write(dir.join(name), text).unwrap();
        checked(dir, "gcc", "0", &["-O1", "-fPIC", "-ffunction-sections", "-c", name]);
    };
    files.iter().for_each(|(name, text)| compile(name, text));
    for (archive, members) in archives {
        if archive.ends_with(".so") {
            let name = format!("-Wl,-soname,{archive}");
            checked(dir, "gcc", "0", &[&["-shared", &name, "-o", archive], *members].concat());
        } else {
            let mode = if archive.starts_with("libthin") { "rcsT" } else { "rcs" };
            checked(dir, "ar", "0", &[&[mode, archive], *members].concat());
        }
    }
    std::fs::write(dir.join("libscript.so"), script).unwrap();
    let (path, cache) = (format!("-B{}", dir.display()), dir.join("cache"));
    let run_path = format!("-Wl,-rpath,{}", dir.display());
    for (sum, expected) in edits {
        let names = "int printf(const char *, ...), base(int), twin(int), x(int), y(int), z(int);\n";
        compile("main.c", &format!("{names}int main(void) {{ int n = {sum}; printf(\"%d\\n\", n); }}\n"));
        let link = |out: &str, cache: &std::path::Path, extra: &str| {
            let mut gcc = std::process::Command::new("gcc");
            gcc.current_dir(dir).env("BALD_CACHE", cache).args([&path, linker, "-pie", "-L.", &run_path]);
            let output = gcc.args(inputs).args(["-o", out, extra]).output().unwrap();
            (output.status.success(), String::from_utf8_lossy(&output.stderr).into_owned())
        };
        let (fresh, _) = link("fresh", "0".as_ref(), "-Wl,--no-fork");
        let (relinked, stats) = link("prog", &cache, "-Wl,--incremental,--no-fork,--stats");
        assert_eq!(fresh, expected.is_some(), "{linker}: the fresh link of {sum}");
        assert_eq!(relinked, fresh, "{linker}: the relink of {sum}\n{stats}");
        if let Some(expected) = expected {
            assert_eq!(stdout_of(&dir.join("fresh")), *expected, "{linker}: the fresh link of {sum}");
            assert_eq!(stdout_of(&dir.join("prog")), *expected, "{linker}: the relink of {sum}\n{stats}");
        }
    }
}

/// A linker script ahead names an archive that the command line gives again behind the others. So the link comes to it
/// first, and an edit that has a member load before that script takes the script's `base`.
#[test]
fn an_archive_that_an_earlier_script_names_too_is_looked_through_there() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let spare = ("spare.c", "int base(int a) { return a + 1000; }\n");
    let script = "GROUP ( -lspare )\n";
    relinks_as_fresh(
        "-fuse-ld=bfd",
        (
            &[
                ("x.c", "int base(int);\nint x(int a) { return base(a) * 2; }\n"),
                ("y.c", "int x(int);\nint y(int a) { return x(a) + 1; }\n"),
                ("reg.c", "int base(int a) { return a + 1; }\n"),
                spare,
            ],
            &[("libx.a", &["x.o"]), ("liby.a", &["y.o"]), ("libreg.a", &["reg.o"]), ("libspare.a", &["spare.o"])],
            script,
        ),
        &["main.o", "libx.a", "-lscript", "liby.a", "libx.a", "libreg.a", "-lspare"],
        &[("y(1)", Some("5\n")), ("y(2)", Some("7\n")), ("y(3) + x(0)", Some("4007\n"))],
    );
    // LLD takes `base` from there, and `libreg.a`'s, which `y` has it load, is a second one.
    relinks_as_fresh(
        "-O1",
        (
            &[("reg.c", "int base(int a) { return a + 1; }\nint y(int a) { return a * 2 + 1; }\n"), spare],
            &[("libreg.a", &["reg.o"]), ("libspare.a", &["spare.o"])],
            script,
        ),
        &["main.o", "-lscript", "libreg.a", "-lspare"],
        &[("y(1)", Some("3\n")), ("y(2)", Some("5\n")), ("y(3) + base(0)", None)],
    );
}

/// Only a script names two archives, not in the order of their names. LLD takes `base` from the first of them, and the
/// other's, which `x` has it load, is a second one.
#[test]
fn archives_that_only_a_script_names_have_no_known_order() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    relinks_as_fresh(
        "-O1",
        (
            &[
                ("a.c", "int base(int a) { return a + 1000; }\nint x(int a) { return a; }\n"),
                ("c.c", "int base(int a) { return a + 1; }\n"),
            ],
            &[("liba.a", &["a.o"]), ("libc1.a", &["c.o"])],
            "INPUT ( -lc1 -la )\n",
        ),
        &["main.o", "-lscript"],
        &[("x(1)", Some("1\n")), ("x(2)", Some("2\n")), ("x(2) + base(0)", None)],
    );
}

/// The member of a thin archive was loaded for `y`, and the shared library ahead defines `base` too. When nothing asks
/// for `y` any more, `base` is the library's. Nor do a thin archive's member and another one's keep each other.
#[test]
fn a_thin_archives_member_goes_when_only_a_library_or_what_it_asks_for_keeps_it() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    for linker in ["-fuse-ld=bfd", "-O1"] {
        let member = "int base(int a) { return a + 100; }\nint y(int a) { return a + 200; }\n";
        relinks_as_fresh(
            linker,
            (
                &[("member.c", member), ("shared.c", "int base(int a) { return a + 1; }\n")],
                &[("libshared.so", &["shared.o"]), ("libthin.a", &["member.o"])],
                "",
            ),
            &["main.o", "-lshared", "libthin.a"],
            &[("base(1) + y(1)", Some("302\n")), ("base(2) + y(1)", Some("303\n")), ("base(3)", Some("4\n"))],
        );
        // (`main` prints whether the link has the member.)
        relinks_as_fresh(
            linker,
            (
                &[
                    ("x.c", "int y(int);\nint x(int a) { return a ? y(a - 1) : 7; }\nint kept(void) { return 1; }\n"),
                    ("y.c", "int x(int);\nint y(int a) { return a ? x(a - 1) : 8; }\n"),
                    ("has.c", "__attribute__((weak)) int kept(void);\nint z(int a) { return kept ? a : -a; }\n"),
                ],
                &[("libthin.a", &["x.o"]), ("liby.a", &["y.o"])],
                "",
            ),
            &["main.o", "has.o", "-Wl,--start-group", "libthin.a", "liby.a", "-Wl,--end-group"],
            &[("z(1) + x(0)", Some("8\n")), ("z(2) + x(0)", Some("9\n")), ("z(3)", Some("-3\n"))],
        );
    }
}

/// `z` asks for `base` behind `libbase.a`, so it is the shared library's. An edit that asks for it ahead of `libbase.a`
/// has GNU ld load its member.
#[test]
fn a_new_reference_ahead_of_an_archive_takes_a_name_from_it_and_not_from_a_library() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    relinks_as_fresh(
        "-fuse-ld=bfd",
        (
            &[
                ("base.c", "int base(int a) { return a + 1; }\n"),
                ("z.c", "int base(int);\nint z(int a) { return base(a) * 2; }\n"),
                ("shared.c", "int base(int a) { return a + 1000; }\n"),
            ],
            &[("libbase.a", &["base.o"]), ("libz.a", &["z.o"]), ("libshared.so", &["shared.o"])],
            "",
        ),
        &["main.o", "libbase.a", "libz.a", "-lshared"],
        &[("z(1)", Some("2002\n")), ("z(2)", Some("2004\n")), ("z(2) + base(0)", Some("7\n"))],
    );
}

/// `strong.o` is loaded for `base` alone. An edit has `weak.o` load before anything asks for `base`, which it defines
/// weakly, so the link has no need of `strong.o` any more.
#[test]
fn a_weak_definition_that_comes_sooner_leaves_out_the_member_with_the_strong_one() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let weak = "int x(int a) { return a; }\n__attribute__((weak)) int base(int a) { return a + 1; }\n";
    for linker in ["-fuse-ld=bfd", "-O1"] {
        relinks_as_fresh(
            linker,
            (
                &[
                    ("strong.c", "int base(int a) { return a + 1000; }\n"),
                    ("weak.c", weak),
                    ("z.c", "int base(int);\nint z(int a) { return base(a) * 2; }\n"),
                    ("y.c", "int x(int);\nint y(int a) { return x(a) * 3; }\n"),
                ],
                &[("libreg.a", &["strong.o", "weak.o"]), ("libz.a", &["z.o"]), ("liby.a", &["y.o"])],
                "",
            ),
            &["main.o", "-Wl,--start-group", "libreg.a", "libz.a", "liby.a", "-Wl,--end-group"],
            &[("z(1) + y(1)", Some("2005\n")), ("z(2) + y(1)", Some("2007\n")), ("x(0) + z(2) + y(1)", Some("9\n"))],
        );
    }
}

/// The other way round: the member with the strong `base` loads sooner, and nothing needs the one with the weak one.
#[test]
fn a_strong_definition_that_comes_sooner_leaves_out_the_member_with_the_weak_one() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let has = "__attribute__((weak)) int kept(void);\nint z(int a) { return kept ? a : -a; }\n";
    relinks_as_fresh(
        "-fuse-ld=bfd",
        (
            &[
                ("strong.c", "int base(int a) { return a + 1; }\nint other(int a) { return a; }\n"),
                ("weak.c", "__attribute__((weak)) int base(int a) { return a + 1; }\nint kept(void) { return 1; }\n"),
                ("x.c", "int base(int);\nint x(int a) { return base(a); }\n"),
                ("y.c", "int other(int);\nint y(int a) { return other(a); }\n"),
                ("has.c", has),
            ],
            &[("libstrong.a", &["strong.o"]), ("libreg.a", &["weak.o", "x.o", "y.o"])],
            "",
        ),
        &["main.o", "has.o", "-Wl,--start-group", "libstrong.a", "libreg.a", "-Wl,--end-group"],
        &[
            ("z(1) + x(0) + y(0)", Some("2\n")),
            ("z(2) + x(0) + y(0)", Some("3\n")),
            ("z(3) + x(0) + y(0) + base(0)", Some("-1\n")),
        ],
    );
}

/// GNU ld loads no member for a name that `--defsym` defines ahead of what asks for it, so that does not keep one.
#[test]
fn a_name_that_defsym_defines_keeps_no_member() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    relinks_as_fresh(
        "-fuse-ld=bfd",
        (
            &[
                ("own.c", "int own(int a) { return 0; }\n"),
                (
                    "member.c",
                    "int base(int a) { return a; }\nint x(int a) { return a; }\nint kept(void) { return 1; }\n",
                ),
                ("has.c", "__attribute__((weak)) int kept(void);\nint z(int a) { return kept ? a : -a; }\n"),
            ],
            &[("libreg.a", &["member.o"])],
            "",
        ),
        &["own.o", "-Wl,--defsym=base=own", "main.o", "has.o", "libreg.a"],
        &[
            ("z(1) + base(1) + x(0)", Some("1\n")),
            ("z(2) + base(1) + x(0)", Some("2\n")),
            ("z(3) + base(1)", Some("-3\n")),
        ],
    );
}

/// A position-independent GNU link holds a hidden function's name as a local. With `--defsym` for that name, the name is
/// the other function's all the same, whichever object an edit changes.
#[test]
fn a_hidden_function_that_defsym_replaces_stays_replaced() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let hidden = "__attribute__((weak, visibility(\"hidden\"))) int twin(int a) { return a + 100; }\n";
    relinks_as_fresh(
        "-fuse-ld=bfd",
        (
            &[
                ("own.c", "int own(int a) { return 0; }\n"),
                ("has.c", &format!("{hidden}int z(int a) {{ return a; }}\n")),
                ("member.c", "int x(int a) { return a; }\n"),
            ],
            &[("libreg.a", &["member.o"])],
            "",
        ),
        &["own.o", "main.o", "has.o", "libreg.a", "-Wl,--defsym=twin=own"],
        &[
            ("z(1) + twin(0) + x(0)", Some("1\n")),
            ("z(2) + twin(0) + x(0)", Some("2\n")),
            ("z(3) + twin(0) + twin(1) + x(0)", Some("3\n")),
        ],
    );
}

/// A member asks for a name that an earlier member of the thin archive had been loaded with. Once nothing asks for that
/// one before, GNU ld comes to a later member that defines the name, which it had left out.
#[test]
fn a_thin_archives_member_goes_when_one_that_was_left_out_can_come_first() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    relinks_as_fresh(
        "-fuse-ld=bfd",
        (
            &[
                ("first.c", "int base(int a) { return a + 100; }\nint x(int a) { return a; }\n"),
                ("asks.c", "int base(int);\nint z(int a) { return base(a); }\n"),
                ("last.c", "int base(int a) { return a + 200; }\n"),
            ],
            &[("libthin.a", &["first.o", "asks.o", "last.o"])],
            "",
        ),
        &["main.o", "libthin.a"],
        &[("z(1) + x(0)", Some("101\n")), ("z(2) + 3 * x(0)", Some("102\n")), ("z(3)", Some("203\n"))],
    );
}

/// ld.lld loads a member for a name that only a shared library asks for, but not if a weak reference came before that.
/// An edit that adds one leaves the name to the member that is loaded for another name.
#[test]
fn a_weak_reference_ahead_of_a_library_keeps_a_member_from_loading_for_it() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    relinks_as_fresh(
        "-O1",
        (
            &[
                ("asks.c", "int base(int);\nint z(int a) { return base(a); }\n"),
                ("first.c", "__attribute__((weak)) int base(int a) { return a + 100; }\n"),
                ("second.c", "__attribute__((weak)) int base(int a) { return a + 200; }\nint x(int a) { return a; }\n"),
            ],
            &[("libasks.so", &["asks.o"]), ("libreg.a", &["first.o", "second.o"])],
            "",
        ),
        &["main.o", "./libasks.so", "libreg.a"],
        &[
            ("z(1) + x(0)", Some("101\n")),
            ("z(2) + 3 * x(0)", Some("102\n")),
            ("z(3) + x(0); extern int base(int) __attribute__((weak)); n += base ? 0 : 7", Some("203\n")),
            ("z(4) + x(0)", Some("104\n")),
        ],
    );
}
