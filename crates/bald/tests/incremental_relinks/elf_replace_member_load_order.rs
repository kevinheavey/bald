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

/// As above, but an object ahead of the archive has the first weak definition, so that the order of the members does not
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
    // What comes first, the object with the weak definition, the archive's member, and the edited program's output.
    let cases = [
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
    let temp = scratch(&["ld.bfd"]);
    let dir = temp.path();
    let compile = |name: &str, text: &str| {
        std::fs::write(dir.join(name), text).unwrap();
        checked(dir, "gcc", "0", &["-O1", "-fPIE", "-ffunction-sections", "-c", name]);
    };
    compile("eager.c", "int extra(int);\nint eager(void) { return extra(0); }\n");
    compile("one.c", "int helper(int), user(int);\nint one(int x) { return helper(x) + user(x); }\n");
    compile("extra.c", "int extra(int x) { return x + 5; }\n");
    compile("helper.c", "int helper(int x) { return x + 1; }\n");
    compile("user.c", "int helper(int);\nint user(int x) { return helper(x) * 2; }\n");
    compile("copy.c", "int helper(int x) { return x + 1000; }\n");
    checked(dir, "ar", "0", &["rcs", "libone.a", "one.o", "extra.o", "helper.o"]);
    checked(dir, "ar", "0", &["rcs", "libtwo.a", "user.o", "copy.o"]);
    let (path, cache) = (format!("-B{}", dir.display()), dir.join("cache"));
    let link = |out: &str, cache: &str, extra: &str| {
        let group = "-Wl,--start-group,libtwo.a,libone.a,--end-group";
        let args = [&path, "-fuse-ld=bfd", "-pie", "eager.o", "main.o", group, "-o", out, extra];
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
        assert_eq!(stdout_of(&dir.join("fresh")), expected, "the fresh link of {sum}");
        assert_eq!(stdout_of(&dir.join("prog")), expected, "the relink of {sum}\n{stats}");
        assert!(at < 2 || stats.contains("replace-link") == patched, "the relink of {sum}\n{stats}");
    }
}
