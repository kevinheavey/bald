#![cfg(target_os = "linux")]
//! The order in which members of several archives run their constructors, where an edit has some of them load sooner.
use crate::support::{checked, scratch, stdout_of};
use bald_test_support_base::elf_tools::available;
use bald_test_support_host_tools::skip_unless;

const LINKERS: [&str; 2] = ["-fuse-ld=bfd", "-O1"];

fn init(name: &str) -> String {
    format!("__attribute__((constructor)) static void init(void) {{ puts(\"init {name}\"); }}\n")
}

/// Link `objects` and then the archives, each with its members, after each of the edits, through one cache and afresh.
/// The programs must print what is expected of both. Returns the statistics of the last relink.
fn relinks(
    linker: &str,
    (objects, archives): (&[&str], &[(&str, &[&str])]),
    files: &[(&str, &str)],
    edits: &[(&[(&str, &str)], &str)],
) -> String {
    let temp = scratch(&["ld", "ld.bfd"]);
    let dir = temp.path();
    let write = |(name, text): &(&str, &str)| {
        std::fs::write(dir.join(name), format!("#include <stdio.h>\n{text}")).unwrap();
        checked(dir, "gcc", "0", &["-O1", "-fPIE", "-ffunction-sections", "-c", name]);
    };
    files.iter().for_each(write);
    let (path, cache) = (format!("-B{}", dir.display()), dir.join("cache"));
    let link = |out: &str, cache: &str, extra: &str| {
        let mut args = vec![path.as_str(), linker, "-pie", "-Wl,--gc-sections"];
        args.extend(objects.iter().chain(archives.iter().map(|(name, _)| name)));
        checked(dir, "gcc", cache, &[&args[..], &["-o", out, extra]].concat())
    };
    let mut stats = String::new();
    for (edited, expected) in edits {
        edited.iter().for_each(write);
        for (archive, members) in archives {
            checked(dir, "ar", "0", &[&["rcsD", *archive], *members].concat());
        }
        stats = link("prog", cache.to_str().unwrap(), "-Wl,--incremental,--no-fork,--stats");
        link("fresh", "0", "-Wl,--no-fork");
        assert_eq!(stdout_of(&dir.join("fresh")), *expected, "{linker}: the fresh link");
        assert_eq!(stdout_of(&dir.join("prog")), *expected, "{linker}\n{stats}");
    }
    stats
}

/// An object ahead of the archives asks for a name that a member defines, but a weak definition of another object answers
/// it. So the member loads only when something asks for its other function, which is later after the edit.
#[test]
fn a_name_that_a_weak_definition_answers_does_not_tell_when_a_member_loads() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let main = |sum: &str| {
        format!(
            "int k(void), z(void), r(void), use(void);\nint main(void) {{ printf(\"%d\\n\", use() + z() + {sum}); return 0; }}\n"
        )
    };
    let member =
        format!("__attribute__((weak)) int n(void) {{ return 1; }}\nint k(void) {{ return 2; }}\n{}", init("m"));
    let files = [
        ("weak.c", "__attribute__((weak)) int n(void) { return 100; }\n"),
        ("use.c", "int n(void);\nint use(void) { return n(); }\n"),
        ("m.c", &member),
        ("q.c", &format!("int z(void) {{ return 12; }}\n{}", init("q"))),
        ("r.c", "int k(void);\nint r(void) { return k(); }\n"),
    ];
    let bodies = [main("k() + r()"), main("k() + r() + 1"), main("r() + 5")];
    let edits: [(&[(&str, &str)], &str); 3] = [
        (&[("main.c", &bodies[0])], "init m\ninit q\n116\n"),
        (&[("main.c", &bodies[1])], "init m\ninit q\n117\n"),
        (&[("main.c", &bodies[2])], "init q\ninit m\n119\n"),
    ];
    let inputs = (
        &["main.o", "weak.o", "use.o"][..],
        &[("libplace1.a", &["m.o"][..]), ("libplace2.a", &["q.o"]), ("libplace3.a", &["r.o"])][..],
    );
    relinks("-O1", inputs, &files, &edits);
}

/// A function moves from an object to a member of the first archive, which then loads sooner, with what it asks for: the
/// members with constructors of the archives behind it. If an object that the edit leaves alone asks for those too, they
/// load when the link comes to them, as before, and the edit is patched. Otherwise their order can change.
#[test]
fn members_that_load_when_the_link_comes_to_them_do_not_hinder_a_patch() {
    skip_unless!(available("gcc") && available("ar"), "skipping: gcc or ar not available");
    let value = |more: &str, value: u32| {
        format!(
            "int kept(void), more(void), late(void);\n{more}int main(void) {{ int n = more(); n += late() * 10 + kept(); \
                 printf(\"%d\\n\", n + {value}); return 0; }}\n"
        )
    };
    let more = "int more(void) { return 3; }\n";
    let calls = "int one(void), two(void), three(void);\n";
    let member = format!("{calls}int late(void) {{ return one() + two() + three(); }}\n");
    let both = format!("{more}{member}");
    let one = format!("int one(void) {{ return 1; }}\n{}", init("one"));
    let two = format!("int two(void) {{ return 2; }}\n{}", init("two"));
    let three = format!("int three(void) {{ return 4; }}\n{}", init("three"));
    let bodies = [value(more, 0), value(more, 100), value("", 200)];
    let printed = ["73\n", "173\n", "273\n"].map(|sum| format!("init one\ninit two\ninit three\n{sum}"));
    let edits: [(&[(&str, &str)], &str); 3] = [
        (&[("main.c", &bodies[0]), ("m.c", &member)], &printed[0]),
        (&[("main.c", &bodies[1])], &printed[1]),
        (&[("main.c", &bodies[2]), ("m.c", &both)], &printed[2]),
    ];
    let archives: [(&str, &[&str]); 3] =
        [("libplace1.a", &["m.o"]), ("libplace2.a", &["one.o", "two.o"]), ("libplace3.a", &["three.o"])];
    for linker in LINKERS {
        for (kept, patched) in [
            ("one() + two() + three() - 7", true),
            // The last one loads after the others anyway.
            ("one() + two() - 3", true),
            ("0", false),
        ] {
            let kept = format!("{calls}int kept(void) {{ return {kept}; }}\n");
            let files = [("one.c", &*one), ("two.c", &two), ("three.c", &three), ("kept.c", &kept)];
            let found = relinks(linker, (&["main.o", "kept.o"], &archives), &files, &edits);
            assert!(found.contains("replace-link") || !patched, "{linker}: a full link with {kept}\n{found}");
        }
    }
}
