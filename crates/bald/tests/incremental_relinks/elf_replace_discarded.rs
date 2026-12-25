#![cfg(target_os = "linux")]
//! Edits that name, or want back, what a full link of the program discards.
use crate::support::{gnu_dir, stdout_of};
use bald_test_support_base::elf_tools::available;
use bald_test_support_host_tools::skip_unless;
use std::path::Path;
use std::process::Command;

pub(super) struct Session<'a> {
    pub dir: &'a Path,
    pub driver: &'a str,
    pub flags: &'a [&'a str],
    pub objects: &'a [&'a str],
}

impl Session<'_> {
    pub fn run(&self, cache: &str, args: &[&str]) -> String {
        let output = Command::new(self.driver)
            .current_dir(self.dir)
            .env("BALD_CACHE", cache)
            // Whatever an earlier step's link was told says nothing of this one.
            .env("BALD_INTERNAL_REPLACE_SPACING", "0")
            .arg(format!("-B{}", self.dir.display()))
            .args(args)
            .output()
            .unwrap();
        assert!(output.status.success(), "{args:?}: {}", String::from_utf8_lossy(&output.stderr));
        String::from_utf8_lossy(&output.stderr).into_owned()
    }

    /// Compiles `name` as `text`, links through the cache and without one,
    /// and expects the same output of both. Returns the link's statistics.
    pub fn step(&self, name: &str, text: &str, expected: &str) -> String {
        std::fs::write(self.dir.join(name), text).unwrap();
        self.run("0", &[&["-O1", "-c", name], self.flags].concat());
        let link = |out: &str, cache: &str, more: &[&str]| {
            self.run(cache, &[self.objects, &["-o", out], self.flags, more].concat())
        };
        let cache = self.dir.join("cache");
        let stats = link("out", cache.to_str().unwrap(), &["-Wl,--incremental,--no-fork,--stats"]);
        link("fresh", "0", &[]);
        assert_eq!(stdout_of(&self.dir.join("fresh")), expected);
        assert_eq!(stdout_of(&self.dir.join("out")), expected, "the relinked program runs another copy\n{stats}");
        stats
    }
}

pub(super) fn patched(stats: &str) {
    assert!(stats.contains("replace-link"), "the relink did not patch\n{stats}");
}

/// Code that nothing calls names a hidden function that nothing else does,
/// as rustc's codegen units often do. A full link discards both, so the
/// reference hides nothing in the image. Once the code is called, what
/// defines the function is laid out with it.
#[test]
fn a_hidden_name_only_dead_code_uses_is_patched_around() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir();
    let dir = temp.path();
    let flags = ["-fPIE", "-pie", "-ffunction-sections", "-Wl,--gc-sections"];
    let session = Session { dir, driver: "gcc", flags: &flags, objects: &["main.o", "far.o"] };
    std::fs::write(
        dir.join("far.c"),
        "__attribute__((visibility(\"hidden\"))) int deep(int x) { return x + 40; }\nint near(int x) { return x + 1; }\n",
    )
    .unwrap();
    session.run("0", &[&["-O1", "-c", "far.c"][..], &flags].concat());
    let main = |dead: &str, value: &str| {
        format!(
            "#include <stdio.h>\nint near(int);\n__attribute__((visibility(\"hidden\"))) int deep(int);\n{dead}\
             int main(void) {{ printf(\"%d\\n\", {value}); return 0; }}\n"
        )
    };
    let dead = "int unused(int x) { return deep(x) * 2; }\n";
    session.step("main.c", &main("", "near(1)"), "2\n");
    patched(&session.step("main.c", &main(dead, "near(2)"), "3\n"));
    patched(&session.step("main.c", &main(dead, "near(3)"), "4\n"));
    patched(&session.step("main.c", &main(dead, "unused(3)"), "86\n"));
    session.step("main.c", &main(dead, "near(4)"), "5\n");
    session.step("main.c", &main("", "near(5)"), "6\n");
}

/// Functions of an unchanged object that the link discarded, with zero-filled
/// variables of their own, as the standard library's of Rust have. The link
/// notes which of an object's zero-filled sections the image holds, so an
/// edit that calls such a function gets its variable too, and one that has a
/// variable already keeps the only copy.
#[test]
fn a_zero_filled_variable_the_link_discarded_comes_back_once() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let far = "static int seen[100], calls;\nint near(int x) { return x + 1; }\n\
        int note(int x) { calls++; return seen[x] += x; }\nint noted(int x) { return seen[x]; }\n\
        int count(void) { return calls; }\nint other(void) { static long n[9]; return (int)++n[3]; }\n";
    let main = |sum: &str| {
        format!(
            "#include <stdio.h>\nint near(int), note(int), noted(int), count(void), other(void);\n\
             int main(void) {{ int n = 0; {sum}; printf(\"%d\\n\", n); return 0; }}\n"
        )
    };
    let history = |more: &[&str]| {
        let temp = gnu_dir();
        let dir = temp.path();
        let flags = [&["-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections"], more].concat();
        let session = Session { dir, driver: "gcc", flags: &flags, objects: &["main.o", "far.o"] };
        std::fs::write(dir.join("far.c"), far).unwrap();
        session.run("0", &[&["-O1", "-c", "far.c"][..], &flags].concat());
        session.step("main.c", &main("n = near(1)"), "2\n");
        session.step("main.c", &main("n = near(2)"), "3\n");
        let edits = [
            ("n = near(2); note(5); note(5); n += note(5)", "18\n"),
            // Another discarded function reads what is there now.
            ("n = near(2); note(5); note(5); n += noted(5)", "13\n"),
            ("n = near(2); note(5); note(6); n += count() * 100 + noted(6)", "209\n"),
            ("other(); n = near(2); note(5); n += other() * 1000 + count()", "2004\n"),
        ];
        for (sum, expected) in edits {
            patched(&session.step("main.c", &main(sum), expected));
        }
    };
    std::thread::scope(|scope| {
        scope.spawn(|| history(&["-fPIE", "-pie"]));
        scope.spawn(|| history(&["-fno-pie", "-no-pie"]));
    });
    // The image has the variable from the start, and the record tells it.
    let temp = gnu_dir();
    let dir = temp.path();
    let flags = ["-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections"];
    let session = Session { dir, driver: "gcc", flags: &flags, objects: &["main.o", "far.o"] };
    std::fs::write(dir.join("far.c"), far).unwrap();
    session.run("0", &[&["-O1", "-c", "far.c"][..], &flags].concat());
    session.step("main.c", &main("n = note(5)"), "5\n");
    session.step("main.c", &main("n = note(6)"), "6\n");
    session.step("main.c", &main("note(6); n = noted(6) + 1"), "7\n");
    session.step("main.c", &main("note(6); n = noted(6) + count() * 10"), "16\n");
}

/// Edits that stop calling the functions of one unchanged object one by one.
/// A full link discards each, unwind record and all, so a patch lays the
/// object out again without it, and has to know what it laid out to do so
/// for the next.
#[test]
fn an_object_loses_one_function_after_another() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir();
    let dir = temp.path();
    let flags = ["-fPIE", "-pie", "-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections"];
    let session = Session { dir, driver: "gcc", flags: &flags, objects: &["main.o", "far.o"] };
    let far = "__attribute__((noinline)) static int shared(int x) { return x * 3; }\nint table[] = {5, 6, 7};\n\
        int one(int x) { return shared(x) + 1; }\nint two(int x) { return shared(x) + table[x]; }\n\
        int three(int x) { return one(x) * 2; }\nint four(int x) { return x - 1; }\n";
    std::fs::write(dir.join("far.c"), far).unwrap();
    session.run("0", &[&["-O1", "-fno-inline", "-c", "far.c"][..], &flags].concat());
    let main = |value: &str| {
        format!(
            "#include <stdio.h>\nint one(int), two(int), three(int), four(int);\n\
             int main(void) {{ printf(\"%d\\n\", {value}); return 0; }}\n"
        )
    };
    session.step("main.c", &main("one(1) + two(1) + three(1) + four(1)"), "21\n");
    session.step("main.c", &main("one(1) + two(1) + three(1) + four(2)"), "22\n");
    for (value, expected) in [
        ("one(1) + two(1) + three(1)", "21\n"),
        ("one(1) + three(1)", "12\n"),
        ("one(2)", "7\n"),
        ("four(2)", "1\n"),
        // What went comes back.
        ("four(2) + two(2)", "14\n"),
        ("four(3) + three(2)", "16\n"),
        ("four(3)", "2\n"),
    ] {
        patched(&session.step("main.c", &main(value), expected));
    }
}

/// The names of `file` that `nm` lists with `args`.
fn names(dir: &Path, file: &str, args: &[&str]) -> Vec<String> {
    let output = Command::new("nm").current_dir(dir).args(args).arg(file).output().unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let text = String::from_utf8(output.stdout).unwrap();
    text.lines().filter_map(|line| line.split_whitespace().last()).map(str::to_owned).collect()
}

/// An edit stops calling a hidden function of an unchanged object that also
/// exports one, in the same section or as what the hidden one calls. A full
/// link keeps what it exports, though nothing in the program uses it.
#[test]
fn an_exported_function_outlives_the_last_call_of_a_hidden_one() {
    skip_unless!(available("gcc") && available("nm"), "skipping: gcc or nm not available");
    for (sections, body) in [("-fno-function-sections", "x + 1"), ("-ffunction-sections", "shown(x) - 8")] {
        let temp = gnu_dir();
        let dir = temp.path();
        let flags = ["-fPIE", "-pie", sections, "-Wl,--gc-sections,--export-dynamic"];
        let session = Session { dir, driver: "gcc", flags: &flags, objects: &["main.o", "far.o"] };
        let far = format!(
            "__attribute__((noinline)) int shown(int x) {{ return x + 9; }}\n\
             __attribute__((visibility(\"hidden\"))) int hidden(int x) {{ return {body}; }}\n"
        );
        std::fs::write(dir.join("far.c"), far).unwrap();
        session.run("0", &[&["-O1", "-c", "far.c"][..], &flags].concat());
        let main = |value: &str| {
            format!(
                "#include <stdio.h>\nint hidden(int);\nint main(void) {{ printf(\"%d\\n\", {value}); return 0; }}\n"
            )
        };
        session.step("main.c", &main("hidden(1)"), "2\n");
        session.step("main.c", &main("hidden(1) + hidden(1)"), "4\n");
        for (value, expected) in [("4", "4\n"), ("5 + hidden(1)", "7\n"), ("6", "6\n")] {
            let stats = session.step("main.c", &main(value), expected);
            patched(&stats);
            let exported = names(dir, "out", &["-D", "--defined-only"]);
            assert!(exported.iter().any(|name| name == "shown"), "{sections}, {value}: {exported:?}\n{stats}");
        }
    }
}

/// A patch brings back an object whose functions share a section and call
/// one another, and the next edit stops calling them again. Their calls of
/// each other keep neither them nor the import that only they use.
#[test]
fn functions_that_call_each_other_go_again_with_their_import() {
    skip_unless!(available("gcc") && available("nm"), "skipping: gcc or nm not available");
    let temp = gnu_dir();
    let dir = temp.path();
    let flags = ["-fPIE", "-pie", "-fno-function-sections", "-Wl,--gc-sections"];
    let session = Session { dir, driver: "gcc", flags: &flags, objects: &["main.o", "far.o"] };
    let far = "int abs(int);\n__attribute__((noinline)) int inner(int x) { return (abs)(x) + 1; }\n\
        int outer(int x) { return inner(x) * 2; }\n";
    std::fs::write(dir.join("far.c"), far).unwrap();
    session.run("0", &[&["-O1", "-fno-builtin", "-c", "far.c"][..], &flags].concat());
    let main = |value: &str| {
        format!("#include <stdio.h>\nint outer(int);\nint main(void) {{ printf(\"%d\\n\", {value}); return 0; }}\n")
    };
    session.step("main.c", &main("outer(1)"), "4\n");
    session.step("main.c", &main("outer(1) + outer(1)"), "8\n");
    let edits = [("7", "7\n"), ("outer(3)", "8\n"), ("9", "9\n"), ("1 + outer(4)", "11\n"), ("3", "3\n")];
    for (value, expected) in edits {
        let stats = session.step("main.c", &main(value), expected);
        patched(&stats);
        let left = [names(dir, "out", &["-D"]), names(dir, "out", &[])].concat();
        for name in ["abs", "inner", "outer"] {
            let has = left.iter().any(|left| left.split('@').next() == Some(name));
            assert_eq!(has, value.contains("outer"), "{name} with {value}\n{stats}");
        }
    }
}

/// A function that nothing calls refers to a name as hidden, which hides the
/// definition though a full link drops both. An edit that calls what was
/// defined brings it back, and the image must not export it.
#[test]
fn a_dropped_hidden_reference_hides_a_definition_that_comes_back() {
    skip_unless!(available("gcc") && available("nm"), "skipping: gcc or nm not available");
    let temp = gnu_dir();
    let dir = temp.path();
    let flags = ["-fPIE", "-pie", "-ffunction-sections", "-Wl,--gc-sections,--export-dynamic-symbol=near*"];
    let session = Session { dir, driver: "gcc", flags: &flags, objects: &["main.o", "far.o", "other.o"] };
    std::fs::write(dir.join("far.c"), "int near(int x) { return x + 1; }\nint near_too(int x) { return x + 2; }\n")
        .unwrap();
    std::fs::write(
        dir.join("other.c"),
        "__attribute__((visibility(\"hidden\"))) int near(int);\n\
         int dead(int x) { return near(x) + 1; }\nint live(int x) { return x; }\n",
    )
    .unwrap();
    session.run("0", &[&["-O1", "-c", "far.c", "other.c"][..], &flags].concat());
    let main = |value: &str| {
        format!(
            "#include <stdio.h>\nint near(int), near_too(int), live(int), dead(int);\n\
             int main(void) {{ printf(\"%d\\n\", {value}); return 0; }}\n"
        )
    };
    let exported = |file: &str| {
        let mut names = names(dir, file, &["-D", "--defined-only"]);
        names.retain(|name| name.starts_with("near"));
        names
    };
    session.step("main.c", &main("live(1)"), "1\n");
    // With what the patch adds to the object that has the reference, or not.
    for value in ["live(1) + near(1)", "dead(0) + live(1)"] {
        session.step("main.c", &main("live(1) + live(1)"), "2\n");
        session.step("main.c", &main(value), "3\n");
        assert_eq!(exported("out"), exported("fresh"), "{value}");
    }
}

/// The link drops a hidden function that nothing calls, but its view hides another object's weak definition, which is
/// in a section that stays. Without the hidden one the image has to export the other.
#[test]
fn a_definition_is_exported_once_a_dropped_hidden_one_goes() {
    skip_unless!(available("gcc") && available("nm"), "skipping: gcc or nm not available");
    let temp = gnu_dir();
    let dir = temp.path();
    let flags = ["-fPIE", "-pie", "-Wl,--gc-sections", "-rdynamic"];
    let session = Session { dir, driver: "gcc", flags: &flags, objects: &["main.o", "far.o", "other.o"] };
    let far = "__attribute__((weak)) int near(int x) { return x + 1; }\nint far(int x) { return x; }\n";
    std::fs::write(dir.join("far.c"), far).unwrap();
    let main = "#include <stdio.h>\nint far(int), live(int);\n\
        int main(void) { printf(\"%d\\n\", far(1) + live(1)); return 0; }\n";
    std::fs::write(dir.join("main.c"), main).unwrap();
    session.run("0", &[&["-O1", "-c", "far.c", "main.c"][..], &flags].concat());
    let hidden = "__attribute__((visibility(\"hidden\"), section(\".text.near\"))) int near(int x) { return x + 2; }\n";
    let exported = |file: &str| names(dir, file, &["-D", "--defined-only"]).iter().any(|name| name == "near");
    session.step("other.c", &format!("{hidden}int live(int x) {{ return x; }}\n"), "2\n");
    session.step("other.c", &format!("{hidden}int live(int x) {{ return x + 1; }}\n"), "3\n");
    assert!(!exported("out") && !exported("fresh"));
    let stats = session.step("other.c", "int live(int x) { return x + 2; }\n", "4\n");
    assert!(exported("fresh"));
    assert!(exported("out"), "{stats}");
}

/// An unchanged object takes `dead` over from an edited one, so the patch lays it out whole again. It has a weak copy of
/// `value` that the link discarded, like the strong one of another object. The edit uses the name: the strong one wins.
#[test]
fn a_discarded_weak_copy_does_not_come_back_before_a_strong_one() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    for flags in [["-fPIE", "-pie"], ["-fno-pie", "-static"]] {
        let temp = gnu_dir();
        let dir = temp.path();
        let flags = [&flags[..], &["-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections"]].concat();
        let objects = ["main.o", "weak.o", "strong.o"];
        let session = Session { dir, driver: "gcc", flags: &flags, objects: &objects };
        let weak =
            "__attribute__((weak)) int value = 34;\nint near(int x) { return x; }\nint dead(void) { return 1; }\n";
        std::fs::write(dir.join("weak.c"), weak).unwrap();
        std::fs::write(dir.join("strong.c"), "int value = 24;\n").unwrap();
        session.run("0", &[&["-O1", "-c", "weak.c", "strong.c"][..], &flags].concat());
        let main = |sum: &str| {
            format!(
                "#include <stdio.h>\nextern int value;\nint near(int);\n\
                 __attribute__((weak)) int dead(void) {{ return 2; }}\n\
                 int main(void) {{ printf(\"%d\\n\", {sum}); return 0; }}\n"
            )
        };
        session.step("main.c", &main("near(1)"), "1\n");
        session.step("main.c", &main("near(1) + value"), "25\n");
        session.step("main.c", &main("near(2)"), "2\n");
        session.step("main.c", &main("near(2) + value"), "26\n");
    }
}
