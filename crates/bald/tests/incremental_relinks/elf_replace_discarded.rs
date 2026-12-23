#![cfg(target_os = "linux")]
//! Edits that name, or want back, what a full link of the program discards.
use crate::support::{gnu_dir, stdout_of};
use bald_test_support_base::elf_tools::available;
use bald_test_support_host_tools::skip_unless;
use std::path::Path;
use std::process::Command;

struct Session<'a> {
    dir: &'a Path,
    driver: &'a str,
    flags: &'a [&'a str],
    objects: &'a [&'a str],
}

impl Session<'_> {
    fn run(&self, cache: &str, args: &[&str]) -> String {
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
    fn step(&self, name: &str, text: &str, expected: &str) -> String {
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

fn patched(stats: &str) {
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
