//! Edits of MinGW programs with debug information: patched, and described as
//! a fresh link describes them, through any number of edits.

use bald_test_support_base::bald_executable;
use bald_test_support_drivers::command_in;
use bald_test_support_pe::pe::{P, hex, readobj, run, stderr, wait_for_cache};
use std::collections::BTreeMap;
use std::process::Command;

const TARGETS: [(&str, &str, &str); 2] =
    [("x86_64-w64-windows-gnu", "i386pep", ""), ("i686-w64-windows-gnu", "i386pe", "_")];

const START: &str = "int edited(int); int table[4]; int start(void) { return edited(3) + table[1]; }";

/// A source whose function has `size` more statements, and with it more
/// debug information.
fn source(size: usize) -> String {
    let more: String = (0..size).map(|at| format!("  int v{at} = x * {at} + volatile_;\n  sum += v{at};\n")).collect();
    format!("volatile int volatile_;\nint edited(int x) {{\n  int sum = x;\n{more}  return sum;\n}}\n")
}

struct Program<'a> {
    t: &'a P,
    driver: &'a str,
    emulation: &'a str,
    prefix: &'a str,
}

impl Program<'_> {
    /// Link through the cache, or afresh without one: what the link said.
    fn link(&self, output: &str, flags: &[&str]) -> String {
        let cache = if output == "warm.exe" { self.t.path("cache") } else { "0".into() };
        wait_for_cache(&cache);
        let output = command_in(bald_executable(), self.t.path(""))
            .args(["--flavor", self.driver, "-m", self.emulation, "--stats", "-e"])
            .args([&format!("{}start", self.prefix), "-o", output, "start.obj", "edited.obj"])
            .args(flags)
            .env("BALD_CACHE", &cache)
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", stderr(&output));
        stderr(&output)
    }

    /// The global functions' and variables' addresses.
    fn symbols(&self, image: &str) -> BTreeMap<String, u64> {
        let text = run(Command::new("llvm-nm").arg(self.t.path(image)));
        text.lines()
            .filter_map(|line| {
                let mut words = line.split_whitespace();
                let (address, _, name) = (words.next()?, words.next()?, words.next()?);
                Some((name.to_owned(), u64::from_str_radix(address, 16).ok()?))
            })
            .collect()
    }

    /// What `image` says of the units that compilers made: their entries' attributes, lines and frames,
    /// with addresses as distances from their function or variable.
    fn described(&self, image: &str) -> Vec<String> {
        let symbols = self.symbols(image);
        let place = |text: &str| {
            let address = hex(text);
            let near = ["edited", "start", "volatile_", "table"].into_iter().find_map(|name| {
                let from = address.checked_sub(symbols[&format!("{}{name}", self.prefix)])?;
                (from < 0x2000 && (from < 16 || !name.contains(['_', 'b']))).then(|| format!("{name}+{from:#x}"))
            });
            near.unwrap_or_else(|| text.to_owned())
        };
        let dump = |option: &str| run(Command::new("llvm-dwarfdump").arg(option).arg(self.t.path(image)));
        // A patch names the units it empties `<gone>`, and a jump's `<jump>`.
        let compiled = |unit: &str| unit.contains("DW_AT_name") && !unit.contains("DW_AT_name\t(\"<");
        let mut found = Vec::new();
        for unit in dump("--debug-info").split("Compile Unit: ").filter(|unit| compiled(unit)) {
            for line in unit.lines().map(str::trim) {
                if line.starts_with("DW_AT_name") {
                    found.push(line.to_owned());
                }
                let addresses = ["DW_AT_low_pc", "DW_AT_location", "DW_AT_high_pc"];
                if addresses.iter().any(|name| line.starts_with(name))
                    && let Some((_, text)) = line.split_once("0x")
                {
                    let digits: String = text.chars().take_while(char::is_ascii_hexdigit).collect();
                    found.push(line.split("0x").next().unwrap().to_owned() + &place(&format!("0x{digits}")));
                }
            }
        }
        // An edit leaves its object's old table, which no unit names any more.
        let used: Vec<u64> = dump("--debug-info")
            .split("Compile Unit: ")
            .filter(|unit| compiled(unit))
            .filter_map(|unit| Some(hex(unit.split_once("DW_AT_stmt_list\t(")?.1.split_once(')')?.0)))
            .collect();
        for table in dump("--debug-line").split("debug_line[").skip(1) {
            if !used.contains(&hex(table.split_once(']').unwrap().0)) {
                continue;
            }
            for line in table.lines().filter(|line| line.starts_with("0x0") && line.contains("is_stmt")) {
                let (address, row) = line.split_once(' ').unwrap();
                found.push(format!("{} {}", place(address), row.split_whitespace().collect::<Vec<_>>().join(" ")));
            }
        }
        // An emptied frame description covers nothing.
        for line in dump("--debug-frame").lines().filter(|line| line.contains(" FDE ")) {
            let (start, end) = line.split_once("pc=").unwrap().1.split_once("...").unwrap();
            if start != end {
                found.push(format!(
                    "frame {} {}",
                    place(&format!("0x{start}")),
                    hex(&format!("0x{end}")) - hex(&format!("0x{start}"))
                ));
            }
        }
        found.sort();
        found
    }

    /// Link in both ways and compare: whether the first was a patch.
    fn relink(&self, flags: &[&str], context: &str) -> bool {
        let log = self.link("warm.exe", flags);
        self.link("fresh.exe", flags);
        let warm = self.described("warm.exe");
        assert!(warm.iter().any(|line| line.contains("DW_AT_name")), "{context}");
        let fresh = self.described("fresh.exe");
        let only = |a: &[String], b: &[String]| a.iter().filter(|line| !b.contains(line)).cloned().collect::<Vec<_>>();
        assert!(warm == fresh, "{context}: {:#?} not {:#?}: {log}", only(&warm, &fresh), only(&fresh, &warm));
        log.contains("patch-link: ") || log.contains("replace-link: ")
    }

    fn sections(&self, image: &str) -> Vec<(String, u64, u64)> {
        let text = readobj(&["--sections"], &self.t.path(image));
        let field = |section: &str, name: &str| {
            section
                .lines()
                .find_map(|line| line.trim().strip_prefix(name)?.split_whitespace().next().map(str::to_owned))
        };
        text.split("Section {")
            .skip(1)
            .map(|s| {
                let of = |name| hex(&field(s, name).unwrap());
                (field(s, "Name: ").unwrap(), of("VirtualAddress: "), of("VirtualSize: "))
            })
            .collect()
    }
}

#[test]
fn edits_with_debug_information_are_patched_and_described() {
    let Some(t) = P::with_extra_tools(&["clang", "llvm-dwarfdump", "llvm-nm"]) else { return };
    for (triple, emulation, prefix) in TARGETS {
        for (driver, version) in [("ld.lld", "-gdwarf-5"), ("ld.bfd", "-gdwarf-4")] {
            let _ = std::fs::remove_file(t.path("cache"));
            let _ = std::fs::remove_file(t.path("warm.exe"));
            let program = Program { t: &t, driver, emulation, prefix };
            let compile = |name: &str, text: &str| t.cc_flags(triple, name, text, &["-O0", version, "-fno-ident"]);
            compile("start.c", START);
            compile("edited.c", &source(1));
            program.relink(&["--incremental"], "the first link");
            let first = program.sections("warm.exe");
            // Growth beyond the function's slot, which leaves a jump and grows every
            // debug section, then shrinking, no change of size and growth again.
            for (step, size) in [6, 40, 3, 41, 2, 42].into_iter().enumerate() {
                let context = format!("{triple} {driver} step {step}");
                compile("edited.c", &source(size));
                assert!(program.relink(&["--incremental"], &context), "{context} is a full link");
                if size > 30 {
                    let jumps =
                        |image| program.symbols(image).keys().filter(|name| name.contains("_ZThn0_6edited")).count();
                    assert_eq!((jumps("warm.exe"), jumps("fresh.exe")), (1, 0), "{context}");
                }
            }
            let sections = program.sections("warm.exe");
            assert_eq!(
                first.iter().map(|section| &section.0).collect::<Vec<_>>(),
                sections.iter().map(|section| &section.0).collect::<Vec<_>>()
            );
            // Windows loads no image with a hole between its sections.
            for pair in sections.windows(2) {
                assert_eq!(
                    (pair[0].1 + pair[0].2).next_multiple_of(4096),
                    pair[1].1,
                    "{triple} {driver}: {sections:x?}"
                );
            }
        }
    }
}

#[test]
fn code_edits_keep_identical_debug_contributions_until_the_description_changes() {
    let Some(t) = P::with_extra_tools(&["clang", "llvm-dwarfdump", "llvm-nm"]) else { return };
    for (triple, emulation, prefix) in TARGETS {
        for (driver, version) in [("ld.lld", "-gdwarf-5"), ("ld.bfd", "-gdwarf-4")] {
            let _ = std::fs::remove_file(t.path("cache"));
            let _ = std::fs::remove_file(t.path("warm.exe"));
            let program = Program { t: &t, driver, emulation, prefix };
            let compile = |arg: &str, value: u32| {
                let text = format!("volatile int volatile_; int edited(int {arg}) {{ return {arg} + N + volatile_; }}");
                t.cc_flags(triple, "edited.c", &text, &["-O0", version, &format!("-DN={value}")]);
            };
            let debug =
                || program.sections("warm.exe").into_iter().filter(|s| s.0.starts_with(".debug_")).collect::<Vec<_>>();
            t.cc_flags(triple, "start.c", START, &["-O0", version]);
            compile("x", 1);
            program.link("warm.exe", &["--incremental"]);
            let first = debug();
            assert!(!first.is_empty());
            for value in [2, 3] {
                compile("x", value);
                let context = format!("{triple} {driver} N={value}");
                assert!(program.relink(&["--incremental"], &context), "{context} is a full link");
                assert_eq!(debug(), first, "{context}");
            }
            // Same lengths, different debug bytes. A new description is
            // needed, and the next code edit should reuse that one too.
            compile("y", 3);
            assert!(program.relink(&["--incremental"], "rename"));
            let renamed = debug();
            assert_ne!(renamed, first);
            compile("y", 4);
            assert!(program.relink(&["--incremental"], "edit after rename"));
            assert_eq!(debug(), renamed);
        }
    }
}

/// What patches leave behind does not grow without limit.
#[test]
fn many_edits_end_in_a_full_link_that_drops_old_debug_information() {
    let Some(t) = P::with_extra_tools(&["clang", "llvm-dwarfdump", "llvm-nm"]) else { return };
    let (triple, emulation, prefix) = TARGETS[0];
    let program = Program { t: &t, driver: "ld.lld", emulation, prefix };
    let compile = |name: &str, text: &str| t.cc_flags(triple, name, text, &["-O0", "-g"]);
    compile("start.c", START);
    // Names of megabytes, so that a few edits reach the limit.
    let long = |step: usize| format!("{}\nint n{step}_{};\n", source(step + 1), "x".repeat(3 << 20));
    compile("edited.c", &long(0));
    program.link("warm.exe", &["--incremental"]);
    let mut patched = Vec::new();
    for step in 1..12 {
        compile("edited.c", &long(step));
        patched.push(program.link("warm.exe", &["--incremental"]).contains("patch-link: "));
        let size = std::fs::metadata(t.path("warm.exe")).unwrap().len();
        assert!(size < 80 << 20, "{size} bytes after edit {step}");
    }
    assert!(patched[0] && patched.contains(&false), "{patched:?}");
}

/// By default, an output's first link leaves no room and keeps no cache, and
/// the next prepares patches. GCC's `-O` changes nothing (CMake's
/// RelWithDebInfo), but with `-flto` no link leaves room.
#[test]
fn a_default_link_patches_from_the_third_on() {
    let Some(t) = P::with_extra_tools(&["clang", "llvm-dwarfdump", "llvm-nm"]) else { return };
    let (triple, emulation, prefix) = TARGETS[0];
    let compile = |name: &str, text: &str| t.cc_flags(triple, name, text, &["-O0", "-g"]);
    compile("start.c", START);
    let gcc = [None, Some("'-O2' '-g'")];
    for (driver, options) in ["ld.lld", "ld.bfd"].into_iter().flat_map(|driver| gcc.map(|gcc| (driver, gcc))) {
        let home = t.path(&format!("home-{driver}"));
        let _ = std::fs::remove_dir_all(&home);
        std::fs::create_dir(&home).unwrap();
        let run = |options: Option<&str>, flags: &[&str], out: &str| {
            let output = command_in(bald_executable(), t.path(""))
                .args(["--flavor", driver, "-m", emulation, "--stats", "-e"])
                .args([&format!("{prefix}start"), "-o", out, "start.obj", "edited.obj"])
                .args(flags)
                .env_remove("BALD_CACHE")
                .env("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL", "1")
                .env("BALD_INTERNAL_USER_CACHE", &home)
                .env_remove("COLLECT_GCC_OPTIONS")
                .envs(options.map(|options| ("COLLECT_GCC_OPTIONS", options)))
                .output()
                .unwrap();
            assert!(output.status.success(), "{}", stderr(&output));
            (stderr(&output).contains("patch-link: "), std::fs::metadata(t.path(out)).unwrap().len())
        };
        let link = |flags: &[&str], out: &str| run(options, flags, out);
        let out = format!("default-{driver}.exe");
        let _ = std::fs::remove_file(t.path(&out));
        compile("edited.c", &source(1));
        let plain = link(&["--no-incremental"], &format!("plain-{driver}.exe")).1;
        assert_eq!(link(&[], &out), (false, plain), "{driver}: the first link");
        let read = |name: &str| std::fs::read(t.path(name)).unwrap();
        assert!(read(&out) == read(&format!("plain-{driver}.exe")), "{driver}: the first link is not plain");
        for _ in 0..2 {
            let lto = format!("lto-{driver}.exe");
            assert_eq!(run(Some("'-O2' '-g' '-flto'"), &[], &lto).1, plain, "{driver}: an LTO link leaves room");
        }
        compile("edited.c", &source(2));
        let (patched, second) = link(&[], &out);
        assert!(!patched && second > plain && second < plain + (512 << 10), "{driver}: {second} after {plain}");
        compile("edited.c", &source(30));
        assert!(link(&[], &out).0, "{driver}: the third link is in full");
        assert_eq!(
            link(&["--cache=0"], &format!("uncached-{driver}.exe")).1,
            link(&["--no-incremental"], "plain.exe").1
        );
        assert!(!link(&["--no-incremental"], &out).0, "{driver}");
        assert!(
            std::fs::metadata(t.path(&out)).unwrap().len() < plain + 8192,
            "{driver}: --no-incremental leaves room"
        );
    }
}
