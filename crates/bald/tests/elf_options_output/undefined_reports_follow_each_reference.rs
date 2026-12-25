#![cfg(target_os = "linux")]
//! Undefined-symbol reports as each reference writes them (without line
//! tables). GNU ld 2.44: each reference's `source:(section+offset)` after an
//! `in function` line when the function changes, five of them, then the
//! sixth's place and "more undefined references ... follow". ld.lld 23
//! (`--threads=1`, whose order is the input's): the first three references,
//! each the source file then `object:(function)` ("in archive" for a
//! member), then how many more. Both name a missing `-l` library in their
//! own words.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::{bald_bfd_executable, bald_executable};
use bald_test_support_drivers::{command_in, uncached_in};
use std::process::Command;

#[test]
fn undefined_reports_and_missing_libraries_follow_each_reference() {
    let dir = std::env::temp_dir().join(format!("bald-undefined-reports-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    write("s.s", ".globl _start\n_start: call a1\ncall missing\n.section .note.GNU-stack,\"\",@progbits\n");
    write(
        "m.s",
        ".file \"m.c\"\n.text\n.globl a1, a2\n.type a1,@function\na1: call missing\ncall missing\nret\n.size a1, .-a1\n\
         .type a2,@function\na2: call missing\ncall missing\nret\n.size a2, .-a2\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    write(
        "u.s",
        ".file \"u.c\"\n.text\n.type helper,@function\nhelper: call missing\nret\n.size helper, .-helper\n\
         .globl main\n.type main,@function\nmain: call helper\ncall missing\nret\n.size main, .-main\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    for name in ["s", "m", "u"] {
        let status = command_in("as", &dir).args([&format!("{name}.s"), "-o", &format!("{name}.o")]).status();
        assert!(status.unwrap().success());
    }
    assert!(Command::new("ar").current_dir(&dir).args(["rcs", "libm.a", "m.o"]).status().unwrap().success());
    let stderr = |args: &[&str]| {
        let out = uncached_in(bald_bfd_executable(), &dir).args(args).output().unwrap();
        assert!(!out.status.success());
        String::from_utf8(out.stderr).unwrap()
    };
    // The references, at their offsets: s.o +6; m.o a1 +1, +6, a2 +c, +11; u.o helper +1, main +b.
    assert_eq!(
        stderr(&["-flavor", "ld.bfd", "s.o", "libm.a", "u.o", "-o", "out"]),
        "bald: error[symbol-resolution]: s.o: in function `_start':\n(.text+0x6): undefined reference to `missing'\n\
         libm.a(m.o): in function `a1':\nm.c:(.text+0x1): undefined reference to `missing'\n\
         m.c:(.text+0x6): undefined reference to `missing'\nlibm.a(m.o): in function `a2':\n\
         m.c:(.text+0xc): undefined reference to `missing'\nm.c:(.text+0x11): undefined reference to `missing'\n\
         u.o:u.c:(.text+0x1): more undefined references to `missing' follow\n"
    );
    assert_eq!(
        stderr(&["-flavor", "ld.lld", "s.o", "libm.a", "u.o", "-o", "out"]),
        "bald: error: undefined symbol: missing\n>>> referenced by s.o:(.text+0x6)\n\
         >>> referenced by m.c\n>>>               m.o:(a1) in archive libm.a\n>>> referenced by m.c\n\
         >>>               m.o:(a1) in archive libm.a\n>>> referenced 4 more times\n"
    );
    assert_eq!(
        stderr(&["-flavor", "ld.bfd", "s.o", "-lnope", "-o", "out"]),
        "bald: error[environment]: cannot find -lnope: No such file or directory\n"
    );
    assert_eq!(
        stderr(&["-flavor", "ld.lld", "s.o", "-lnope", "-o", "out"]),
        "bald: error: unable to find library -lnope\n"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// Under every LLD name each error starts with a plain `error: `, which build
/// tools and clang's Driver/lld-repro.c search for. Other names keep Bald's
/// category.
#[test]
fn lld_names_report_plain_errors() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("two.s", ".globl _start\n_start: call a\ncall b\n.section .note.GNU-stack,\"\",@progbits\n");
    let dir = t.dir.path();
    assert!(command_in("as", dir).args(["two.s", "-o", "two.o"]).status().unwrap().success());
    let stderr = |flavor: &[&str]| {
        let out = uncached_in(bald_executable(), dir).args(flavor).args(["two.o", "-o", "out"]).output().unwrap();
        assert!(!out.status.success(), "{flavor:?} linked");
        String::from_utf8(out.stderr).unwrap()
    };
    let lld = stderr(&["-flavor", "ld.lld"]);
    assert!(lld.starts_with("bald: error: undefined symbol: a\n"), "{lld}");
    assert!(lld.contains("\n\nbald: error: undefined symbol: b\n"), "{lld}");
    // LLD leaves a blank line only after an error of several lines.
    std::fs::write(dir.join("again.s"), ".globl a,b\na: b: ret\n").unwrap();
    std::fs::write(dir.join("v.map"), "V1 { global: none; nil; };\n").unwrap();
    assert!(command_in("as", dir).args(["again.s", "-o", "again.o"]).status().unwrap().success());
    std::fs::copy(dir.join("again.o"), dir.join("copy.o")).unwrap();
    let twice = stderr(&["-flavor", "ld.lld", "again.o", "copy.o"]);
    assert!(twice.starts_with("bald: error: duplicate symbol: a\n"), "{twice}");
    assert!(twice.contains("\n\nbald: error: duplicate symbol: b\n"), "{twice}");
    let versions = stderr(&["-flavor", "ld.lld", "-shared", "--version-script=v.map"]);
    let unassigned = |name| {
        format!("bald: error: version script assignment of 'V1' to symbol '{name}' failed: symbol not defined\n")
    };
    assert!(versions.contains(&(unassigned("none") + &unassigned("nil"))), "{versions}");
    for name in ["ld64.lld", "lld-link", "wasm-ld"] {
        let text = stderr(&["-flavor", name]);
        assert!(text.contains("bald: error: ") && !text.contains("error["), "{name}: {text}");
    }
    for flavor in [&[][..], &["-flavor", "ld.bfd"]] {
        let text = stderr(flavor);
        assert!(text.starts_with("bald: error[symbol-resolution]: "), "{flavor:?}: {text}");
    }
}

/// With line tables both references name the source line: GNU ld the full
/// path (`dir/u.c:2:(.text+...)`), ld.lld the table's name, then the path
/// under the directory DWARF 5 lists (`u.c:2 (dir/u.c:2)`).
#[test]
fn undefined_reports_name_source_lines_from_dwarf() {
    let dir = std::env::temp_dir().join(format!("bald-undefined-lines-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("u.c"), "void missing(void);\nvoid helper(void) { missing(); }\n").unwrap();
    std::fs::write(dir.join("s.s"), ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n").unwrap();
    let compiled = command_in("gcc", &dir).args(["-g", "-gdwarf-5", "-O0", "-c", "u.c", "-o", "u.o"]).status();
    assert!(compiled.unwrap().success());
    assert!(Command::new("as").current_dir(&dir).args(["s.s", "-o", "s.o"]).status().unwrap().success());
    let stderr = |personality: &str| {
        let out = uncached_in(bald_bfd_executable(), &dir)
            .args(["-flavor", personality, "s.o", "u.o", "-o", "out"])
            .output()
            .unwrap();
        String::from_utf8(out.stderr).unwrap()
    };
    let path = dir.join("u.c");
    let path = path.display();
    let gnu = stderr("ld.bfd");
    assert!(gnu.contains(&format!("u.o: in function `helper':\n{path}:2:(.text+0x")), "{gnu}");
    let lld = stderr("ld.lld");
    assert!(lld.contains(&format!(">>> referenced by u.c:2 ({path}:2)\n>>>               u.o:(helper)")), "{lld}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// clang's DWARF 5 keeps a unit's low address in `.debug_addr`, and an
/// initializer has no line-table row: its line is the variable's
/// declaration. A hidden symbol's report names its references too, and an
/// object is named by its path, as two directories may hold the same name.
#[test]
fn undefined_reports_name_lines_for_clang_data_and_hidden_references() {
    let Some(scratch) = TestDir::requiring(&["clang", "ar"], "no clang or ar") else { return };
    let dir = scratch.dir.path();
    std::fs::create_dir(dir.join("sub")).unwrap();
    let source = "extern int value;\n__attribute__((visibility(\"hidden\"))) int secret(void);\n\
                  static int *kept[] = {\n  &value };\nint call(void) {\n  return secret() + *kept[0]; }\n";
    std::fs::write(dir.join("u.c"), source).unwrap();
    std::fs::write(dir.join("s.c"), "int call(void);\nvoid _start(void) { call(); }\n").unwrap();
    let path = dir.join("u.c");
    let path = path.display();
    for version in ["-gdwarf-4", "-gdwarf-5"] {
        for name in ["s", "u"] {
            let (input, output) = (format!("{name}.c"), format!("sub/{name}.o"));
            let compiled = command_in("clang", dir)
                .args(["--target=x86_64-linux-gnu", "-O0", version, "-c", &input, "-o", &output])
                .status();
            assert!(compiled.unwrap().success());
        }
        let thin = dir.join("libthin.a");
        let _ = std::fs::remove_file(&thin);
        assert!(command_in("ar", dir).args(["rcsT", "libthin.a", "sub/u.o"]).status().unwrap().success());
        let stderr = |personality: &str, input: &str| {
            let out = uncached_in(bald_bfd_executable(), dir)
                .args(["-flavor", personality, "sub/s.o", input, "-o", "out"])
                .output()
                .unwrap();
            assert!(!out.status.success());
            String::from_utf8(out.stderr).unwrap()
        };
        let lld = stderr("ld.lld", "sub/u.o");
        let full = |line: u32| if version == "-gdwarf-5" { format!(" ({path}:{line})") } else { String::new() };
        for (symbol, line, place) in [("hidden symbol: secret", 6, "call"), ("symbol: value", 3, "kept")] {
            let report = format!(
                "undefined {symbol}\n>>> referenced by u.c:{line}{}\n>>>               sub/u.o:({place})\n",
                full(line)
            );
            assert!(lld.contains(&report), "{version}: {report}\n{lld}");
        }
        let thin = stderr("ld.lld", "libthin.a");
        assert!(thin.contains(">>>               sub/u.o:(call) in archive libthin.a\n"), "{thin}");
        let gnu = stderr("ld.bfd", "sub/u.o");
        assert!(gnu.contains(&format!("sub/u.o: in function `call':\n{path}:6:(.text+0x")), "{gnu}");
        assert!(gnu.contains(&format!("{path}:3:(.data")) && gnu.contains("undefined reference to `value'"), "{gnu}");
        assert!(gnu.contains("undefined reference to `secret'\n"), "{gnu}");
        assert!(gnu.ends_with("hidden symbol `secret' isn't defined\n"), "{gnu}");
    }
}
