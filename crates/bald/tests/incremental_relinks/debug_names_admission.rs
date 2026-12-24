#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use bald_test_support_drivers::{CheckedCommand, command_in};
use bald_test_support_incremental::{checked, linked_output, x86_64_asm};
use std::process::Command;

#[test]
fn debug_name_refusals_rebuild_current_names_and_keep_timestamp_nulls() {
    for (incremental, threads) in [(false, 1), (true, 1), (false, 4), (true, 4)] {
        let dir = &bald_test_support_drivers::scratch_dir();
        x86_64_asm(
            dir,
            "entry",
            ".text\n.globl entry\nentry: call answer\nmov %eax,%edi\nmov $60,%eax\nsyscall\n.section .note.GNU-stack,\"\",@progbits\n",
        );
        let compile = |name: &str, source: &str| {
            bald_test_support_incremental::clang_object(
                dir,
                name,
                "c",
                source,
                &[
                    "-g",
                    "-gdwarf-5",
                    "-gpubnames",
                    "-O0",
                    "-fno-pic",
                    "-fno-stack-protector",
                    "-ffunction-sections",
                    "-fno-asynchronous-unwind-tables",
                    "-fno-unwind-tables",
                ],
            );
        };
        compile(
            "other",
            "struct SupportMarker { int lane; }; int other(void) { struct SupportMarker m = {2}; return m.lane; }\n",
        );
        let link = |cold| {
            let mut command = crate::support::relink_mode(dir, cold, incremental);
            command.arg(format!("--threads={threads}")).args(["--no-fork", "--stats", "--debug-names"]);
            crate::support::link_entry_for_comparison(&mut command, cold, &["other.o", "edit.o"])
        };
        let lookup = |name: &str| {
            let out = command_in("llvm-dwarfdump", dir).arg(format!("--find={name}")).arg("out").checked_output();
            String::from_utf8(out.stdout).unwrap()
        };
        for (step, name, value, old) in
            [(0, "before", 11, None), (1, "afterr", 19, Some("before")), (2, "before", 11, Some("afterr"))]
        {
            compile(
                "edit",
                &format!(
                    "int other(void); int {name}(void) {{ return {value}; }} int answer(void) {{ return {name}() + other(); }}\n"
                ),
            );
            let log = link(false);
            if step != 0 {
                assert!(!log.contains("null-link") && !log.contains("patch-link"), "{log}");
            }
            assert_eq!(Command::new(dir.join("out")).status().unwrap().code(), Some(value + 2));
            checked(command_in("llvm-dwarfdump", dir).args(["--verify", "out"]));
            let names = command_in("llvm-dwarfdump", dir).args(["--debug-names", "out"]).checked_output();
            let names = String::from_utf8(names.stdout).unwrap();
            assert_eq!(names.matches("Name Index @").count(), 1, "{names}");
            assert!(names.contains("CU count: 2"), "{names}");
            assert!(lookup(name).contains("DW_TAG_subprogram"));
            if let Some(old) = old {
                assert!(!lookup(old).contains("DW_TAG_"));
            }
            let expected = linked_output(dir);
            link(true);
            assert_eq!(expected, std::fs::read(dir.join("fresh")).unwrap());
            assert!(link(false).contains("null-link"));
            for object in ["entry.o", "other.o", "edit.o"] {
                let path = dir.join(object);
                let bytes = std::fs::read(&path).unwrap();
                std::fs::write(path, bytes).unwrap();
            }
            assert!(link(false).contains("null-link"));
            assert_eq!(expected, linked_output(dir));
        }
    }
}

/// Clang labels each `.debug_names` with a `$d` symbol on AArch64 and RISC-V,
/// which goes when the link merges the sections.
#[test]
fn edits_beside_merged_debug_names_list_each_symbol_once() {
    for triple in ["aarch64-linux-gnu", "riscv64-linux-gnu"] {
        let dir = &bald_test_support_drivers::scratch_dir();
        let compile = |name: &str, source: &str, debug: &[&str]| {
            let target = format!("--target={triple}");
            let flags = [&target, "-O1", "-ffreestanding", "-funwind-tables", "-ffunction-sections", "-fdata-sections"];
            bald_test_support_incremental::clang_object(dir, name, "c", source, &[&flags, debug].concat());
        };
        compile("entry", "int later(int); int entry(void) { return later(1); }", &["-gdwarf-5", "-gpubnames"]);
        for factor in [70000, 70001, 70002] {
            let edit = format!(
                "#define W __attribute__((weak))\nextern int absent W; W int kept = 5;\n\
                 W __attribute__((noinline)) int helper(int x) {{ volatile int a = {factor}; return a * x; }}\n\
                 W int later(int x) {{ return helper(x) + kept + (&absent != 0); }}\n"
            );
            compile("edit", &edit, &[]);
            let mut command = crate::support::relink_mode(dir, false, true);
            command.args(["--no-fork", "--stats", "--debug-names", "-e", "entry", "-o", "out", "entry.o", "edit.o"]);
            checked(&mut command);
            let table = command_in("llvm-readelf", dir).args(["-sW", "out"]).checked_output();
            let table = String::from_utf8(table.stdout).unwrap();
            for name in ["entry", "later", "helper", "kept", "absent", "edit.c"] {
                let rows = table.lines().filter(|row| row.split_whitespace().last() == Some(name)).count();
                assert_eq!(rows, 1, "{triple} {factor} {name}: {table}");
            }
        }
    }
}
