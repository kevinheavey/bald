#![cfg(target_os = "linux")]
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, command_in, uncached_in};
use std::{path::Path, process::Command};

fn link(t: &TestDir, ld: &Path, output: &str) -> String {
    uncached_in("clang", t.dir.path())
        .arg(format!("--ld-path={}", ld.display()))
        .args(["-flto", "main.o", "common.o", "lib.a", "-o", output])
        .checked_as("link COMMON control");
    String::from_utf8(Command::new(t.path(output)).checked_as("run COMMON control").stdout).unwrap()
}

#[test]
fn native_and_llvm_common_controls_preserve_optional_references_including_opaque_tables() {
    for (compiler, mode) in [("gcc", "-fno-lto"), ("clang", "-flto")] {
        for weak in [false, true] {
            for missing in [false, true] {
                if compiler == "gcc" && missing {
                    continue;
                }
                let t = TestDir::new();
                t.write("main.c",
                    "#include <stdio.h>\nextern int d0[];int u3(void) __attribute__((weak));int main(void){printf(\"%d %d\\n\",d0[0],u3?u3():-1);return 0;}\n",
                );
                t.write("common.c", "int d0[6];\n");
                for stem in ["main", "common"] {
                    command_in("gcc", t.dir.path())
                        .args(["-O1", "-fcommon", "-c", &format!("{stem}.c"), "-o", &format!("{stem}.o")])
                        .checked_as("compile native inputs");
                }
                let data = if weak { "__attribute__((weak)) int d0[5]={9};" } else { "int d0[5];" };
                let constructor = if compiler == "gcc" {
                    "__attribute__((constructor)) static void c(void){puts(\"unexpected member\");}\n"
                } else {
                    ""
                };
                t.write("member.c", format!("#include <stdio.h>\n{data}\nint u3(void){{return 3;}}\n{constructor}"));
                command_in(compiler, t.dir.path())
                    .args(["-O1", "-fcommon", mode, "-c", "member.c", "-o", "member.o"])
                    .checked_as("compile member");
                if missing {
                    let data = std::fs::read(t.path("member.o")).unwrap();
                    let changed = bald_llvm_irsymtab::bitstream::without_symbol_tables(&data).unwrap().unwrap();
                    t.write("member.o", changed);
                }
                command_in(if compiler == "clang" { "llvm-ar" } else { "ar" }, t.dir.path())
                    .args(["rcs", "lib.a", "member.o"])
                    .checked_as("archive");
                let reference = link(&t, Path::new("/usr/bin/ld"), "ref");
                assert_eq!(reference, "0 -1\n", "{compiler} weak={weak} missing={missing}");
                let ld = bald_as(t.dir.path(), "ld");
                assert_eq!(link(&t, &ld, "out"), reference, "{compiler} weak={weak} missing={missing}");
            }
        }
    }
}
