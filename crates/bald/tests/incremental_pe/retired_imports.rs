//! A patch that drops an import between two others gives its DLL a second
//! descriptor, since each names one run of addresses.

use crate::support::coff_imports;
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::command_in;
use bald_test_support_pe::pe::{P, run, stderr};

const TARGETS: [(&str, &str, &str, &str); 2] =
    [("x86_64-w64-windows-gnu", "i386:x86-64", "i386pep", ""), ("i686-w64-windows-gnu", "i386", "i386pe", "_")];

fn imported(report: &str) -> Vec<String> {
    let mut names: Vec<_> =
        report.lines().filter_map(|line| line.trim().strip_prefix("Symbol: ")).map(str::to_owned).collect();
    names.sort_unstable();
    names
}

/// GNU ld's import directory covers all of `.idata`, not only the
/// descriptors: another one does not fit before the lookup tables.
#[test]
fn a_split_gnu_import_table_leaves_the_lookup_tables_alone() {
    let Some(t) = P::with_extra_tools(&["llvm-dlltool", "llvm-readobj"]) else { return };
    for (target, machine, emulation, prefix) in TARGETS {
        let names = ["first", "second", "third"];
        for dll in ["one", "two"] {
            let exports: String = names.iter().map(|name| format!("{dll}_{name}\n")).collect();
            std::fs::write(t.path("dll.def"), format!("LIBRARY {dll}.dll\nEXPORTS\n{exports}")).unwrap();
            let library = format!("{dll}.lib");
            run(command_in("llvm-dlltool", t.path("")).args(["-m", machine, "-d", "dll.def", "-l", &library]));
        }
        let user = |file: &str, entry: &str, dll: &str, names: &[&str]| {
            let calls: String = names.iter().map(|name| format!("call {prefix}{dll}_{name}\n")).collect();
            t.cc_flags(target, file, &format!(".text\n.globl {entry}\n{entry}: {calls}ret\n"), &[]);
        };
        let link = |output: &str, cache: &std::path::Path| {
            let output = command_in(bald_executable(), t.path(""))
                .args(["-flavor", "ld.bfd", "--no-fork", "--stats", "--incremental", "-m", emulation])
                .args(["-e", "entry", "-o", output, "entry.obj", "user.obj", "one.lib", "two.lib"])
                .env("BALD_CACHE", cache)
                .output()
                .unwrap();
            assert!(output.status.success(), "{}", stderr(&output));
            stderr(&output)
        };
        let cache = t.path(&format!("cache{emulation}"));
        user("entry.s", "entry", "one", &names);
        user("user.s", "user", "two", &names);
        link("warm.exe", &cache);
        user("user.s", "user", "two", &["first", "third"]);
        let log = link("warm.exe", &cache);
        assert!(log.contains("patch-link"), "{target}: {log}");
        link("fresh.exe", "0".as_ref());
        let [warm, fresh] = coff_imports(&t, imported);
        assert_eq!(fresh.len(), 5, "{target}: {fresh:?}");
        assert_eq!(warm, fresh, "{target}");
    }
}
