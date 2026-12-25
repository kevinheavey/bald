//! For windows-gnu, rustc has dlltool make the import library of a
//! `raw-dylib` block anew for each link, in the link's own directory.
//! dlltool names the library's symbols after that path.

use crate::support::{assemble, coff_imports};
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::command_in;
use bald_test_support_pe::pe::{P, has, run, stderr};

const DLLTOOL: &str = "x86_64-w64-mingw32-dlltool";

/// The DLLs an image imports, in order, each with its functions.
fn imported(report: &str) -> Vec<(String, Vec<String>)> {
    let mut dlls: Vec<(String, Vec<String>)> = Vec::new();
    for line in report.lines().map(str::trim) {
        if let Some(dll) = line.strip_prefix("Name: ") {
            dlls.push((dll.to_owned(), Vec::new()));
        } else if let Some(symbol) = line.strip_prefix("Symbol: ") {
            dlls.last_mut().unwrap().1.push(symbol.split(' ').next().unwrap().to_owned());
        }
    }
    dlls.iter_mut().for_each(|(_, names)| names.sort_unstable());
    dlls.sort_unstable();
    dlls
}

#[test]
fn a_raw_dylib_library_named_after_its_link_stays_the_same_input() {
    let Some(t) = P::with_extra_tools(&["llvm-readobj"]) else { return };
    bald_test_support_host_tools::skip_unless!(has(DLLTOOL), "skipping: {DLLTOOL} missing");
    let user = |value: u32, calls: &[&str]| {
        let calls: String = calls.iter().map(|name| format!("call *__imp_{name}(%rip)\n")).collect();
        assemble(&t, "user", &format!(".globl entry\nentry: sub $40, %rsp\n{calls}mov ${value}, %eax\nret\n"));
    };
    let link = |directory: &str, exports: &str| {
        let directory = t.path(directory);
        std::fs::create_dir(&directory).unwrap();
        std::fs::write(t.path("user32.def"), format!("LIBRARY user32.dll\nEXPORTS\n{exports}")).unwrap();
        let library = directory.join("user32.dll_imports.lib");
        run(command_in(DLLTOOL, t.path(""))
            .args(["-d", "user32.def", "-D", "user32.dll", "-m", "i386:x86-64", "-f", "--64"])
            .args(["--no-leading-underscore", "--temp-prefix", "user32.dll", "-l"])
            .arg(&library));
        let [log, _] =
            [("warm.exe", t.path("cache").into_os_string()), ("fresh.exe", "0".into())].map(|(out, cache)| {
                let output = command_in(bald_executable(), t.path(""))
                    .args(["-flavor", "ld.bfd", "--no-fork", "--stats", "--incremental", "-m", "i386pep"])
                    .args(["--gc-sections", "-e", "entry", "-o", out, "user.obj"])
                    .arg(&library)
                    .env("BALD_CACHE", cache)
                    .output()
                    .unwrap();
                assert!(output.status.success(), "{}", stderr(&output));
                stderr(&output)
            });
        std::fs::remove_dir_all(directory).unwrap();
        let [warm, fresh] = coff_imports(&t, imported);
        assert_eq!(warm, fresh, "{log}");
        log
    };
    let two = "CharUpperA\nIsCharAlphaA\n";
    user(1, &["CharUpperA"]);
    link("rustcAb12Cd", two);
    for (value, directory) in [(2, "rustcZz98Yx"), (3, "rustcQq11Ww")] {
        user(value, &["CharUpperA"]);
        let log = link(directory, two);
        assert!(log.contains("patch-link"), "{log}");
    }
    // Another function of the same library, whose member names the new
    // library's descriptor, and then another library.
    user(4, &["CharUpperA", "IsCharAlphaA"]);
    link("rustcMm55Nn", two);
    user(5, &["CharUpperA", "IsCharAlphaA"]);
    link("rustcKk77Jj", two);
    user(6, &["CharUpperA"]);
    let log = link("rustcEe33Ff", "CharUpperA\nIsCharLowerA\n");
    assert!(!log.contains("patch-link"), "{log}");
}
