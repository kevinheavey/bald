//! The debug records of a weak function that another object's overrides name
//! that one, and still do when a patch moves it.
use bald_test_support_base::bald_executable;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_pe::pe::{P, has, tools};
use std::process::Command;

/// The addresses of `records` of `f`, whose lines follow the names.
fn addresses(dump: &str, records: impl Fn(&str) -> bool) -> Vec<&str> {
    let lines: Vec<&str> = dump.lines().collect();
    let named = lines.windows(2).filter(|pair| records(pair[0]) && pair[0].ends_with("`f`"));
    named.map(|pair| pair[1].split_once("addr = ").unwrap().1.split(',').next().unwrap().trim()).collect()
}

#[test]
fn records_of_an_overridden_weak_function_follow_the_moved_one() {
    skip_unless!(tools() && has("llvm-pdbutil"));
    for target in ["x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc"] {
        let t = P::new();
        let unit = |name: &str, attributes: &str, statements: usize, rest: &str| {
            let body: String = (0..statements).map(|i| format!("s += x * {i};\n")).collect();
            let source = format!(
                "extern volatile int s;\n__attribute__(({attributes}noinline)) int f(int x) {{\n{body}return x;\n}}\n{rest}"
            );
            t.cc_flags(target, name, &source, &["-O1", "-g", "-gcodeview", "-ffunction-sections"])
        };
        let main = "volatile int s; int f(int); int user(int); int entry(void) { return f(1) + user(2); }";
        let main = t.cc_flags(target, "main.c", main, &["-O1", "-g", "-gcodeview"]);
        let mut first = None;
        // The strong function grows and moves, then the weak one's object
        // changes, whose records had stayed as they were.
        for (step, (strong, weak)) in [(1, 1), (30, 1), (30, 2)].into_iter().enumerate() {
            let strong = unit("strong.c", "", strong, "");
            let weak = unit("weak.c", "weak, ", weak, "int user(int x) { return f(x) + s; }\n");
            let output = Command::new(bald_executable())
                .args(bald_test_support_incremental::SERIAL_STATS)
                .args(crate::support::CONSOLE)
                .args(["/debug", "/incremental"])
                .arg(format!("/out:{}", t.path("app.exe").display()))
                .args([&main, &weak, &strong])
                .env("BALD_CACHE", t.path("cache"))
                .output()
                .unwrap();
            let log = String::from_utf8(output.stderr).unwrap();
            assert!(output.status.success(), "{target} step {step}: {log}");
            assert_eq!(log.contains("patch-link"), step > 0, "{target} step {step}: {log}");
            let pdb = t.path("app.pdb");
            let dump = Command::new("llvm-pdbutil").args(["dump", "-symbols", "-publics"]).arg(&pdb).output().unwrap();
            let dump = String::from_utf8(dump.stdout).unwrap();
            let public = addresses(&dump, |line| line.contains("S_PUB32"));
            let procedures = addresses(&dump, |line| line.contains("S_GPROC32"));
            assert_eq!(public.len(), 1, "{dump}");
            assert_eq!(procedures, [public[0]; 2], "{target} step {step}: {log}");
            if step == 0 {
                first = Some(public[0].to_owned());
            } else {
                assert_ne!(first.as_deref(), Some(public[0]), "{target} step {step}: `f` stayed");
            }
        }
    }
}
