//! A PE link loads no `-plugin`. MinGW GCC passes its own `liblto_plugin`
//! on every link, which stays silent; any other plugin gets a warning that
//! its hooks do not run, as in ELF links (GNU ld PR 33764).
use bald_test_support_base::bald_as;
use bald_test_support_pe::pe::{P, has};
use std::process::{Command, Output};

/// The collect2 command line `x86_64-w64-mingw32-gcc` runs for `args`,
/// with its `-plugin` and `-plugin-opt` words.
fn collect2_args(t: &P, args: &[&str]) -> Vec<String> {
    let output = Command::new("x86_64-w64-mingw32-gcc").current_dir(t.dir.path()).arg("-###").args(args).output();
    let text = String::from_utf8_lossy(&output.unwrap().stderr).into_owned();
    let line = text.lines().find(|line| line.contains("collect2")).expect("collect2 line in gcc -### output");
    // gcc -### quotes every word that is not a bare option.
    let words = line.split_whitespace().map(|word| word.trim_matches('"').to_owned());
    words.skip(1).collect()
}

fn link(t: &P, program: &str, extra: &[&str], args: &[String]) -> Output {
    let program =
        if program == "bald" { bald_test_support_base::bald_executable() } else { bald_as(t.dir.path(), program) };
    let mut command = Command::new(program);
    command.env("BALD_CACHE", "0").current_dir(t.dir.path()).arg("--no-fork").args(extra).args(args);
    let output = command.output().unwrap();
    assert!(output.status.success(), "{command:?}: {}", String::from_utf8_lossy(&output.stderr));
    output
}

#[test]
fn mingw_links_report_plugins_bald_does_not_run() {
    if !has("x86_64-w64-mingw32-gcc") {
        eprintln!("skipping: MinGW gcc not installed");
        return;
    }
    let t = P::new();
    std::fs::write(t.path("main.c"), "int main(void) { return 0; }\n").unwrap();
    let compiled = Command::new("x86_64-w64-mingw32-gcc").current_dir(t.dir.path()).args(["-c", "main.c"]).status();
    assert!(compiled.unwrap().success());
    let args = collect2_args(&t, &["main.o", "-o", "a.exe"]);
    assert!(
        args.iter().any(|arg| arg.ends_with("lto_plugin.so") || arg.ends_with("lto_plugin.dll")),
        "gcc passes its plugin: {args:?}"
    );

    // A plain gcc link, with GCC's plugin and no IR, says nothing.
    let output = link(&t, "bald", &[], &args);
    assert_eq!(String::from_utf8_lossy(&output.stderr), "", "a plain mingw gcc link warns");

    let warning = "plugin ./custom.so is not loaded and its hooks do not run";
    let custom = ["-plugin", "./custom.so", "-plugin-opt=claim-everything"];
    let output = link(&t, "bald", &custom, &args);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains(warning) && stderr.contains("PE/COFF links load no -plugin"), "GNU PE: {stderr}");
    assert_eq!(stderr.lines().count(), 1, "only the custom plugin is reported: {stderr}");

    // ld.lld's MinGW driver loads no plugin either.
    let output = link(&t, "ld.lld", &custom[..2], &args);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains(warning) && stderr.contains("ld.lld mode loads no -plugin"), "ld.lld MinGW: {stderr}");
}
