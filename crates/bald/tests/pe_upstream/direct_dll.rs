//! pe-run.exp, pe-run2.exp and pe-run2-def.exp.

use crate::support::{I386, Target, X64, fixtures, setup};
use bald_test_support_pe::pe::{P, output_with_timeout, pe_command, readobj, run};
use std::fs;
use std::path::Path;
use std::time::Duration;

fn alias_file(source: &str, alias: &Path, dir: &Path) -> bool {
    #[cfg(unix)]
    {
        let _ = dir;
        std::os::unix::fs::symlink(source, alias).unwrap();
        true
    }
    #[cfg(windows)]
    {
        if let Err(error) = std::os::windows::fs::symlink_file(dir.join(source), alias) {
            if error.raw_os_error() == Some(1314) {
                eprintln!("skipping: {alias:?}: Windows requires symlink privilege");
                return false;
            }
            panic!("create {alias:?}: {error}");
        }
        true
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (source, alias, dir);
        false
    }
}

fn loader_check(image: &Path, dir: &Path, target: Target) {
    // Running PE32 under Wine requires a working WoW64 installation, which
    // the host's wine --version probe does not establish.
    if target.prefix == "_" && !cfg!(windows) {
        eprintln!("skipping: PE32 loader run on this host");
        return;
    }
    if let Some(mut command) = pe_command(image) {
        let (result, timed_out) = output_with_timeout(command.current_dir(dir), Duration::from_secs(60));
        assert!(!timed_out && result.status.success(), "{image:?}: {result:?}");
        assert!(result.stdout.is_empty(), "{image:?}: {result:?}");
    } else {
        eprintln!("skipping: loader run: no Windows runner");
    }
}

fn direct_dll(t: &P, target: Target, decorated: bool, definition: bool) {
    let (name, provider_file, client_file, symbols) = if decorated {
        ("direct2_dll", "direct2_dll.c", "direct2_client.c", &["lib2foocdecl", "lib2foofastcall", "lib2foostdcall"][..])
    } else {
        ("direct_dll", "direct_dll.c", "direct_client.c", &["dll_func"][..])
    };
    let provider = fs::read_to_string(fixtures(provider_file)).unwrap();
    let client = fs::read_to_string(fixtures(client_file)).unwrap();
    let client = client.replace("extern void abort (void);", "").replace("abort ();", "return 1;");
    // Freestanding entry point. Keep the upstream calling convention wrappers
    // and value checks without requiring a MinGW CRT installation.
    let client = client.replace("main()", "entry(void)").replace("dll_func ();", "if (dll_func () != 10) return 1;");
    let client = t.cc_target(target.triple, "client.c", &client);
    let provider = t.cc_target(target.triple, "provider.c", &provider);
    let entry = format!("{}entry", target.prefix);
    let dll = format!("{name}.dll");
    let sl = format!("{name}.sl");
    let library = t.path(&format!("lib{name}.dll.a"));
    for filename in [&dll, &sl] {
        let mut command = target.link("0", &t.path(filename));
        command.arg("--shared").arg(&provider);
        if decorated {
            command.args(["--enable-stdcall-fixup", "--kill-at"]);
        }
        if definition {
            command.arg(fixtures("direct2_dll.def"));
            if filename == &dll {
                command.arg("--out-implib").arg(&library);
            }
        }
        run(&mut command);
    }

    let check = |input: &str, expected_dll: &str, name: &str| {
        let image = t.path(name);
        let mut command = target.link(&entry, &image);
        command.current_dir(t.dir.path()).args(["-L.", "--enable-auto-import"]).arg(&client);
        if decorated {
            command.arg("--enable-stdcall-fixup");
        }
        run(command.arg(input));
        let dump = readobj(&["--coff-imports"], &image);
        let names: Vec<_> = dump.lines().filter_map(|line| line.trim().strip_prefix("Name: ")).collect();
        let imports: Vec<_> = dump
            .lines()
            .filter_map(|line| line.trim().strip_prefix("Symbol: "))
            .map(|line| line.split_once(" (").unwrap().0)
            .collect();
        assert_eq!(names, [expected_dll], "{input}: {dump}");
        assert_eq!(imports, symbols, "{input}: {dump}");
        loader_check(&image, t.dir.path(), target);
    };

    if definition {
        assert!(library.is_file(), "Bald did not create the named import library");
        check(&format!("-l{name}"), &dll, "library.exe");
    }
    for (index, filename) in [&dll, &sl].into_iter().enumerate() {
        let expected = if definition { &dll } else { filename };
        check(filename, expected, &format!("direct-{index}.exe"));
        let alias = format!("libalias-{index}.dll.a");
        if alias_file(filename, &t.path(&alias), t.dir.path()) {
            check(&alias, expected, &format!("alias-{index}.exe"));
        }
    }
}

#[test]
fn direct_dll_and_sl() {
    for target in [X64, I386] {
        let Some(t) = setup() else { return };
        direct_dll(&t, target, false, false);
    }
}

#[test]
fn direct_dll_and_sl_with_stdcall_fastcall() {
    let Some(t) = setup() else { return };
    direct_dll(&t, I386, true, false);
}

#[test]
fn direct_dll_and_sl_with_def_provider() {
    let Some(t) = setup() else { return };
    direct_dll(&t, I386, true, true);
}
