#![cfg(unix)]
use bald_response::Arguments;
use std::os::unix::process::CommandExt;
use std::process::Command;

#[test]
fn child_dump() {
    if std::env::var_os("BALD_RESPONSE_ENV_CHILD").is_none() {
        return;
    }
    let arguments = Arguments::load().unwrap();
    let actual: Vec<_> = arguments.iter().collect();
    let bytes = actual.iter().flat_map(|arg| arg.bytes().chain([0])).collect();
    let restored = Arguments::from_expanded(arguments.program().map(ToOwned::to_owned), bytes).unwrap();
    assert_eq!(restored.iter().collect::<Vec<_>>(), actual, "handoff must not reinject LINK");
    println!("EXPANDED={actual:?}");
}

#[test]
fn environment_and_nested_responses_preserve_literal_argv_order() {
    let dir = std::env::temp_dir().join(format!("bald-env-rsp-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let inner = dir.join("inner space.rsp");
    let outer = dir.join("outer space.rsp");
    std::fs::write(&inner, "\"literal value\" \"\" \"apostrophe's\"").unwrap();
    std::fs::write(&outer, format!("\"@{}\" /stack:0x100000", inner.display())).unwrap();
    let output = Command::new(std::env::current_exe().unwrap())
        .arg0("lld-link")
        .args(["--exact", "child_dump", "--nocapture"])
        .env("BALD_RESPONSE_ENV_CHILD", "1")
        .env("LINK", format!("/out:\"early name.dll\" \"@{}\"", outer.display()))
        .env("_LINK_", "/out:\"late name.dll\" /stack:0x300000")
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    // link.exe's order: LINK, the command line, then _LINK_ (LLD #220973).
    let expected = [
        "/out:early name.dll",
        "literal value",
        "",
        "apostrophe's",
        "/stack:0x100000",
        "--exact",
        "child_dump",
        "--nocapture",
        "/out:late name.dll",
        "/stack:0x300000",
    ];
    assert!(String::from_utf8_lossy(&output.stdout).contains(&format!("EXPANDED={expected:?}")));
}

/// lld-link ignores `/lib` after its first argument (LLD 23 warns). The
/// automatic driver used to read the directory `/lib` or the library `ib`.
#[test]
fn a_librarian_switch_in_the_environment_does_not_reach_the_automatic_driver() {
    for (program, switch, kept) in [
        ("bald", "/lib", false),
        ("bald", "/LIB", false),
        ("bald", "-lib", false),
        ("lld-link", "/lib", true), // its parser warns
    ] {
        for variable in ["LINK", "_LINK_"] {
            let output = Command::new(std::env::current_exe().unwrap())
                .arg0(program)
                .args(["--exact", "child_dump", "--nocapture", "/out:x.exe"])
                .env("BALD_RESPONSE_ENV_CHILD", "1")
                .env_remove("LINK")
                .env_remove("_LINK_")
                .env(variable, format!("/nologo {switch}"))
                .output()
                .unwrap();
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
            let stdout = String::from_utf8_lossy(&output.stdout);
            assert!(stdout.contains("\"/nologo\""), "{stdout}");
            assert_eq!(stdout.contains(&format!("{switch:?}")), kept, "{program} {variable}={switch}: {stdout}");
        }
    }
}

/// A response file's text, and its word under POSIX and Windows quoting.
/// Each holds backslashes that the two quotings read differently.
#[derive(Clone, Copy, PartialEq)]
enum File {
    /// No colon: the first file read can pick POSIX without probing.
    Plain,
    /// A colon that selects nothing: the first file read probes Windows
    /// quoting and falls back to POSIX.
    Colon,
    /// lld-link's output option, which selects MSVC.
    Msvc,
}

impl File {
    fn text(self) -> &'static str {
        match self {
            File::Plain => r"p\\q",
            File::Colon => r"c:\\d",
            File::Msvc => r#""/out:x\\y""#,
        }
    }

    fn word(self, windows: bool) -> &'static str {
        match (self, windows) {
            (File::Plain, false) => r"p\q",
            (File::Plain, true) => r"p\\q",
            (File::Colon, false) => r"c:\d",
            (File::Colon, true) => r"c:\\d",
            (File::Msvc, false) => r"/out:x\y",
            (File::Msvc, true) => r"/out:x\\y",
        }
    }
}

/// Every arrangement of up to three response files, directly on the command
/// line or named by an outer file, with and without LINK defaults: an
/// automatic link reads all of them with Windows quoting exactly when one
/// selects MSVC, as lld-link does, whatever their order.
#[test]
fn automatic_response_files_share_the_quoting_their_command_selects() {
    use File::{Colon, Msvc, Plain};
    let dir = std::env::temp_dir().join(format!("bald-auto-rsp-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut sequences: Vec<Vec<File>> = Vec::new();
    for first in [Plain, Colon, Msvc] {
        for second in [Plain, Colon, Msvc] {
            sequences.push(vec![first, second]);
            for third in [Plain, Colon, Msvc] {
                sequences.push(vec![first, second, third]);
            }
        }
    }
    sequences.retain(|files| files.iter().filter(|&&file| file == Msvc).count() <= 1);
    let mut failures = Vec::new();
    let mut cases = 0;
    for files in &sequences {
        let paths: Vec<_> = (files.iter().enumerate())
            .map(|(i, file)| {
                let path = dir.join(format!("{i}.rsp"));
                std::fs::write(&path, file.text()).unwrap();
                format!("@{}", path.display())
            })
            .collect();
        // Every file on the command line; all of them inside one outer file;
        // and the first on the command line with the rest in an outer file.
        let outer = dir.join("outer.rsp");
        let nested = format!("@{}", outer.display());
        let shapes: [(Vec<String>, &[String]); 3] =
            [(paths.clone(), &[]), (vec![nested.clone()], &paths), (vec![paths[0].clone(), nested], &paths[1..])];
        for (command, inside) in shapes {
            std::fs::write(&outer, inside.join(" ")).unwrap();
            for defaults in [false, true] {
                cases += 1;
                let mut child = Command::new(std::env::current_exe().unwrap());
                child.arg0("bald").args(["--exact", "child_dump", "--nocapture"]).args(&command);
                child.env("BALD_RESPONSE_ENV_CHILD", "1").env_remove("_LINK_");
                if defaults {
                    child.env("LINK", "/nologo");
                } else {
                    child.env_remove("LINK");
                }
                let output = child.output().unwrap();
                assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
                let windows = files.contains(&Msvc);
                let mut expected = Vec::new();
                if windows && defaults {
                    expected.push("/nologo");
                }
                expected.extend(["--exact", "child_dump", "--nocapture"]);
                expected.extend(files.iter().map(|file| file.word(windows)));
                let stdout = String::from_utf8_lossy(&output.stdout);
                if !stdout.contains(&format!("EXPANDED={expected:?}")) {
                    failures.push(format!("{command:?} ({inside:?}, LINK {defaults}): {stdout}"));
                }
            }
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(cases == 168, "{cases}");
    assert!(failures.is_empty(), "{} of {cases} cases:\n{}", failures.len(), failures.join("\n"));
}

/// A non-UTF-8 response file turns the native transport on mid-expansion.
/// Words still waiting, on argv and in an enclosing response file, were read
/// as plain text: a transport-looking one stays a literal, not a native file.
#[test]
fn native_response_escapes_every_pending_word() {
    let dir = std::env::temp_dir().join(format!("bald-native-rsp-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (native, outer) = (dir.join("native.rsp"), dir.join("outer.rsp"));
    std::fs::write(&native, b"-o o\xff1\n").unwrap();
    std::fs::write(&outer, format!("@{} --bald-internal-native-file=79 r", native.display())).unwrap();
    let literal = |word: &str| format!("--bald-internal-literal-file=--bald-internal-native-file={word}");
    let cases = [
        (
            format!("@{}", native.display()),
            vec!["--bald-internal-native-file=78", "z"],
            vec![literal("78"), "z".into()],
        ),
        (
            format!("@{}", outer.display()),
            vec!["--bald-internal-native-file=78"],
            vec![literal("79"), "r".into(), literal("78")],
        ),
    ];
    for (response, after, pending) in cases {
        let output = Command::new(std::env::current_exe().unwrap())
            .arg0("ld.lld")
            .args(["--exact", "child_dump", "--nocapture", "--", &response])
            .args(after)
            .env("BALD_RESPONSE_ENV_CHILD", "1")
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let mut expected = ["--bald-internal-native-argv", "--exact", "child_dump", "--nocapture", "--", "-o"]
            .map(String::from)
            .to_vec();
        expected.push("--bald-internal-native-file=6fff31".into());
        expected.extend(pending);
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(stdout.contains(&format!("EXPANDED={expected:?}")), "{stdout}");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}
