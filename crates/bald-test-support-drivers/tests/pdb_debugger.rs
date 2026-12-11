#![cfg(any(windows, target_os = "linux"))]

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

use bald_test_support_drivers::output_with_timeout;

const FIRST: &str = include_str!("../../../scripts/fixtures/debug-reader/first.cpp");
const SECOND: &str = include_str!("../../../scripts/fixtures/debug-reader/second.cpp");
const HEADER: &str = include_str!("../../../scripts/fixtures/debug-reader/shared.h");

const GC_FIXTURE: &str = r#"
volatile int gc_unused_data = 99;
extern "C" __declspec(noinline) int gc_unused_function() {
    Shared unused = {gc_unused_data, nullptr};
    return unused.value;
}
"#;

const ICF_FIXTURE: &str = r#"
extern "C" __declspec(noinline) int helper_alias(Shared *input) {
    volatile int answer = input->value + global_value;
    return answer + file_static + (input->next != nullptr);
}
"#;

#[derive(Clone, Copy)]
struct Mode {
    directory: &'static str,
    gc: bool,
    icf: bool,
    type_server: bool,
}

const PLAIN: Mode = Mode { directory: "plain", gc: false, icf: false, type_server: false };
const ICF: Mode = Mode { directory: "icf", gc: false, icf: true, type_server: false };
const GC_ICF: Mode = Mode { directory: "gc-icf", gc: true, icf: true, type_server: false };
#[cfg(windows)]
const TYPE_SERVER: Mode = Mode { directory: "type-server", gc: true, icf: true, type_server: true };

#[derive(Clone, Copy)]
enum Compiler {
    Clang,
    #[cfg(windows)]
    Msvc,
}

#[derive(Clone, Copy)]
struct Case {
    name: &'static str,
    compiler: Compiler,
    optimized: bool,
}

const CLANG_CASES: [Case; 2] = [
    Case { name: "clang_o0", compiler: Compiler::Clang, optimized: false },
    Case { name: "clang_o2", compiler: Compiler::Clang, optimized: true },
];

fn linker() -> PathBuf {
    env::var_os("BALD_TEST_LINKER").map_or_else(
        || {
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../..")
                .join("target/release")
                .join(format!("bald{}", env::consts::EXE_SUFFIX))
        },
        |path| std::path::absolute(path).unwrap(),
    )
}

fn run(command: &mut Command) -> Output {
    let (output, timed_out) = output_with_timeout(command, Duration::from_secs(120));
    assert!(!timed_out, "{command:?} timed out");
    output
}

fn checked(command: &mut Command) -> Output {
    let output = run(command);
    assert!(
        output.status.success(),
        "{command:?}: {}\n{}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

fn sources(work: &Path, mode: Mode) {
    fs::create_dir_all(work).unwrap();
    let mut first = FIRST.to_owned();
    let mut second = SECOND.to_owned();
    if mode.gc {
        first.push_str(GC_FIXTURE);
    }
    if mode.icf {
        first = first
            .replace(
                "extern \"C\" int entry()",
                "extern \"C\" __declspec(noinline) int helper_alias(Shared *);\nextern \"C\" int entry()",
            )
            .replace("return helper(&local);", "return helper(&local) + helper_alias(&local) - 42;");
        second.push_str(ICF_FIXTURE);
    }
    fs::write(work.join("first.cpp"), first).unwrap();
    fs::write(work.join("second.cpp"), second).unwrap();
    fs::write(work.join("shared.h"), HEADER).unwrap();
}

fn compile(work: &Path, mode: Mode, case: Case) {
    match case.compiler {
        Compiler::Clang => {
            assert!(!mode.type_server);
            for source in ["first", "second"] {
                let mut command = Command::new("clang");
                if cfg!(not(windows)) {
                    command.arg("--target=x86_64-pc-windows-msvc");
                }
                command.current_dir(work).args(["-c", if case.optimized { "-O2" } else { "-O0" }]);
                if mode.gc || mode.icf {
                    command.args(["-ffunction-sections", "-fdata-sections"]);
                }
                checked(
                    command
                        .args(["-g", "-gcodeview"])
                        .arg(format!("{source}.cpp"))
                        .arg("-o")
                        .arg(format!("{source}.obj")),
                );
            }
        }
        #[cfg(windows)]
        Compiler::Msvc => {
            let mut command = Command::new("cl.exe");
            command.current_dir(work).args([
                "/nologo",
                "/c",
                if mode.type_server { "/Zi" } else { "/Z7" },
                "/Fdcompiler.pdb",
                if case.optimized { "/O2" } else { "/Od" },
            ]);
            if mode.gc || mode.icf {
                command.args(["/Gy", "/Gw"]);
            }
            checked(command.args(["/GS-", "/Zl", "/GR-", "/EHs-c-", "first.cpp", "second.cpp"]));
        }
    }
}

fn link(work: &Path, mode: Mode, case: Case) {
    let mut command = Command::new(linker());
    command.current_dir(work);
    if mode.gc {
        // lld-link-style GC discards unused unwind roots, unlike GNU KEEP(.pdata*).
        command
            .args(["-flavor", "link", "--no-fork", "/entry:entry", "/subsystem:console", "/nodefaultlib"])
            .arg(if mode.icf { "/opt:ref,icf" } else { "/opt:ref,noicf" })
            .arg("/debug:full")
            .arg(format!("/pdb:{}.pdb", case.name))
            .arg(format!("/out:{}.exe", case.name));
    } else {
        command.arg("--no-fork");
        if mode.icf {
            command.arg("--icf=all");
        }
        command
            .args(["-e", "entry"])
            .arg(format!("--pdb={}.pdb", case.name))
            .arg("-o")
            .arg(format!("{}.exe", case.name));
    }
    checked(command.args(["first.obj", "second.obj"]));
}

fn inspect_pdb(work: &Path, mode: Mode, case: Case) -> String {
    let output = checked(
        Command::new("llvm-pdbutil")
            .current_dir(work)
            .args(["dump", "-summary", "-globals", "-publics", "-section-contribs", "-section-map", "-section-headers"])
            .arg(format!("{}.pdb", case.name)),
    );
    fs::write(work.join("llvm.txt"), &output.stdout).unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    if mode.gc {
        assert!(!text.contains("gc_unused"), "discarded symbols remain in {}", work.join("llvm.txt").display());
    }
    text
}

#[cfg(windows)]
fn cdb() -> PathBuf {
    if let Some(program) = env::var_os("BALD_TEST_CDB") {
        return std::path::absolute(program).unwrap();
    }
    let program_files = env::var_os("ProgramFiles(x86)").expect("Windows SDK installation directory");
    let program = PathBuf::from(program_files).join(r"Windows Kits\10\Debuggers\x64\cdb.exe");
    assert!(program.is_file(), "install the Windows SDK Debugging Tools component or set BALD_TEST_CDB");
    program
}

const CDB_COMMANDS: &str = r#".lines -e
.reload /f @MODULE@.exe
.echo CHECK_FUNCTION
x @MODULE@!helper
x @MODULE@!helper_alias
.echo CHECK_GLOBAL
x @MODULE@!global_value
?? @MODULE@!global_value
bp `@MODULE@!@SOURCE@:6`
g
.echo CHECK_LOCALS
dv /t
?? answer
?? input->value
?? file_static
.echo CHECK_STACK
k
.echo CHECK_TYPE
dt @MODULE@!Shared
q
"#;

fn symbol_row<'a>(log: &'a str, module: &str, symbol: &str, stack: bool) -> Option<&'a str> {
    let name = format!("{module}!{symbol}");
    for line in log.lines() {
        let Some((prefix, after)) = line.split_once(&name) else { continue };
        if after.starts_with(|character: char| character.is_alphanumeric() || character == '_') {
            continue;
        }
        let address = if stack {
            if !prefix.bytes().all(|byte| byte.is_ascii_hexdigit() || matches!(byte, b' ' | b'`')) {
                continue;
            }
            prefix.trim()
        } else {
            prefix.trim_end()
        };
        if !address.is_empty()
            && (stack || address.bytes().all(|byte| byte.is_ascii_hexdigit() || byte == b'`'))
            && (!stack || address.bytes().any(|byte| byte.is_ascii_hexdigit()))
        {
            return Some(address);
        }
    }
    None
}

fn check_cdb(log: &str, module: &str, mode: Mode) -> Result<(), String> {
    for evidence in ["Breakpoint 0 hit", "0n42", "0n41", "Ptr64 Shared", "second.cpp @ 6", "file_static"] {
        if !log.contains(evidence) {
            return Err(format!("CDB output missing {evidence:?}"));
        }
    }
    for symbol in ["helper", "global_value"] {
        if symbol_row(log, module, symbol, false).is_none() {
            return Err(format!("symbol lookup failed for {symbol}"));
        }
    }
    if mode.icf {
        let original = symbol_row(log, module, "helper", false).unwrap();
        let alias =
            symbol_row(log, module, "helper_alias", false).ok_or("folded symbol lookup failed for helper_alias")?;
        if original != alias {
            return Err("identical functions did not fold".to_owned());
        }
    }
    for symbol in ["helper", "entry"] {
        if symbol_row(log, module, symbol, true).is_none() {
            return Err(format!("stack lookup failed for {symbol}"));
        }
    }
    if !log.lines().any(|line| line.trim_end() == "int 0n1") {
        return Err("global value lookup failed".to_owned());
    }
    Ok(())
}

#[cfg(windows)]
fn debugger(work: &Path, mode: Mode, case: Case) {
    let application = work.join(format!("{}.exe", case.name));
    let image = run(&mut Command::new(&application));
    assert_eq!(image.status.code(), Some(42), "{application:?}: expected exit 42");
    let commands = work.join("commands.txt");
    fs::write(
        &commands,
        CDB_COMMANDS
            .replace("@MODULE@", case.name)
            .replace("@SOURCE@", work.join("second.cpp").to_str().unwrap())
            .replace('\n', "\r\n"),
    )
    .unwrap();
    let output =
        run(Command::new(cdb()).current_dir(work).arg("-y").arg(work).arg("-cf").arg(&commands).arg(application));
    let mut transcript = output.stdout;
    transcript.extend_from_slice(&output.stderr);
    let path = work.join("cdb.txt");
    fs::write(&path, &transcript).unwrap();
    check_cdb(&String::from_utf8_lossy(&transcript), case.name, mode)
        .unwrap_or_else(|error| panic!("{}: {error}; inspect {}", case.name, path.display()));
}

#[cfg(windows)]
fn selected_modes() -> Vec<Mode> {
    let selection = env::var("BALD_TEST_PDB_VARIANT").unwrap_or_else(|_| "all".into());
    if selection == "all" {
        return vec![PLAIN, ICF, GC_ICF, TYPE_SERVER];
    }
    let mode = match selection.as_str() {
        "plain" => PLAIN,
        "icf" => ICF,
        "gc" => Mode { directory: "gc", gc: true, ..PLAIN },
        "gc-icf" => GC_ICF,
        "type-server" => Mode { directory: "type-server", type_server: true, ..PLAIN },
        "type-server-icf" => Mode { directory: "type-server-icf", type_server: true, ..ICF },
        "type-server-gc" => Mode { directory: "type-server-gc", type_server: true, gc: true, ..PLAIN },
        "type-server-gc-icf" => TYPE_SERVER,
        value => panic!("unknown BALD_TEST_PDB_VARIANT {value:?}"),
    };
    vec![mode]
}

#[cfg(windows)]
#[test]
#[ignore = "requires native Windows, an initialized MSVC toolchain, and CDB"]
fn windows_pdb_debugger_validation() {
    let retained = env::var_os("BALD_TEST_PDB_DIRECTORY")
        .map(PathBuf::from)
        .map(|path| std::path::absolute(path).unwrap())
        .unwrap_or_else(|| tempfile::Builder::new().prefix("bald-pdb-").tempdir().unwrap().keep());
    for mode in selected_modes() {
        let mut cases = Vec::new();
        if !mode.type_server {
            cases.extend(CLANG_CASES);
        }
        let names = if mode.type_server { ["msvc_zi_od", "msvc_zi_o2"] } else { ["msvc_od", "msvc_o2"] };
        for (name, optimized) in names.into_iter().zip([false, true]) {
            cases.push(Case { name, compiler: Compiler::Msvc, optimized });
        }
        for case in cases {
            let work = retained.join(mode.directory).join(case.name);
            sources(&work, mode);
            compile(&work, mode, case);
            link(&work, mode, case);
            inspect_pdb(&work, mode, case);
            debugger(&work, mode, case);
            println!("{}: image, symbol lookup, source breakpoint, locals, stack, and type checks passed", case.name);
        }
    }
    println!("PDB validation logs in {}", retained.display());
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "requires Clang, the candidate linker, and llvm-pdbutil"]
fn clang_codeview_and_pdb_indexes() {
    let work = tempfile::tempdir().unwrap();
    for mode in [PLAIN, ICF, GC_ICF] {
        for case in CLANG_CASES {
            let work = work.path().join(mode.directory).join(case.name);
            sources(&work, mode);
            compile(&work, mode, case);
            link(&work, mode, case);
            let indexes = inspect_pdb(&work, mode, case);
            for name in ["entry", "helper", "global_value"] {
                assert!(indexes.contains(name), "{}: PDB missing {name}", case.name);
            }
        }
    }
}

#[test]
fn cdb_checks_require_results_and_folded_addresses() {
    let valid = "Breakpoint 0 hit\n0n42 0n41 Ptr64 Shared second.cpp @ 6 file_static\n\
                 00007ff7`927c1000 probe!helper(void)\n\
                 00007ff7`927c1000 probe!helper_alias(void)\n\
                 00007ff7`927c2010 probe!global_value\n\
                 00 00000000`00000000 probe!helper+0x1\n\
                 01 00000000`00000000 probe!entry+0x2\n\
                 int 0n1\n";
    assert_eq!(check_cdb(valid, "probe", ICF), Ok(()));
    let echo = valid.replace("00007ff7`927c2010 probe!global_value", "0:000> x probe!global_value");
    assert!(check_cdb(&echo, "probe", ICF).unwrap_err().contains("lookup failed"));
    let distinct = valid.replace("927c1000 probe!helper_alias", "927c1008 probe!helper_alias");
    assert!(check_cdb(&distinct, "probe", ICF).unwrap_err().contains("did not fold"));
    assert!(CDB_COMMANDS.contains("bp `@MODULE@!@SOURCE@:6`"));
}
