#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

#[expect(dead_code, reason = "this suite links shared objects instead of static executables")]
mod common;

use bald_validate::{Error, Options, validate_library};
use bald_validate_dynsym::{HashStyle, Request};
use bald_validate_elf::parse_pie;
use common::{assemble, run};
use std::fs;
use std::process::Command;

#[test]
fn lookup_and_code_must_agree_with_the_same_input() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = assemble(
        dir,
        "exports.o",
        r#"
        .text
        .globl one
        .type one,@function
        one: mov $1,%eax
        ret
        .size one,.-one
        .symver one, value@V1,remove
        .globl two
        .type two,@function
        two: mov $2,%eax
        ret
        .size two,.-two
        .symver two, value@@V2,remove
        .section .note.GNU-stack,"",@progbits
    "#,
    );
    let versions = b"V1 {}; V2 {};";
    fs::write(dir.join("versions"), versions).unwrap();
    let bald = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER");
    let mut ld = if let Some(ref path) = bald {
        let mut command = Command::new(fs::canonicalize(path).unwrap());
        command.args(["--no-fork", "--no-incremental", "--threads=1"]);
        command
    } else {
        Command::new("ld.bfd")
    };
    run(
        dir,
        ld.args([
            "-shared",
            "--build-id=none",
            "--hash-style=both",
            "--version-script=versions",
            "-soname",
            "libvalue.so",
            "-o",
            "out",
            "exports.o",
        ]),
    );
    let image = fs::read(dir.join("out")).unwrap();
    let request = Request {
        soname: b"libvalue.so",
        hashes: HashStyle::Both,
        version_script: Some(versions),
        version_symbols: bald.is_none(),
    };
    let inputs = [source.as_slice()];
    let (coverage, lib) = validate_library(&Options::default(), &inputs, &image, request).unwrap();
    assert_eq!(coverage.bytes, 12);
    let current = lib.lookup(b"value", None).unwrap();
    assert_eq!(current.version, Some(b"V2".as_slice()));
    assert_ne!(current.symbol.value, lib.lookup(b"value", Some(b"V1")).unwrap().symbol.value);
    let elf = parse_pie(&image).unwrap();
    let text = elf.sections[current.symbol.section];
    let mut wrong = image.clone();
    wrong[(text.offset + current.symbol.value - text.addr) as usize + 1] = 1;
    assert!(
        matches!(validate_library(&Options::default(),&inputs,&wrong,request),Err(Error::Contradiction(s)) if s.contains("changed contribution"))
    );
    let mut bad_entry = image.clone();
    bad_entry[24..32].copy_from_slice(&current.symbol.value.to_le_bytes());
    assert!(matches!(
        validate_library(&Options::default(), &inputs, &bad_entry, request),
        Err(Error::Contradiction(_))
    ));
}

#[test]
fn shared_archive_origins_have_no_implicit_entry() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = ".text\n.globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n";
    let source = ".text\n.globl api\n.type api,@function\napi: mov $1,%eax\nret\n.size api,.-api\n.data\n.globl datum\n.type datum,@object\ndatum: .long 3\n.size datum,4\n.section .note.GNU-stack,\"\",@progbits\n";
    let caller = ".text\n.globl call_api\n.type call_api,@function\ncall_api: mov datum@GOTPCREL(%rip),%rax\njmp api@PLT\n.size call_api,.-call_api\n.section .note.GNU-stack,\"\",@progbits\n";
    assemble(dir, "caller.o", caller);
    assemble(dir, "start.o", entry);
    run(dir, Command::new("ar").args(["rcs", "lazy.a", "start.o"]));
    for (archive, flags, thin, lazy) in [
        ("lib.a", "rcs", false, false),
        ("thin.a", "rcsT", true, false),
        ("lib.a", "rcs", false, true),
        ("thin.a", "rcsT", true, true),
    ] {
        assemble(dir, "api.o", source);
        run(dir, Command::new("ar").args([flags, archive, "api.o"]));
        let args = [
            "--no-fork",
            "--no-incremental",
            "-shared",
            "--hash-style=both",
            "-soname",
            "libapi.so",
            "--build-id=none",
            "-o",
            "out",
            "lazy.a",
            if lazy { "caller.o" } else { "--whole-archive" },
            archive,
            "--no-whole-archive",
        ];
        let ld = dir.join("ld.bfd");
        if !ld.exists() {
            std::os::unix::fs::symlink(fs::canonicalize(&linker).unwrap(), &ld).unwrap();
        }
        run(dir, Command::new(&ld).args(args));
        let report = |code| {
            let result = Command::new(env!("CARGO_BIN_EXE_bald-validate"))
                .current_dir(dir)
                .args(["--json", "--invocation", "ld.bfd"])
                .args(args)
                .output()
                .unwrap();
            assert_eq!(result.status.code(), Some(code), "{result:?}");
            let verdict: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
            let origins = verdict["profile"]["origins"].as_array().unwrap();
            assert_eq!(origins.len(), 1 + usize::from(lazy));
            let member = origins.last().unwrap();
            assert_eq!(member["operand"], origins.len());
            assert_eq!(member["archive_member"]["name"], "api.o");
            assert_eq!(member["archive_member"]["thin"], thin);
            assert!(verdict["malformed_input"].is_null());
            verdict
        };
        assert_eq!(report(0)["status"], "verified");
        if lazy {
            let mut image = fs::read(dir.join("out")).unwrap();
            let elf = parse_pie(&image).unwrap();
            let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
            let call = elf.symbols.iter().find(|s| s.name == b"call_api").unwrap();
            let offset = (text.offset + call.value - text.addr) as usize;
            for field in [offset + 3, offset + 8] {
                image[field] ^= 1;
                fs::write(dir.join("out"), &image).unwrap();
                assert_eq!(report(1)["status"], "contradiction");
                image[field] ^= 1;
            }
            fs::write(dir.join("out"), image).unwrap();
        }
        assemble(dir, "api.o", &source.replace("$1", "$2"));
        if !thin {
            run(dir, Command::new("ar").args([flags, archive, "api.o"]));
        }
        assert_eq!(report(1)["status"], "contradiction");
    }
}

use bald_validate::{Coverage, validate_invocation};
use bald_validate_invocation::{Invocation, capture};
use std::os::unix::process::CommandExt;
use std::path::Path;

fn linked(dir: &Path, driver: &str, arguments: &[&str]) -> (Invocation, Vec<u8>, Coverage) {
    let mut args = vec![driver, "--no-fork", "--no-incremental", "--build-id=none", "-o", "libapi.so"];
    if !arguments.contains(&"-pie") && !arguments.contains(&"-no-pie") {
        args.extend(["-shared", "--hash-style=both", "-soname", "libapi.so"]);
    }
    args.extend(arguments);
    let linker = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap();
    run(dir, Command::new(fs::canonicalize(linker).unwrap()).arg0(driver).args(&args[1..]));
    let cmd = capture(dir, &args.iter().map(Into::into).collect::<Vec<_>>()).unwrap();
    let data = fs::read(dir.join("libapi.so")).unwrap();
    let coverage = validate_invocation(&cmd, &data).unwrap_or_else(|e| panic!("{args:?}: {e}"));
    (cmd, data, coverage)
}

fn corrupt(cmd: &Invocation, data: &[u8], section: &[u8], offset: usize) {
    let elf = parse_pie(data).or_else(|_| bald_validate_elf::parse(data)).unwrap();
    let s = elf.sections.iter().find(|s| s.name == section).unwrap();
    assert!(offset < s.data.len());
    let mut bad = data.to_owned();
    bad[s.offset as usize + offset] ^= 1;
    let e = validate_invocation(cmd, &bad).unwrap_err();
    assert!(matches!(e, Error::Contradiction(_)), "{section:?}: {e}");
}

fn compile(dir: &Path, name: &str, source: &str, debug: bool) {
    fs::write(dir.join(name), source).unwrap();
    let cc = if name.ends_with(".cpp") { "g++" } else { "gcc" };
    let mut cmd = Command::new(cc);
    if debug {
        cmd.arg("-g");
    }
    run(dir, cmd.args(["-O2", "-fPIC", "-ffunction-sections", "-c", name]));
}

#[test]
fn standalone_gc_folding_debug_and_unwind() {
    if std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_none() {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    compile(
        dir,
        "lib.c",
        r#"
        #define H __attribute__((visibility("hidden"),noinline))
        H int live(int x){return x*13;}
        H int dead(int x){return x*31;}
        H int same(int x){return x*13;}
        int api(int x){return live(x);}
    "#,
        true,
    );
    compile(dir, "entry.c", "void _start(void){}", false);
    for driver in ["ld.bfd", "ld.lld"] {
        let (gc, data, c) = linked(dir, driver, &["--gc-sections", "--eh-frame-hdr", "lib.o"]);
        assert_eq!((c.sections, c.frames), (2, 2));
        assert!(c.excluded_debug.sections > 0 && c.excluded_debug.fields > 0);
        corrupt(&gc, &data, b".text", 0);
        corrupt(&gc, &data, b".eh_frame_hdr", 12);
        let (full, uncollected, all) = linked(dir, driver, &["--eh-frame-hdr", "lib.o"]);
        assert_eq!(all.sections, 4);
        assert!(validate_invocation(&gc, &uncollected).is_err());
        assert!(validate_invocation(&full, &data).is_err());
        let (fold, folded, c) = linked(dir, driver, &["--icf=all", "lib.o"]);
        assert_eq!((c.folded, c.frames), (1, 3));
        corrupt(&fold, &folded, b".text", 0);
        let (safe, _, c) = linked(dir, driver, &["--icf=safe", "lib.o"]);
        assert_eq!(c.folded, 0);
        assert!(validate_invocation(&safe, &folded).is_err());
        let (strip, stripped, c) = linked(dir, driver, &["--strip-all", "lib.o"]);
        assert_eq!(c.excluded_debug, all.excluded_debug);
        corrupt(&strip, &stripped, b".text", 0);
        let (pie, data, c) = linked(dir, driver, &["-pie", "--eh-frame-hdr", "entry.o"]);
        assert_eq!(c.frames, 1);
        corrupt(&pie, &data, b".eh_frame_hdr", 16);
    }
}

#[test]
fn cpp_shared_comdat_strings_and_sorted_constructors() {
    if std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_none() {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for (name, priority) in [("first", 211), ("second", 111)] {
        compile(
            dir,
            &format!("{name}.cpp"),
            &format!(
                r#"
            __attribute__((noinline,visibility("hidden"))) inline int hidden(int x) {{
                asm volatile ("" : "+r"(x)); return x+5;
            }}
            extern "C" int {name}(){{ return hidden(17); }}
            extern "C" const char *{name}_message(){{return "hello";}}
            static volatile int acc;
            __attribute__((constructor({priority}))) static void init(){{acc+={priority};}}
        "#
            ),
            false,
        );
    }
    for driver in ["ld.bfd", "ld.lld"] {
        let (cmd, data, c) = linked(dir, driver, &["--gc-sections", "--eh-frame-hdr", "first.o", "second.o"]);
        assert_eq!(c.dynamic_fields, 2);
        let elf = parse_pie(&data).unwrap();
        let hidden = elf.symbols.iter().find(|sym| sym.name == b"_Z6hiddeni").unwrap();
        corrupt(&cmd, &data, b".text", (hidden.value - elf.sections[hidden.section].addr) as usize);
        corrupt(&cmd, &data, b".rodata", 0);
        corrupt(&cmd, &data, b".rela.dyn", 16);
        // Swap both the initial words and the corresponding loader
        // addends. They agree with each other but violate priority order.
        let mut wrong = data.clone();
        for (name, offset, stride) in [(b".init_array".as_slice(), 0, 8), (b".rela.dyn", 16, 24)] {
            let at = elf.sections.iter().find(|s| s.name == name).unwrap().offset as usize + offset;
            for i in at..at + 8 {
                wrong.swap(i, i + stride);
            }
        }
        assert!(matches!(validate_invocation(&cmd, &wrong), Err(Error::Contradiction(_))));
    }
}

#[test]
fn versioned_preemption_and_symbolic_flags_follow_actual_calls() {
    if std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_none() {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    compile(
        dir,
        "definitions.c",
        r#"
        __attribute__((visibility("hidden"))) int priv(void){return 7;}
        __attribute__((weak)) int foo(void){return 5;}
        int data=7;
    "#,
        false,
    );
    compile(dir, "users.c", "extern int data,priv(void),foo(void);int bar(void){return priv()+foo()+data;}", false);
    fs::write(dir.join("map"), "V1 { global: data; foo; bar; };").unwrap();
    fs::write(
        dir.join("main.c"),
        "int data=30; int foo(void){return 20;} extern int bar(void); int main(void){return bar();}",
    )
    .unwrap();
    for driver in ["ld.bfd", "ld.lld"] {
        for (option, writes, answer) in
            [("--version-script=map", 2, 57), ("-Bsymbolic-functions", 1, 42), ("-Bsymbolic", 0, 19)]
        {
            let (cmd, data, c) = linked(dir, driver, &[option, "definitions.o", "users.o"]);
            assert_eq!(c.dynamic_fields, writes);
            if writes == 2 {
                corrupt(&cmd, &data, b".gnu.version", 2);
                corrupt(&cmd, &data, b".rela.plt", 12);
            }
            if writes > 0 {
                corrupt(&cmd, &data, b".rela.dyn", 12);
            }
            run(dir, Command::new("gcc").args(["-rdynamic", "main.c", "./libapi.so", "-o", "app"]));
            let status = Command::new(dir.join("app")).env_clear().env("LD_LIBRARY_PATH", dir).status().unwrap();
            assert_eq!(status.code(), Some(answer));
        }
    }
}

#[test]
fn pie_absolute_constants_keep_their_value_without_a_loader_write() {
    if std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_none() {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    assemble(
        dir,
        "abs.o",
        ".text\n.globl _start\n_start: mov $abs,%eax\nret\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    assemble(dir, "def.o", ".globl abs\n.set abs,0x12345678\n.section .note.GNU-stack,\"\",@progbits\n");
    assemble(dir, "overflow.o", ".globl abs\n.set abs,0x100000000\n.section .note.GNU-stack,\"\",@progbits\n");
    for driver in ["ld.bfd", "ld.lld"] {
        let (cmd, data, coverage) = linked(dir, driver, &["-pie", "abs.o", "def.o"]);
        assert_eq!(coverage.dynamic_fields, 0);
        corrupt(&cmd, &data, b".text", 1);
        let linker = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap();
        let result = Command::new(fs::canonicalize(linker).unwrap())
            .arg0(driver)
            .current_dir(dir)
            .args(["--no-fork", "--no-incremental", "-pie", "-o", "overflow", "abs.o", "overflow.o"])
            .output()
            .unwrap();
        assert!(!result.status.success() && String::from_utf8_lossy(&result.stderr).contains("out of range"));
    }
}

#[test]
fn weak_data_policy_controls_symbolic_writes_and_local_zero() {
    if std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_none() {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    assemble(
        dir,
        "weak.o",
        ".weak foo\n.text\n.globl _start\n_start: ret\n.data\n.quad foo\n.quad _start\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    for driver in ["ld.bfd", "ld.lld"] {
        for mode in ["-pie", "-no-pie"] {
            for policy in ["dynamic-undefined-weak", "nodynamic-undefined-weak"] {
                let (cmd, data, coverage) = linked(dir, driver, &[mode, "-z", policy, "--hash-style=both", "weak.o"]);
                let symbolic = mode == "-pie" && driver == "ld.lld" && policy == "dynamic-undefined-weak";
                assert_eq!(coverage.dynamic_fields, usize::from(mode == "-pie") + usize::from(symbolic));
                corrupt(&cmd, &data, b".data", 0);
                if symbolic {
                    for (section, offset) in [
                        (b".dynsym".as_slice(), 28),
                        (b".dynstr", 1),
                        (b".gnu.hash", 16),
                        (b".hash", 12),
                        (b".rela.dyn", 24),
                        (b".rela.dyn", 36),
                        (b".rela.dyn", 40),
                    ] {
                        corrupt(&cmd, &data, section, offset);
                    }
                }
            }
        }
    }
}

#[test]
fn pic_address_of_an_undefined_weak_cannot_bind_to_zero() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for visibility in [".hidden foo", ""] {
        for (field, kind) in [("lea foo(%rip),%rax", "R_X86_64_PC32"), (".quad foo@GOTOFF", "R_X86_64_GOTOFF64")] {
            assemble(
                dir,
                "weak.o",
                &format!(
                    ".text\n.weak foo\n{visibility}\n.globl _start\n_start: {field}\nret\n.section .note.GNU-stack,\"\",@progbits\n"
                ),
            );
            for driver in ["ld.bfd", "ld.lld"] {
                for mode in ["-pie", "-shared"] {
                    let result = Command::new(fs::canonicalize(&linker).unwrap())
                        .current_dir(dir)
                        .arg0(driver)
                        .args([
                            "--no-fork",
                            "--no-incremental",
                            mode,
                            "-z",
                            "nodynamic-undefined-weak",
                            "-o",
                            "out",
                            "weak.o",
                        ])
                        .output()
                        .unwrap();
                    let stderr = String::from_utf8_lossy(&result.stderr);
                    assert!(!result.status.success() && !dir.join("out").exists());
                    assert!(stderr.contains(kind) && stderr.contains("undefined weak"), "{stderr}");
                }
            }
        }
    }
}

#[test]
fn shared_unqualified_call_uses_the_default_alias_in_both_drivers() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let aliases = r#"
        .globl current
        .type current,@function
        current: mov $2,%eax
        ret
        .size current,.-current
        .symver current,value@@V2,remove
        .globl old
        .type old,@function
        old: mov $1,%eax
        ret
        .size old,.-old
        .symver old,value@V1,remove
        .section .note.GNU-stack,"",@progbits
    "#;
    assemble(dir, "aliases.o", aliases);
    assemble(
        dir,
        "caller.o",
        ".globl caller\n.type caller,@function\ncaller: jmp value@PLT\n.size caller,.-caller\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    assemble(
        dir,
        "overflow.o",
        ".globl _start\n_start: mov $value+0x100000000,%eax\nret\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    fs::write(dir.join("map"), "V1 {}; V2 {};").unwrap();
    for driver in ["ld.bfd", "ld.lld"] {
        let (cmd, data, _) = linked(dir, driver, &["--version-script=map", "aliases.o", "caller.o"]);
        let exports = bald_validate_provider::read(&data).unwrap();
        let compat = exports.lookup(b"value", Some(b"V1")).unwrap();
        let image = parse_pie(&data).unwrap();
        let slot = image.sections.iter().find(|s| s.name == b".rela.plt").unwrap();
        let at = slot.offset as usize + 12;
        let mut wrong = data.clone();
        wrong[at..at + 4].copy_from_slice(&(compat.row as u32).to_le_bytes());
        assert!(matches!(validate_invocation(&cmd, &wrong), Err(Error::Contradiction(_))));
        let result = Command::new(fs::canonicalize(&linker).unwrap())
            .arg0(driver)
            .current_dir(dir)
            .args(["--no-fork", "--no-incremental", "-no-pie", "-o", "overflow", "overflow.o", "libapi.so"])
            .output()
            .unwrap();
        assert!(!result.status.success() && String::from_utf8_lossy(&result.stderr).contains("out of range"));
    }
}

#[test]
fn safe_icf_keeps_exported_addresses_distinct_even_with_empty_addrsig() {
    if std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_none()
        || Command::new("clang").arg("--version").output().is_err()
    {
        eprintln!("skipping: needs clang and $BALD_INTERNAL_TEST_GC_LINKER");
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("twins.c"), "int f(void){return 4;} int g(void){return 4;}").unwrap();
    run(dir, Command::new("clang").args(["-O2", "-faddrsig", "-ffunction-sections", "-fPIC", "-c", "twins.c"]));
    for driver in ["ld.bfd", "ld.lld"] {
        let (safe, _, c) = linked(dir, driver, &["--icf=safe", "twins.o"]);
        assert_eq!(c.folded, 0);
        let (_, folded, c) = linked(dir, driver, &["--icf=all", "twins.o"]);
        assert_eq!(c.folded, 1);
        assert!(matches!(validate_invocation(&safe, &folded), Err(Error::Contradiction(_))));
    }
}

#[test]
fn shared_property_note_and_split_plt_are_checked_with_unwind_info() {
    if std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").is_none() {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("provider.c"), "int foo(void){return 5;} int data=7;").unwrap();
    fs::write(
        dir.join("user.c"),
        "extern int data,foo(void); int bar(void){return foo()+data;} const char *message(void){return \"hello\";}",
    )
    .unwrap();
    // Cover Ubuntu's default and a plain build on either compiler host.
    for protection in ["-fcf-protection=none", "-fcf-protection=full"] {
        run(dir, Command::new("gcc").args(["-O2", "-fPIC", protection, "-c", "provider.c", "user.c"]));
        for driver in ["ld.bfd", "ld.lld"] {
            let (cmd, data, _) = linked(dir, driver, &["--eh-frame-hdr", "provider.o", "user.o"]);
            let elf = parse_pie(&data).unwrap();
            let protected = protection == "-fcf-protection=full";
            for name in [b".note.gnu.property".as_slice(), b".plt.sec"] {
                assert_eq!(elf.sections.iter().any(|s| s.name == name), protected);
                if protected {
                    corrupt(&cmd, &data, name, 0);
                }
            }
            corrupt(&cmd, &data, b".plt", 16);
            corrupt(&cmd, &data, b".eh_frame_hdr", 12);
        }
    }
}
