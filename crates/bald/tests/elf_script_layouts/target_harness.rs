#![cfg(target_os = "linux")]
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_tools;
use bald_test_support_drivers::scratch_dir;
use std::path::{Path, PathBuf};
use std::process::Command;

pub(crate) struct Target {
    pub(crate) cc: &'static str,
    pub(crate) gnu_ld: &'static str,
    pub(crate) runner: &'static [&'static str],
}

pub(crate) const X86_64: Target = Target { cc: "gcc", gnu_ld: "/opt/bald-test/binutils-2.44/bin/ld", runner: &[] };
pub(crate) const TARGETS: [Target; 3] = [
    X86_64,
    Target {
        cc: "aarch64-linux-gnu-gcc",
        gnu_ld: "/opt/bald-test/binutils-2.44-aarch64-linux-gnu/bin/aarch64-linux-gnu-ld",
        runner: &["qemu-aarch64-static", "-L", "/usr/aarch64-linux-gnu"],
    },
    Target {
        cc: "riscv64-linux-gnu-gcc",
        gnu_ld: "/opt/bald-test/binutils-2.44-riscv64-linux-gnu/bin/riscv64-linux-gnu-ld",
        runner: &["qemu-riscv64-static", "-L", "/usr/riscv64-linux-gnu"],
    },
];

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Personality {
    Gnu,
    Lld,
}

fn available(target: &Target) -> bool {
    elf_tools::available(target.cc) && target.runner.first().is_none_or(|runner| elf_tools::available(runner))
}

/// A directory holding an `ld` (GNU) or `ld.lld` symlink, for `cc -B<dir>/`.
fn linker_dir(root: &Path, name: &str, personality: Personality, program: &Path) -> PathBuf {
    let dir = root.join(name);
    std::fs::create_dir_all(&dir).unwrap();
    let link = if personality == Personality::Gnu { "ld" } else { "ld.lld" };
    bald_test_support_lld::stage_elf_linker(program, dir.join(link)).unwrap();
    dir
}

/// Links with `cc -B<ld_dir>/`; `Err` holds the link error.
fn link(
    dir: &Path,
    target: &Target,
    personality: Personality,
    ld_dir: &Path,
    args: &[&str],
    image: &str,
) -> Result<PathBuf, String> {
    let mut command = Command::new(target.cc);
    command.current_dir(dir).arg(format!("-B{}/", ld_dir.display()));
    if personality == Personality::Lld {
        command.arg("-fuse-ld=lld");
    }
    let output = command.args(args).args(["-o", image]).env("BALD_CACHE", "0").output().expect("spawn compiler driver");
    if output.status.success() {
        Ok(dir.join(image))
    } else {
        Err(String::from_utf8_lossy(&output.stderr).trim().to_owned())
    }
}

fn program(target: &Target, image: &Path) -> Command {
    match target.runner.split_first() {
        Some((program, rest)) => {
            let mut command = Command::new(program);
            command.args(rest).arg(image);
            command
        }
        None => Command::new(image),
    }
}

pub(crate) fn run(target: &Target, image: &Path) -> String {
    let run = program(target, image).output().expect("run program");
    format!("rc={:?} {}", run.status.code(), String::from_utf8_lossy(&run.stdout).trim())
}

fn with_targets(targets: &[Target], files: &[(&str, &str)], mut check: impl FnMut(&Target, &Path)) {
    let mut ran = false;
    for target in targets {
        if !available(target) {
            eprintln!("skipping: {}: toolchain or qemu missing", target.cc);
            continue;
        }
        ran = true;
        let dir = &scratch_dir();
        for (name, text) in files {
            std::fs::write(dir.join(name), text).unwrap();
        }
        check(target, dir);
    }
    if !ran {
        eprintln!("skipping: no toolchain");
    }
}

pub(crate) fn each_target(
    targets: &[Target],
    personality: Personality,
    files: &[(&str, &str)],
    args: &[&str],
    mut check: impl FnMut(&Target, Option<Result<PathBuf, String>>, Result<PathBuf, String>),
) {
    with_targets(targets, files, |target, dir| {
        let reference = match personality {
            Personality::Gnu => Path::new(target.gnu_ld).exists().then(|| PathBuf::from(target.gnu_ld)),
            Personality::Lld => Some(bald_test_support_lld::reference_lld_path(bald_test_support_lld::Flavor::LdLld)),
        };
        let reference = reference.map(|program| {
            let ld_dir = linker_dir(dir, "reference", personality, &program);
            link(dir, target, personality, &ld_dir, args, "reference.out")
        });
        let bald = linker_dir(dir, "bald", personality, &bald_bfd_executable());
        check(target, reference, link(dir, target, personality, &bald, args, "bald.out"));
    });
}

/// GNU scripts checked in the fixture directory, including trailing stdout newlines.
pub(crate) fn check_gnu_output(files: &[(&str, &str)], args: &[&str], expected: &str, action: &str) {
    let mut failures = Vec::new();
    with_targets(&TARGETS, files, |target, dir| {
        let cc = target.cc;
        let link_and_run = |ld_dir: &Path, image: &str| {
            link(dir, target, Personality::Gnu, ld_dir, args, image).map(|path| {
                let run = program(target, &path).current_dir(dir).output().expect("run program");
                format!("rc={:?} {}", run.status.code(), String::from_utf8_lossy(&run.stdout))
            })
        };
        let bald = linker_dir(dir, "bald", Personality::Gnu, &bald_bfd_executable());
        let gnu = Path::new(target.gnu_ld);
        let reference = gnu.exists().then(|| link_and_run(&linker_dir(dir, "gnu", Personality::Gnu, gnu), "gnu.out"));
        let bald = link_and_run(&bald, "bald.out");
        if let Some(reference) = reference {
            assert_eq!(reference.as_deref(), Ok(expected), "{cc}: GNU ld 2.44");
        }
        if bald.as_deref() != Ok(expected) {
            failures.push(format!("{cc}: GNU ld 2.44 {action}; bald: {bald:?}"));
        }
    });
    assert!(failures.is_empty(), "{failures:#?}");
}

/// Link and run on each available target. Check the reference first when installed.
pub(crate) fn check_output(
    targets: &[Target],
    personality: Personality,
    files: &[(&str, &str)],
    args: &[&str],
    stdout: &str,
) {
    let (name, links) = match personality {
        Personality::Gnu => ("GNU ld 2.44", "GNU ld 2.44 links"),
        Personality::Lld => ("LLD 23", "LLD 23 links"),
    };
    let expected = format!("rc=Some(0) {stdout}");
    let mut failures = Vec::new();
    each_target(targets, personality, files, args, |target, reference, bald| {
        if let Some(reference) = reference {
            assert_eq!(run(target, &reference.expect(links)), expected, "{}: {name}", target.cc);
        }
        let bald = bald.map(|image| run(target, &image));
        if bald.as_deref() != Ok(expected.as_str()) {
            failures.push(format!("{}: {name} prints {stdout}; bald: {bald:?}", target.cc));
        }
    });
    assert!(failures.is_empty(), "{failures:#?}");
}
