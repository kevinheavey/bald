//! GCC and QEMU drivers for native and cross ELF fixtures.
use crate::{CheckedCommand, command_in, uncached_in};
use bald_test_support_base::cross::sysroot_path;
use bald_test_support_base::elf_tools::tools_available;
use bald_test_support_base::{bald_bfd_executable, stage_bfd_linker};
use std::path::{Path, PathBuf};
use std::process::Command;

/// Stage the requested driver names for `-B` or `--ld-path`.
pub fn bald_bin(dir: &Path, names: &[&str]) -> PathBuf {
    let bin = dir.join("bald-bin");
    std::fs::create_dir_all(&bin).expect("create bin dir");
    for name in names {
        stage_bfd_linker(bald_bfd_executable(), bin.join(name)).expect("symlink bald");
    }
    bin
}

/// Target description: compiler with its flags, and the runner prefix.
pub struct Target {
    gcc: &'static str,
    cflags: &'static [&'static str],
    qemu: Option<(&'static str, &'static str)>,
}

pub const I386: Target = Target { gcc: "gcc", cflags: &["-m32"], qemu: None };
pub const ARM: Target =
    Target { gcc: "arm-linux-gnueabihf-gcc", cflags: &[], qemu: Some(("qemu-arm-static", "/usr/arm-linux-gnueabihf")) };
pub const X86_64: Target = Target { gcc: "gcc", cflags: &[], qemu: None };
pub const RISCV64: Target =
    Target { gcc: "riscv64-linux-gnu-gcc", cflags: &[], qemu: Some(("qemu-riscv64", "/usr/riscv64-linux-gnu")) };

pub const AARCH64: Target =
    Target { gcc: "aarch64-linux-gnu-gcc", cflags: &[], qemu: Some(("qemu-aarch64-static", "/usr/aarch64-linux-gnu")) };

pub const PPC32: Target =
    Target { gcc: "powerpc-linux-gnu-gcc", cflags: &[], qemu: Some(("qemu-ppc-static", "/usr/powerpc-linux-gnu")) };

pub const PPC64LE: Target = Target {
    gcc: "powerpc64le-linux-gnu-gcc",
    cflags: &[],
    qemu: Some(("qemu-ppc64le-static", "/usr/powerpc64le-linux-gnu")),
};

pub const S390X: Target =
    Target { gcc: "s390x-linux-gnu-gcc", cflags: &[], qemu: Some(("qemu-s390x-static", "/usr/s390x-linux-gnu")) };

pub const SPARC64: Target =
    Target { gcc: "sparc64-linux-gnu-gcc", cflags: &[], qemu: Some(("qemu-sparc64-static", "/usr/sparc64-linux-gnu")) };

impl Target {
    pub fn usable(&self) -> bool {
        if !tools_available(&[self.gcc]) {
            return false;
        }
        if let Some((qemu, sysroot)) = self.qemu
            && (!tools_available(&[qemu]) || !sysroot_path(sysroot).join("lib").exists())
        {
            eprintln!("skipping: no {qemu} sysroot");
            return false;
        }
        true
    }

    /// Check cross tools individually, diagnosing the missing sysroot by path.
    pub fn qemu_available(&self) -> bool {
        let (qemu, sysroot) = self.qemu.expect("cross target");
        if !tools_available(&[self.gcc, qemu]) {
            return false;
        }
        if !sysroot_path(sysroot).join("lib").exists() {
            eprintln!("skipping: no sysroot {sysroot}");
            return false;
        }
        true
    }

    pub fn link(&self, dir: &Path, bin: &Path, args: &[&str]) {
        let out = self.gcc(dir, bin).args(args).output().expect("run gcc");
        assert!(out.status.success(), "{} {args:?} failed: {}", self.gcc, String::from_utf8_lossy(&out.stderr));
    }

    /// Return guest stdout and success, optionally overriding the guest library path.
    pub fn qemu_output(&self, dir: &Path, exe: &str, library_path: Option<&Path>) -> (String, bool) {
        let (qemu, sysroot) = self.qemu.expect("cross target");
        let mut command = command_in(qemu, dir);
        command.arg("-L").arg(sysroot_path(sysroot));
        if let Some(path) = library_path {
            command.args(["-E", &format!("LD_LIBRARY_PATH={}", path.display())]);
        }
        let out = command.arg(exe).output().expect("run qemu");
        (String::from_utf8_lossy(&out.stdout).into_owned(), out.status.success())
    }

    /// `gcc` with bald as the linker (through `-B`).
    pub fn gcc(&self, dir: &Path, bin: &Path) -> Command {
        let mut command = uncached_in(self.gcc, dir);
        command.args(self.cflags).arg(format!("-B{}/", bin.display()));
        command
    }

    pub fn run(&self, dir: &Path, exe: &str) -> String {
        let out = match self.qemu {
            Some((qemu, sysroot)) => {
                command_in(qemu, dir).arg("-L").arg(sysroot_path(sysroot)).arg(format!("./{exe}")).checked_as(qemu)
            }
            None if self.cflags.contains(&"-m32") && std::env::var_os("BALD_TEST_I386_RUNNER").is_some() => {
                command_in(std::env::var_os("BALD_TEST_I386_RUNNER").unwrap(), dir)
                    .arg(format!("./{exe}"))
                    .checked_as(exe)
            }
            None => command_in(format!("./{exe}"), dir).checked_as(exe),
        };
        String::from_utf8_lossy(&out.stdout).into_owned()
    }

    /// Runs `exe`, returning its stdout followed by its stderr (the loader's
    /// diagnostics), and whether it exited successfully.
    pub fn run_status(&self, dir: &Path, exe: &str) -> (String, bool) {
        let mut command = match self.qemu {
            Some((qemu, sysroot)) => {
                let mut command = Command::new(qemu);
                command.arg("-L").arg(sysroot_path(sysroot)).arg(format!("./{exe}"));
                command
            }
            None => Command::new(format!("./{exe}")),
        };
        let out = command.current_dir(dir).env_remove("LD_LIBRARY_PATH").output().expect("run program");
        (
            format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)),
            out.status.success(),
        )
    }
}
