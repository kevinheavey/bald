//! Helpers for GNU gold bugzilla reproducers: build inputs with the host or
//! cross GNU toolchains inside a [`TestDir`], link them with Bald and
//! inspect the results. Commands run in the test directory, so relative
//! file names work in arguments.

#![cfg(not(windows))]

use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use bald_test_support_base::elf_core::TestDir;

/// A test directory with Bald staged as `ld.gold`, `ld` and `ld.bfd` in
/// `bin/`, so a compiler driver given `-B bin/` links with Bald.
pub struct Fixture {
    pub t: TestDir,
    bin: PathBuf,
}

/// Is every tool in `tools` runnable? Prints a visible "skipping:" when not.
pub fn have(tools: &[&str]) -> bool {
    for tool in tools {
        let runs = Command::new(tool).arg("--version").stdout(Stdio::null()).stderr(Stdio::null()).status().is_ok();
        if !runs {
            eprintln!("skipping: {tool} is not available");
            return false;
        }
    }
    true
}

/// Only x86-64 Linux hosts run the native fixtures.
pub fn x86_64_linux() -> bool {
    let ok = bald_test_support_base::elf_core::elf_x86_64_host();
    if !ok {
        eprintln!("skipping: not an x86-64 Linux host");
    }
    ok
}

impl Fixture {
    /// `None` (after saying why) unless every tool in `tools` runs.
    /// Host tools (`as`, `gcc`, ...) build x86-64 inputs only on an x86-64
    /// Linux host, so naming one also requires that host.
    pub fn new(tools: &[&str]) -> Option<Self> {
        let host = ["as", "gcc", "g++", "cc", "c++", "clang", "clang++"];
        if tools.iter().any(|tool| host.contains(tool)) && !x86_64_linux() {
            return None;
        }
        if !have(tools) {
            return None;
        }
        let t = TestDir::new();
        let bin = t.path("bin");
        std::fs::create_dir_all(&bin).unwrap();
        for name in ["ld.gold", "ld", "ld.bfd"] {
            bald_test_support_base::bald_as(&bin, name);
        }
        Some(Fixture { t, bin })
    }

    /// Like [`Fixture::new`], but also skips unless the host is x86-64 Linux.
    pub fn native(tools: &[&str]) -> Option<Self> {
        if !x86_64_linux() {
            return None;
        }
        Self::new(tools)
    }

    /// Can `compiler -m32` build and link a trivial program with the host
    /// linker (i.e. are the 32-bit runtime libraries installed)? Prints a
    /// visible "skipping:" when not.
    pub fn m32(&self, compiler: &str) -> bool {
        let src = self.write("m32probe.c", "int main(void) { return 0; }\n");
        let ok = self
            .command(compiler)
            .args(["-m32", "-x", "c"])
            .arg(&src)
            .arg("-o")
            .arg(self.path("m32probe"))
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|status| status.success());
        if !ok {
            eprintln!("skipping: {compiler} -m32 cannot link");
        }
        ok
    }

    /// Can the host `gcc -m32` build and link an i386 program? Prints a
    /// visible "skipping:" when not.
    pub fn have_m32(&self) -> bool {
        self.write("m32probe.c", "int main(void) { return 0; }\n");
        let ok = self
            .command("gcc")
            .args(["-m32", "m32probe.c", "-o", "m32probe"])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|status| status.success());
        if !ok {
            eprintln!("skipping: gcc -m32 cannot link i386 programs");
        }
        ok
    }

    pub fn dir(&self) -> &Path {
        self.t.dir.path()
    }

    pub fn path(&self, name: &str) -> PathBuf {
        self.t.path(name)
    }

    pub fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.path(name);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::write(&path, text).unwrap();
        path
    }

    /// `program <args>` in the test directory.
    pub fn command(&self, program: impl AsRef<OsStr>) -> Command {
        let mut command = Command::new(program);
        command.current_dir(self.dir());
        command
    }

    /// Run `program <args>`, panicking with its output unless it succeeds.
    #[track_caller]
    pub fn run_ok<S: AsRef<OsStr>>(&self, program: &str, args: &[S]) -> Output {
        let out = self.command(program).args(args).output().unwrap_or_else(|error| panic!("{program}: {error}"));
        assert!(
            out.status.success(),
            "{program} failed:\n{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        out
    }

    /// `program <args>` stdout, panicking unless it succeeds.
    #[track_caller]
    pub fn stdout<S: AsRef<OsStr>>(&self, program: &str, args: &[S]) -> String {
        String::from_utf8_lossy(&self.run_ok(program, args).stdout).into_owned()
    }

    /// Write `source` to `<name>.s` and assemble it with a GNU assembler
    /// (`as`, `aarch64-linux-gnu-as`, ...) into `<name>.o`.
    #[track_caller]
    pub fn gas(&self, assembler: &str, name: &str, source: &str, flags: &[&str]) -> PathBuf {
        let src = self.write(&format!("{name}.s"), source);
        let obj = self.path(&format!("{name}.o"));
        let mut args: Vec<&OsStr> = flags.iter().map(OsStr::new).collect();
        args.extend([src.as_os_str(), OsStr::new("-o"), obj.as_os_str()]);
        self.run_ok(assembler, &args);
        obj
    }

    /// Assemble x86-64 `source` with the host `as --64`.
    #[track_caller]
    pub fn asm(&self, name: &str, source: &str) -> PathBuf {
        self.gas("as", name, source, &["--64"])
    }

    /// Write `source` to `file` and compile it with `compiler <flags> -c`
    /// (`gcc`, `g++`, `clang`, `aarch64-linux-gnu-gcc`, ...). The object is
    /// `file` with its extension replaced by `.o`.
    #[track_caller]
    pub fn cc(&self, compiler: &str, file: &str, source: &str, flags: &[&str]) -> PathBuf {
        let src = self.write(file, source);
        let obj = src.with_extension("o");
        let mut args: Vec<&OsStr> = flags.iter().map(OsStr::new).collect();
        args.extend([OsStr::new("-c"), src.as_os_str(), OsStr::new("-o"), obj.as_os_str()]);
        self.run_ok(compiler, &args);
        obj
    }

    #[track_caller]
    pub fn asm32(&self, name: &str, source: &str) -> PathBuf {
        self.gas("as", name, source, &["--32"])
    }

    #[track_caller]
    pub fn aarch64_asm(&self, name: &str, source: &str) -> PathBuf {
        self.gas("aarch64-linux-gnu-as", name, source, &[])
    }

    #[track_caller]
    pub fn gcc(&self, file: &str, source: &str, flags: &[&str]) -> PathBuf {
        self.cc("gcc", file, source, flags)
    }

    #[track_caller]
    pub fn gcc_pic(&self, file: &str, source: &str) -> PathBuf {
        self.gcc(file, source, &["-fPIC"])
    }

    /// `ar rcs <name> <members>`.
    #[track_caller]
    pub fn archive(&self, name: &str, members: &[&Path]) -> PathBuf {
        let archive = self.path(name);
        let mut args: Vec<&OsStr> = vec!["rcs".as_ref(), archive.as_os_str()];
        args.extend(members.iter().map(|member| member.as_os_str()));
        self.run_ok("ar", &args);
        archive
    }

    /// Bald staged as `name` (`ld.gold`, `ld` or `ld.bfd`).
    pub fn bald(&self, name: &str) -> PathBuf {
        bald_test_support_base::bald_as(&self.bin, name)
    }

    /// Bald as a plain symlink named `name` in `plain/`, not through the
    /// launcher script [`Fixture::bald`] uses for `ld`.
    pub fn bald_plain(&self, name: &str) -> PathBuf {
        let dir = self.path("plain");
        std::fs::create_dir_all(&dir).unwrap();
        let link = dir.join(name);
        if !link.exists() {
            std::os::unix::fs::symlink(bald_test_support_base::bald_executable(), &link).unwrap();
        }
        link
    }

    /// Run Bald as `ld.gold <args>` in the test directory.
    pub fn gold<S: AsRef<OsStr>>(&self, args: &[S]) -> Output {
        self.command(self.bald("ld.gold")).args(args).output().expect("run bald as ld.gold")
    }

    #[track_caller]
    pub fn gold_ok<S: AsRef<OsStr>>(&self, args: &[S]) -> Output {
        let out = self.gold(args);
        assert!(out.status.success(), "ld.gold {:?} failed:\n{}", out.status, stderr(&out));
        out
    }

    /// Run Bald as `ld.bfd <args>` in the test directory.
    pub fn bfd<S: AsRef<OsStr>>(&self, args: &[S]) -> Output {
        self.command(self.bald("ld.bfd")).args(args).output().expect("run bald as ld.bfd")
    }

    #[track_caller]
    pub fn bfd_ok<S: AsRef<OsStr>>(&self, args: &[S]) -> Output {
        let out = self.bfd(args);
        assert!(out.status.success(), "ld.bfd {:?} failed:\n{}", out.status, stderr(&out));
        out
    }

    /// Run Bald as GNU `ld <args>` in the test directory.
    pub fn ld<S: AsRef<OsStr>>(&self, args: &[S]) -> Output {
        self.command(self.bald("ld")).args(args).output().expect("run bald as ld")
    }

    #[track_caller]
    pub fn ld_ok<S: AsRef<OsStr>>(&self, args: &[S]) -> Output {
        let out = self.ld(args);
        assert!(out.status.success(), "ld {:?} failed:\n{}", out.status, stderr(&out));
        out
    }

    /// A compiler driver (`gcc`, `g++`, `aarch64-linux-gnu-gcc`, ...) that
    /// links with Bald as `ld.gold` (`-fuse-ld=gold`).
    pub fn driver(&self, compiler: &str) -> Command {
        let mut command = self.command(compiler);
        command.arg(format!("-B{}/", self.bin.display())).arg("-fuse-ld=gold");
        command
    }

    /// Link with `compiler <args>` through [`Fixture::driver`].
    pub fn driver_link<S: AsRef<OsStr>>(&self, compiler: &str, args: &[S]) -> Output {
        self.driver(compiler).args(args).output().unwrap_or_else(|error| panic!("{compiler}: {error}"))
    }

    #[track_caller]
    pub fn driver_link_ok<S: AsRef<OsStr>>(&self, compiler: &str, args: &[S]) -> Output {
        let out = self.driver_link(compiler, args);
        assert!(out.status.success(), "{compiler} (Bald as ld.gold) failed:\n{}", stderr(&out));
        out
    }

    /// Link with `compiler <args>`, Bald as GNU ld (`-fuse-ld=bfd`).
    pub fn driver_link_bfd<S: AsRef<OsStr>>(&self, compiler: &str, args: &[S]) -> Output {
        let mut command = self.command(compiler);
        command.arg(format!("-B{}/", self.bin.display())).arg("-fuse-ld=bfd").args(args);
        command.output().unwrap_or_else(|error| panic!("{compiler}: {error}"))
    }

    /// Link with `compiler <args>`, with Bald as `ld.bfd` (`-fuse-ld=bfd`).
    #[track_caller]
    pub fn driver_link_bfd_ok<S: AsRef<OsStr>>(&self, compiler: &str, args: &[S]) -> Output {
        let out = self.driver_link_bfd(compiler, args);
        assert!(out.status.success(), "{compiler} (Bald as ld.bfd) failed:\n{}", stderr(&out));
        out
    }

    /// Run a linked program (relative names are taken in the test
    /// directory), with `LD_LIBRARY_PATH` set to the test directory.
    pub fn exec(&self, exe: &str) -> Output {
        let path = self.path(exe);
        self.command(&path).env("LD_LIBRARY_PATH", self.dir()).output().unwrap_or_else(|error| panic!("{exe}: {error}"))
    }

    /// Allow the standard i386 runner when the host cannot run a 32-bit fixture.
    pub fn exec_i386(&self, exe: &str) -> Output {
        bald_test_support_cross_tools::i386::output(&self.path(exe), |command| {
            command.current_dir(self.dir()).env("LD_LIBRARY_PATH", self.dir());
        })
        .unwrap_or_else(|error| panic!("{exe}: {error}"))
    }

    /// Run `exe` under a qemu user emulator with `-L sysroot`.
    pub fn qemu(&self, qemu: &str, sysroot: &str, exe: &str) -> Output {
        self.command(qemu).args(["-L", sysroot]).arg(self.path(exe)).output().unwrap()
    }

    /// Run `exe` under a qemu user emulator with `-L sysroot`, extra
    /// emulator options `opts` (e.g. `-cpu power10`) and `LD_LIBRARY_PATH`
    /// set to the test directory for the guest.
    pub fn qemu_dyn(&self, qemu: &str, sysroot: &str, opts: &[&str], exe: &str) -> Output {
        let library_path = format!("LD_LIBRARY_PATH={}", self.dir().display());
        self.command(qemu)
            .args(["-L", sysroot])
            .args(opts)
            .args(["-E", &library_path])
            .arg(self.path(exe))
            .output()
            .unwrap()
    }

    /// `readelf -W <args> <file>` (the host readelf reads every ELF target).
    #[track_caller]
    pub fn readelf(&self, args: &[&str], file: &str) -> String {
        self.stdout("readelf", &[&["-W"], args, &[file]].concat())
    }

    /// `objdump <args> <file>`.
    #[track_caller]
    pub fn objdump(&self, args: &[&str], file: &str) -> String {
        self.stdout("objdump", &[args, &[file]].concat())
    }

    /// `nm <args> <file>`.
    #[track_caller]
    pub fn nm(&self, args: &[&str], file: &str) -> String {
        self.stdout("nm", &[args, &[file]].concat())
    }

    /// The value of symbol `name` in `file`'s `.symtab`.
    pub fn symbol(&self, file: &str, name: &str) -> Option<u64> {
        self.readelf(&["-s"], file).lines().find_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.len() >= 8 && fields[7] == name).then(|| u64::from_str_radix(fields[1], 16).ok()).flatten()
        })
    }

    /// (value, size) of symbol `name` in `file`'s `.symtab`.
    pub fn symbol_with_size(&self, file: &str, name: &str) -> Option<(u64, u64)> {
        self.readelf(&["-s"], file).lines().find_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            if fields.len() < 8 || fields[7] != name {
                return None;
            }
            let size = match fields[2].strip_prefix("0x") {
                Some(hex) => u64::from_str_radix(hex, 16).ok()?,
                None => fields[2].parse().ok()?,
            };
            Some((u64::from_str_radix(fields[1], 16).ok()?, size))
        })
    }

    /// (address, file offset, size) of section `name` in `file`.
    pub fn section(&self, file: &str, name: &str) -> Option<(u64, u64, u64)> {
        self.readelf(&["-S"], file).lines().find_map(|line| {
            let line = line.split_once(']').map_or(line, |(_, rest)| rest);
            let fields: Vec<&str> = line.split_whitespace().collect();
            if fields.first() != Some(&name) {
                return None;
            }
            let hex = |i: usize| u64::from_str_radix(fields.get(i)?, 16).ok();
            Some((hex(2)?, hex(3)?, hex(4)?))
        })
    }

    /// The file bytes of section `name` in `file`.
    #[track_caller]
    pub fn section_bytes(&self, file: &str, name: &str) -> Vec<u8> {
        let (_, offset, size) = self.section(file, name).unwrap_or_else(|| panic!("no {name} in {file}"));
        std::fs::read(self.path(file)).unwrap()[offset as usize..(offset + size) as usize].to_vec()
    }

    /// Program headers of `file` as (type, offset, vaddr, filesz, memsz).
    pub fn segments(&self, file: &str) -> Vec<(String, u64, u64, u64, u64)> {
        let hex = |text: &str| u64::from_str_radix(text.trim_start_matches("0x"), 16).ok();
        self.readelf(&["-l"], file)
            .lines()
            .filter_map(|line| {
                let fields: Vec<&str> = line.split_whitespace().collect();
                if fields.len() < 6 || !fields[1].starts_with("0x") {
                    return None;
                }
                Some((fields[0].to_string(), hex(fields[1])?, hex(fields[2])?, hex(fields[4])?, hex(fields[5])?))
            })
            .collect()
    }

    /// The program headers of type `kind` (`LOAD`, `GNU_RELRO`, ...) in
    /// `file`, in header order.
    #[track_caller]
    pub fn segments_of_type(&self, file: &str, kind: &str) -> Vec<Phdr> {
        self.readelf(&["-l"], file)
            .lines()
            .filter_map(|line| {
                let fields: Vec<&str> = line.split_whitespace().collect();
                if fields.first() != Some(&kind) || fields.len() < 7 {
                    return None;
                }
                let hex = |i: usize| u64::from_str_radix(fields[i].trim_start_matches("0x"), 16).unwrap();
                let align = hex(fields.len() - 1);
                Some(Phdr { offset: hex(1), vaddr: hex(2), paddr: hex(3), filesz: hex(4), memsz: hex(5), align })
            })
            .collect()
    }

    /// The `PT_LOAD` headers of `file`, in order.
    #[track_caller]
    pub fn loads(&self, file: &str) -> Vec<Load> {
        self.readelf(&["-l"], file)
            .lines()
            .filter_map(|line| {
                let fields: Vec<&str> = line.split_whitespace().collect();
                if fields.first() != Some(&"LOAD") {
                    return None;
                }
                let hex = |i: usize| u64::from_str_radix(fields[i].trim_start_matches("0x"), 16).unwrap();
                let align = hex(fields.len() - 1);
                let flags = fields[7..fields.len() - 1].concat();
                Some(Load { offset: hex(1), vaddr: hex(2), filesz: hex(4), memsz: hex(5), flags, align })
            })
            .collect()
    }

    /// The value of dynamic tag `tag` (`INIT`, `FINI`, ...) in `file`.
    pub fn dynamic(&self, file: &str, tag: &str) -> Option<u64> {
        let key = format!("({tag})");
        self.readelf(&["-d"], file).lines().find_map(|line| {
            let (_, rest) = line.split_once(&key)?;
            u64::from_str_radix(rest.split_whitespace().next()?.trim_start_matches("0x"), 16).ok()
        })
    }

    /// The `OS/ABI:` line of `readelf -h`, e.g. `UNIX - GNU`.
    #[track_caller]
    pub fn osabi(&self, file: &str) -> String {
        let header = self.readelf(&["-h"], file);
        let line = header.lines().find(|line| line.trim_start().starts_with("OS/ABI:")).expect("OS/ABI line");
        line.split_once(':').unwrap().1.trim().to_string()
    }

    /// The little-endian 32-bit word at virtual address `vaddr` of `file`,
    /// read from the file without loading all of it.
    #[track_caller]
    pub fn word_at(&self, file: &str, vaddr: u64) -> u32 {
        use std::io::{Read, Seek, SeekFrom};
        let offset = self
            .readelf(&["-S"], file)
            .lines()
            .find_map(|line| {
                let (_, rest) = line.split_once(']')?;
                let fields: Vec<&str> = rest.split_whitespace().collect();
                if fields.get(1) != Some(&"PROGBITS") {
                    return None;
                }
                let hex = |i: usize| u64::from_str_radix(fields.get(i)?, 16).ok();
                let (addr, off, size) = (hex(2)?, hex(3)?, hex(4)?);
                (addr != 0 && (addr..addr + size).contains(&vaddr)).then(|| off + (vaddr - addr))
            })
            .unwrap_or_else(|| panic!("{vaddr:#x} is in no PROGBITS section of {file}"));
        let mut word = [0u8; 4];
        let mut handle = std::fs::File::open(self.path(file)).unwrap();
        handle.seek(SeekFrom::Start(offset)).unwrap();
        handle.read_exact(&mut word).unwrap();
        u32::from_le_bytes(word)
    }

    /// The first 24 bytes (the ELF64 `Chdr`) of every SHF_COMPRESSED
    /// section of the little-endian ELF64 `file`.
    pub fn compression_headers(&self, file: &str) -> Vec<[u8; 24]> {
        let data = std::fs::read(self.path(file)).unwrap();
        let u16_at = |at: usize| u16::from_le_bytes(data[at..at + 2].try_into().unwrap()) as usize;
        let u64_at = |at: usize| u64::from_le_bytes(data[at..at + 8].try_into().unwrap());
        let (shoff, shentsize, shnum) = (u64_at(0x28) as usize, u16_at(0x3a), u16_at(0x3c));
        (0..shnum)
            .map(|i| shoff + i * shentsize)
            .filter(|&header| u64_at(header + 8) & 0x800 != 0)
            .map(|header| {
                let offset = u64_at(header + 24) as usize;
                data[offset..offset + 24].try_into().unwrap()
            })
            .collect()
    }

    /// Rewrite the type (low nibble of `st_info`) of every `.symtab` and
    /// `.dynsym` entry named `name` in the little-endian ELF64 `file`.
    /// Returns how many entries changed.
    pub fn set_symbol_type(&self, file: &str, name: &str, st_type: u8) -> usize {
        let path = self.path(file);
        let mut d = std::fs::read(&path).unwrap();
        let u16_at = |d: &[u8], o: usize| u16::from_le_bytes(d[o..o + 2].try_into().unwrap()) as usize;
        let u32_at = |d: &[u8], o: usize| u32::from_le_bytes(d[o..o + 4].try_into().unwrap()) as usize;
        let u64_at = |d: &[u8], o: usize| u64::from_le_bytes(d[o..o + 8].try_into().unwrap()) as usize;
        let (shoff, shentsize, shnum) = (u64_at(&d, 0x28), u16_at(&d, 0x3a), u16_at(&d, 0x3c));
        let mut changed = 0;
        for i in 0..shnum {
            let sh = shoff + i * shentsize;
            if !matches!(u32_at(&d, sh + 4), 2 | 11) {
                continue;
            }
            let (offset, size, link) = (u64_at(&d, sh + 0x18), u64_at(&d, sh + 0x20), u32_at(&d, sh + 0x28));
            let strtab = u64_at(&d, shoff + link * shentsize + 0x18);
            for sym in (offset..offset + size).step_by(24) {
                let start = strtab + u32_at(&d, sym);
                let end = start + d[start..].iter().position(|&b| b == 0).unwrap();
                if &d[start..end] == name.as_bytes() {
                    d[sym + 4] = (d[sym + 4] & 0xf0) | st_type;
                    changed += 1;
                }
            }
        }
        std::fs::write(&path, d).unwrap();
        changed
    }
}

pub fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

pub fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// A clean failure: exit status 1 with a diagnostic (not a panic, abort or
/// signal). Returns stderr.
#[track_caller]
pub fn rejected(out: &Output, what: &str) -> String {
    let text = stderr(out);
    assert!(
        out.status.code() == Some(1) && !text.contains("panicked") && !text.trim().is_empty(),
        "{what}: expected a clean diagnostic, got {:?}\n{text}",
        out.status
    );
    text
}

/// The link ended with an ordinary exit status (0 or 1), not a crash.
/// Returns stderr.
#[track_caller]
pub fn no_crash(out: &Output, what: &str) -> String {
    let text = stderr(out);
    assert!(matches!(out.status.code(), Some(0 | 1)) && !text.contains("panicked"), "{what}: {:?}\n{text}", out.status);
    text
}

/// One program header as `readelf -lW` prints it.
#[derive(Debug, Clone, Copy)]
pub struct Phdr {
    pub offset: u64,
    pub vaddr: u64,
    pub paddr: u64,
    pub filesz: u64,
    pub memsz: u64,
    pub align: u64,
}

/// One `PT_LOAD` program header.
#[derive(Debug)]
pub struct Load {
    pub offset: u64,
    pub vaddr: u64,
    pub filesz: u64,
    pub memsz: u64,
    pub flags: String,
    pub align: u64,
}
