//! Helpers shared by this binary's modules.
// Most of this binary's modules run only on Linux; elsewhere their
// helpers here go unused.
#![cfg_attr(not(target_os = "linux"), allow(dead_code))]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_drivers::{CheckedCommand, ScratchDir, command_in, scratch_dir, uncached_in};
use bald_test_support_host_tools::{gnu_ld, ok};
use std::path::Path;
use std::process::{Command, Output};

/// A scratch directory with `bald/ld` (bald's GNU personality) and `ref/ld`
/// (GNU ld 2.44) for `gcc -B`.
pub(crate) fn paired_linkers(reference: &Path) -> ScratchDir {
    let dir = scratch_dir();
    for sub in ["bald", "ref"] {
        std::fs::create_dir_all(dir.join(sub)).unwrap();
    }
    bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), dir.join("bald/ld")).unwrap();
    bald_test_support_lld::stage_elf_linker(reference, dir.join("ref/ld")).unwrap();
    dir
}

pub(crate) fn run_ok(command: &mut Command, what: &str) -> Output {
    command.env("BALD_CACHE", "0").checked_as(what)
}

pub(crate) fn archive(dir: &Path, name: &str, members: &[&str]) {
    let _ = std::fs::remove_file(dir.join(name));
    Command::new("llvm-ar").current_dir(dir).arg("rcs").arg(name).args(members).checked_output();
}

/// Compile `source` with `gcc -O1 <flags> -c`; false when gcc (or its LTO
/// support) is unavailable.
pub(crate) fn cc(dir: &Path, stem: &str, flags: &[&str], source: &str) -> bool {
    std::fs::write(dir.join(format!("{stem}.c")), source).unwrap();
    command_in("gcc", dir)
        .arg("-O1")
        .args(flags)
        .args(["-c", &format!("{stem}.c"), "-o", &format!("{stem}.o")])
        .status()
        .is_ok_and(|status| status.success())
}

pub(crate) fn have_gcc_lto(dir: &Path) -> bool {
    probe_object(dir, "probe.o")
}

pub(crate) fn probe_object(dir: &Path, object: &str) -> bool {
    gcc_lto_probe(dir, "probe.c", "int probe(void) { return 0; }\n", object)
}

pub(crate) fn gcc_lto_probe(dir: &Path, file: &str, source: &str, object: &str) -> bool {
    std::fs::write(dir.join(file), source).unwrap();
    let ok =
        command_in("gcc", dir).args(["-flto", "-c", file, "-o", object]).output().is_ok_and(|out| out.status.success());
    if !ok {
        eprintln!("skipping: gcc -flto unavailable");
    }
    ok
}

/// A scratch directory with `bald/ld` and, when installed, `ref/ld` (GNU ld
/// 2.44), for `gcc -B<dir>/`.
pub(crate) struct GnuCase {
    pub(crate) dir: ScratchDir,
    cflags: &'static [&'static str],
}

impl GnuCase {
    pub(crate) fn with_lto(tools: &[&str], cflags: &'static [&'static str]) -> Option<Self> {
        if !bald_test_support_host_tools::have(tools) {
            return None;
        }
        let case = Self::with_cflags(cflags);
        have_gcc_lto(&case.dir).then_some(case)
    }

    pub(crate) fn new() -> Self {
        Self::with_cflags(&[])
    }

    pub(crate) fn optimized() -> Self {
        Self::with_cflags(&["-O1"])
    }

    fn with_cflags(cflags: &'static [&'static str]) -> Self {
        let dir = scratch_dir();
        for sub in ["bald", "ref"] {
            std::fs::create_dir_all(dir.join(sub)).unwrap();
        }
        bald_test_support_base::stage_bfd_linker(bald_bfd_executable(), dir.join("bald").join("ld")).unwrap();
        if gnu_ld().is_file() {
            bald_test_support_lld::stage_elf_linker(gnu_ld(), dir.join("ref").join("ld")).unwrap();
        }
        Self { dir, cflags }
    }

    pub(crate) fn write(&self, file: &str, text: &str) {
        std::fs::write(self.dir.join(file), text).unwrap();
    }

    /// Write `file` and compile it with `gcc [-O1] <flags> -c`.
    pub(crate) fn compile(&self, flags: &[&str], file: &str, text: &str) {
        self.write(file, text);
        self.compile_file(flags, file);
    }

    fn compile_file(&self, flags: &[&str], file: &str) {
        Command::new("gcc").args(self.cflags).args(flags).args(["-c", file]).current_dir(&self.dir).checked_output();
    }

    /// Compile an IR main that prints the result of a call to `function`.
    pub(crate) fn ir_caller(&self, flags: &[&str], file: &str, function: &str) {
        let source = format!(
            "#include <stdio.h>\nconst char *{function}(void);\nint main(void) {{ puts({function}()); return 0; }}\n"
        );
        self.compile(flags, file, &source);
    }

    /// The common inputs of the weak-hook cases: `libL.so` defines `h` and `k`,
    /// `g.o` (native, constructor `ctor g`) weakly references `h` and calls
    /// `k`, `h.c` defines `h` (constructor `ctor h`), IR `m.o` calls `g`.
    pub(crate) fn weak_hook_inputs(&self, archive: Option<&[&str]>) {
        self.compile(
            &["-fPIC"],
            "l.c",
            "const char *h(void) { return \"L:h\"; }\nconst char *k(void) { return \"L:k\"; }\n",
        );
        self.shared("l.o", "libL.so");
        let hook = "#include <stdio.h>\nconst char *h(void) { return \"A:h\"; }\n\
         __attribute__((constructor)) static void c(void) { puts(\"ctor h\"); }\n";
        self.write("h.c", hook);
        // Separate archives build h.c later with their own LTO flags.
        if archive.is_some() {
            self.compile_file(&[], "h.c");
        }
        self.compile(
            &[],
            "g.c",
            "#include <stdio.h>\nextern const char *h(void) __attribute__((weak));\nconst char *k(void);\n\
         const char *g(void) { return h ? h() : k(); }\n\
         __attribute__((constructor)) static void c(void) { puts(\"ctor g\"); }\n",
        );
        if let Some(members) = archive {
            self.ar("libA.a", members);
        }
        self.ir_caller(&["-flto"], "m.c", "g");
    }

    pub(crate) fn weak_hook_archives(&self, flags: &[&str]) {
        self.weak_hook_inputs(None);
        self.compile_file(flags, "h.c");
        self.ar("libH.a", &["h.o"]);
        self.ar("libA.a", &["g.o"]);
    }

    #[track_caller]
    pub(crate) fn check_run(&self, args: &[&str], expected: &str, why: &str) {
        self.check_run_as(args, expected, "GNU ld 2.44", why);
    }

    #[track_caller]
    pub(crate) fn check_run_as(&self, args: &[&str], expected: &str, reference: &str, why: &str) {
        if self.reference() {
            self.link("ref", "ref.out", args);
            assert_eq!(self.run("ref.out"), expected, "{reference}");
        }
        self.link("bald", "bald.out", args);
        assert_eq!(self.run("bald.out"), expected, "{why}");
    }

    #[track_caller]
    pub(crate) fn check_needed(&self, args: &[&str], output: &str, needed: &[&str], why: &str) {
        let expected = (output.to_owned(), needed.iter().map(|name| (*name).to_owned()).collect::<Vec<_>>());
        if self.reference() {
            self.link("ref", "ref.out", args);
            assert_eq!((self.run("ref.out"), self.needed("ref.out")), expected, "GNU ld 2.44");
        }
        self.link("bald", "bald.out", args);
        assert_eq!((self.run("bald.out"), self.needed("bald.out")), expected, "{why}");
    }

    /// `gcc -shared <object> -o <library>` with the system linker.
    pub(crate) fn shared(&self, object: &str, library: &str) {
        self.shared_with(&[object, &format!("-Wl,-soname,{library}"), "-o", library]);
    }

    pub(crate) fn shared_with(&self, args: &[&str]) {
        Command::new("gcc").arg("-shared").args(args).current_dir(&self.dir).checked_output();
    }

    /// Return only the named libraries mentioned by readelf, in the caller's order.
    pub(crate) fn dynamic_libraries<'a>(&self, out: &str, names: &[&'a str]) -> Vec<&'a str> {
        let dynamic = Command::new("readelf").args(["-dW", out]).current_dir(&self.dir).checked_output();
        let text = String::from_utf8_lossy(&dynamic.stdout);
        names.iter().copied().filter(|lib| text.contains(lib)).collect()
    }

    /// The `libL*.so` entries of `out`'s `DT_NEEDED`, in order.
    pub(crate) fn needed(&self, out: &str) -> Vec<String> {
        let dynamic = Command::new("readelf").args(["-dW", out]).current_dir(&self.dir).checked_output();
        String::from_utf8_lossy(&dynamic.stdout)
            .lines()
            .filter(|line| line.contains("(NEEDED)"))
            .filter_map(|line| line.split('[').nth(1)?.split(']').next().map(str::to_owned))
            .filter(|name| name.starts_with("libL"))
            .collect()
    }

    pub(crate) fn ar(&self, archive: &str, members: &[&str]) {
        Command::new("ar").arg("rcs").arg(archive).args(members).current_dir(&self.dir).checked_output();
    }

    /// Link `args` with `gcc -B<linker>/ -o <out>`.
    pub(crate) fn link(&self, linker: &str, out: &str, args: &[&str]) {
        ok(
            uncached_in("gcc", &self.dir)
                .arg(format!("-B{}/", self.dir.join(linker).display()))
                .args(["-o", out])
                .args(args),
            &format!("{linker} link of {out}"),
        );
    }

    /// Run `program`.
    pub(crate) fn run(&self, program: &str) -> String {
        let out = command_in(self.dir.join(program), &self.dir).env("LD_LIBRARY_PATH", &self.dir).output().unwrap();
        format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
    }

    pub(crate) fn reference(&self) -> bool {
        gnu_ld().is_file()
    }
}
