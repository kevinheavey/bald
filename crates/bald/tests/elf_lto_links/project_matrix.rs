#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_drivers::{ScratchDir, command_in, scratch_dir, uncached_in};
use bald_test_support_host_tools::{skip_unless, works};
use std::path::Path;

pub(super) const GNU_LD: &str = "/opt/bald-test/binutils-2.44/bin/ld";

pub(super) struct Case {
    pub(super) dir: ScratchDir,
}

#[derive(Clone, Copy)]
pub(super) enum Probe {
    GccStdout,
    Dependencies(&'static [&'static str]),
    ThinLto,
}

impl Case {
    fn gcc() -> Option<Self> {
        if !works("gcc", &["--version"]) || !works("ar", &["--version"]) {
            eprintln!("skipping: gcc or ar unavailable");
            return None;
        }
        Some(Self::stage(Path::new(GNU_LD)))
    }

    pub(super) fn new(tools: &[&str]) -> Option<Self> {
        Self::with_gnu(tools, Path::new(GNU_LD))
    }

    pub(super) fn with_gnu(tools: &[&str], reference: &Path) -> Option<Self> {
        for tool in tools {
            if !works(tool, &["--version"]) {
                eprintln!("skipping: {tool} unavailable");
                return None;
            }
        }
        Some(Self::stage(reference))
    }

    pub(super) fn stage(reference: &Path) -> Self {
        let dir = scratch_dir();
        for (name, linker) in [("bald", bald_bfd_executable()), ("gnu", reference.to_path_buf())] {
            let bin = dir.join(name);
            std::fs::create_dir(&bin).unwrap();
            for alias in ["ld", "ld.bfd"] {
                bald_test_support_lld::stage_elf_linker(&linker, bin.join(alias)).unwrap();
            }
        }
        Self { dir }
    }

    /// Whether `gcc -flto` objects can be built here.
    fn gcc_lto(&self) -> bool {
        self.dir.write("probe.c", "int probe(void) { return 0; }\n");
        let ok = command_in("gcc", &self.dir)
            .args(["-flto", "-c", "probe.c", "-o", "probe_ir.o"])
            .output()
            .is_ok_and(|out| out.status.success());
        if !ok {
            eprintln!("skipping: gcc -flto unavailable");
        }
        ok
    }

    fn build(&self, program: &str, args: &[&str]) {
        let out = command_in(program, &self.dir).args(args).output().unwrap();
        assert!(out.status.success(), "{program} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    }

    pub(super) fn run(&self, program: &str, args: &[&str]) -> bool {
        let out = command_in(program, &self.dir).args(args).output().unwrap();
        if !out.status.success() {
            eprintln!("skipping: {program} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
        }
        out.status.success()
    }

    /// Select one of the staged linkers with -B, then collect the program's
    /// stdout and, for the dependency probes, its DT_NEEDED names in order.
    pub(super) fn link_and_run(&self, probe: Probe, linker: &str, out: &str, args: &[&str]) -> String {
        let mut driver = match probe {
            Probe::GccStdout => {
                let mut gcc = uncached_in("gcc", &self.dir);
                gcc.env("LD_LIBRARY_PATH", &self.dir);
                gcc
            }
            Probe::Dependencies(argv) => {
                let mut cmd = uncached_in(argv[0], &self.dir);
                cmd.args(&argv[1..]);
                cmd
            }
            Probe::ThinLto => {
                let mut clang = uncached_in("clang", &self.dir);
                clang.arg("-fuse-ld=bfd");
                clang
            }
        };
        let link = driver
            .arg(format!("-B{}/{linker}/", self.dir.display()))
            .arg("-L.")
            .args(args)
            .arg("-o")
            .arg(out)
            .output()
            .unwrap();
        if !link.status.success() {
            return format!("link failed: {}", String::from_utf8_lossy(&link.stderr));
        }
        let run = command_in(self.dir.join(out), &self.dir).env("LD_LIBRARY_PATH", &self.dir).output().unwrap();
        match probe {
            Probe::GccStdout => return String::from_utf8_lossy(&run.stdout).into_owned(),
            Probe::Dependencies(_) => assert!(run.status.success(), "{linker} {out} runtime failed: {run:?}"),
            Probe::ThinLto => {}
        }
        let dynamic = command_in("readelf", &self.dir).args(["-dW", out]).output().unwrap();
        let needed: Vec<String> = String::from_utf8_lossy(&dynamic.stdout)
            .lines()
            .filter(|line| line.contains("(NEEDED)"))
            .filter_map(|line| line.split('[').nth(1).map(|name| name.trim_end_matches(']').to_owned()))
            .collect();
        format!("{}needed: {}\n", String::from_utf8_lossy(&run.stdout), needed.join(" "))
    }

    /// Links with bald; when GNU ld 2.44 is installed, first checks that it still
    /// gives `expected`.
    pub(super) fn reference_then_bald(&self, probe: Probe, out: &str, args: &[&str], expected: &str) -> String {
        if Path::new(GNU_LD).is_file() {
            let reference = self.link_and_run(probe, "gnu", &format!("{out}.gnu"), args);
            assert_eq!(reference, expected, "GNU ld 2.44 reference changed ({out})");
        }
        self.link_and_run(probe, "bald", &format!("{out}.bald"), args)
    }
}

/// Rule (GNU ld 2.44): `elf_link_add_archive_symbols` walks the archive
/// index in order and loads the member of every index entry whose name is
/// undefined, wherever the undefined reference came from: a regular object
/// or a shared library. `gcc main.o -lS libB.a` with `main.o` calling `x`
/// and `s`, `libS.so` defining `s` and calling an undefined `y`, and
/// `libB.a` = `m1.o` (`y`, constructor `ctor m1`) then `m2.o` (`x`,
/// constructor `ctor m2`): GNU ld loads `m1.o` then `m2.o`, so `.init_array`
/// runs `ctor m1`, `ctor m2`. LLD 23 gives the same order, and so does
/// bald's ld.lld personality.
#[test]
fn gnu_archive_member_for_a_shared_library_reference_keeps_index_order() {
    let Some(case) = Case::gcc() else { return };
    case.dir.write(
        "m1.c",
        "#include <stdio.h>\nint y(void) { return 1; }\n\
         __attribute__((constructor)) static void c(void) { puts(\"ctor m1\"); }\n",
    );
    case.dir.write(
        "m2.c",
        "#include <stdio.h>\nint x(void) { return 2; }\n\
         __attribute__((constructor)) static void c(void) { puts(\"ctor m2\"); }\n",
    );
    case.dir.write("s.c", "int y(void);\nint s(void) { return y() + 10; }\n");
    case.dir.write(
        "main.c",
        "#include <stdio.h>\nint x(void); int s(void);\n\
         int main(void) { printf(\"%d %d\\n\", x(), s()); return 0; }\n",
    );
    for name in ["m1", "m2", "main"] {
        case.build("gcc", &["-O2", "-c", &format!("{name}.c"), "-o", &format!("{name}.o")]);
    }
    case.build("gcc", &["-shared", "-fPIC", "s.c", "-o", "libS.so"]);
    case.build("ar", &["rcs", "libB.a", "m1.o", "m2.o"]);
    let expected = "ctor m1\nctor m2\n2 11\n";
    let bald = case.reference_then_bald(Probe::GccStdout, "app", &["main.o", "-lS", "-lB"], expected);
    assert_eq!(
        bald, expected,
        "libB.a's members load in index order, m1.o (for libS.so's `y`) before m2.o (for main.o's `x`)"
    );
}

/// Rule (GNU ld 2.44): `gcc -flto main.o -lB -lS libA.a` with IR `main.o`
/// calling `f` and `g`, `libB.so` (built with `-lS`, so `DT_NEEDED
/// libS.so`) defining `g` that calls `f`, `libS.so` defining `f` (`1`) and
/// `libA.a(a.o)` defining `f` (`2`). After the plugin adds its objects GNU
/// ld reloads the inputs after the first claimed file, and `libA.a(a.o)` is
/// loaded for `f` (its `-y f` trace shows `libA.a(a.o): definition of f`):
/// the program's `f` is `a.o`'s, exported, and `libB.so` binds to it too, so
/// it prints `2 12`. Without LTO, with `-lS` before `-lB`, or with a
/// `libB.so` that does not list `libS.so` in `DT_NEEDED`, GNU ld uses
/// `libS.so`'s `f` (`1 11`) and bald agrees.
#[test]
fn gnu_lto_reload_extracts_a_member_for_a_name_a_dt_needed_library_on_the_line_defines() {
    let Some(case) = Case::gcc() else { return };
    skip_unless!(case.gcc_lto());
    case.dir.write("s.c", "int f(void) { return 1; }\n");
    case.dir.write("b.c", "int f(void);\nint g(void) { return f() + 10; }\n");
    case.dir.write("a.c", "int f(void) { return 2; }\n");
    case.dir.write(
        "main.c",
        "#include <stdio.h>\nint f(void); int g(void);\n\
         int main(void) { printf(\"%d %d\\n\", f(), g()); return 0; }\n",
    );
    case.build("gcc", &["-shared", "-fPIC", "s.c", "-o", "libS.so"]);
    case.build("gcc", &["-shared", "-fPIC", "b.c", "-L.", "-Wl,--no-as-needed", "-lS", "-o", "libB.so"]);
    case.build("gcc", &["-fPIC", "-c", "a.c", "-o", "a.o"]);
    case.build("ar", &["rcs", "libA.a", "a.o"]);
    case.build("gcc", &["-O2", "-flto", "-c", "main.c", "-o", "main.o"]);
    let expected = "2 12\n";
    let bald = case.reference_then_bald(Probe::GccStdout, "app", &["-flto", "main.o", "-lB", "-lS", "-lA"], expected);
    assert_eq!(bald, expected, "the post-plugin reload loads libA.a(a.o) for `f`");
}

/// Rule (GNU ld 2.44): libraries named only in `DT_NEEDED` are loaded after
/// the plugin has read every symbol, so when the plugin's resolutions are
/// computed no shared library defines `z` and the IR definition is
/// `LDPR_PREVAILING_DEF_IRONLY`: the compiler internalizes it and the
/// program does not export `z`. `gcc -flto main.o -lN libA.a` with IR
/// `main.o` calling `x` and `n`, `libN.so` (`DT_NEEDED libU.so`) defining
/// `n` that calls `u_call`, `libU.so` defining `z` (`5`) and `u_call`
/// calling `z`, and `libA.a` an IR member defining `x` and `z` (`2`): GNU ld
/// leaves `z` out of `.dynsym` and `libU.so`'s call reaches its own `z`,
/// so the program prints `1 50`. LLD 23 (and bald's ld.lld personality)
/// print `1 50` too. Without LTO GNU ld exports `z` (`1 20`) and bald
/// agrees.
#[test]
fn gnu_lto_ir_definition_only_a_dt_needed_library_defines_is_not_exported() {
    let Some(case) = Case::gcc() else { return };
    skip_unless!(case.gcc_lto());
    case.dir.write("u.c", "int z(void) { return 5; }\nint u_call(void) { return z(); }\n");
    case.dir.write("n.c", "int u_call(void);\nint n(void) { return u_call() * 10; }\n");
    case.dir.write("m.c", "int x(void) { return 1; }\nint z(void) { return 2; }\n");
    case.dir.write(
        "main.c",
        "#include <stdio.h>\nint x(void); int n(void);\n\
         int main(void) { printf(\"%d %d\\n\", x(), n()); return 0; }\n",
    );
    case.build("gcc", &["-shared", "-fPIC", "u.c", "-o", "libU.so"]);
    case.build("gcc", &["-shared", "-fPIC", "n.c", "-L.", "-Wl,--no-as-needed", "-lU", "-o", "libN.so"]);
    case.build("gcc", &["-flto", "-fPIC", "-c", "m.c", "-o", "m.o"]);
    case.build("gcc-ar", &["rcs", "libA.a", "m.o"]);
    case.build("gcc", &["-O2", "-flto", "-c", "main.c", "-o", "main.o"]);
    let expected = "1 50\n";
    let bald = case.reference_then_bald(Probe::GccStdout, "app", &["-flto", "-pie", "main.o", "-lN", "-lA"], expected);
    assert_eq!(bald, expected, "the IR definition of `z` stays internal; libU.so keeps its own `z`");
}
