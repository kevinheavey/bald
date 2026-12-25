//! In-place patches must write the scratch link's bytes; a re-placing patch
//! matches it in behaviour only, so the PDB publics, the exports and the
//! programs' output under Wine must agree. The long mode is in
//! `scripts/README.md`.

mod image;
mod pdb;
mod source;

use bald_test_support_verdict::Verdict;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

use bald_test_support_base::bald_executable;
use bald_test_support_drivers::wait_child;
use bald_test_support_pe::pe::PeCommand;
use bald_test_support_relink::exec::{available, checked};
use bald_test_support_relink::session::{Format, LinkRun, Same, Spec, bytes_equal, fuzz, scenario};
use bald_test_support_relink_dialect::Dialect;
use bald_test_support_relink_dialect::Vis;
use bald_test_support_relink_program::edits::Edit;

use image::{Image, Inputs, same_meaning};
use pdb::{image_equal, pdb_equal, pdb_summary, places, same_records};
use source::{DELAYED, LIBRARIES};

const GNU_FLAGS: &[&str] = &["--gc-sections", "--strip-all", "--disable-dynamicbase"];
const FLAGS: &[&str] =
    &["/debug:full", "/opt:ref", "/guard:cf", "/merge:.pdata=.rdata", "/dynamicbase:no", "/opt:ref,noicf"];
/// ARM64 images may not be fixed. Nothing runs them here, so they may be DLLs.
const ARM64_FLAGS: &[&str] =
    &["/debug:full", "/opt:ref", "/guard:cf", "/merge:.pdata=.rdata", "/dll", "/opt:ref,noicf"];

struct Target {
    name: &'static str,
    triple: &'static str,
    /// `llvm-dlltool`'s name for the machine.
    dlltool: &'static str,
    /// Whether Wine runs its programs on x86-64.
    run: bool,
    /// The emulation of a GNU command line; none for lld-link's.
    gnu: Option<&'static str>,
    /// The objects' suffix. Links admit and remove rustc's codegen units,
    /// `.rcgu.o`, where a change of other objects changes the arguments.
    suffix: &'static str,
}

const X64: Target = Target {
    name: "pe x64",
    triple: "x86_64-pc-windows-msvc",
    dlltool: "i386:x86-64",
    run: true,
    gnu: None,
    suffix: "obj",
};
const I386: Target =
    Target { name: "pe i386", triple: "i686-pc-windows-msvc", dlltool: "i386", run: true, gnu: None, suffix: "obj" };
const ARM64: Target = Target {
    name: "pe arm64",
    triple: "aarch64-pc-windows-msvc",
    dlltool: "arm64",
    run: false,
    gnu: None,
    suffix: "obj",
};
const X64_UNITS: Target = Target { name: "pe x64 units", suffix: "rcgu.o", ..X64 };

const GNU_X64: Target = Target {
    name: "pe mingw x64",
    triple: "x86_64-w64-windows-gnu",
    dlltool: "i386:x86-64",
    run: true,
    gnu: Some("i386pep"),
    suffix: "obj",
};
const GNU_I386: Target = Target {
    name: "pe mingw i386",
    triple: "i686-w64-windows-gnu",
    dlltool: "i386",
    run: true,
    gnu: Some("i386pe"),
    suffix: "obj",
};

struct Pe {
    target: &'static Target,
    dialect: Dialect,
    run: bool,
    /// The directory of the Lean checker, if there is one.
    checker: Option<PathBuf>,
}

/// Start Wine once, so that its services do not hold a program's pipes.
fn start_wine() {
    static WINE_STARTUP: bald_par::OnceFlag = bald_par::OnceFlag::new();
    if !cfg!(windows) {
        // Keep one Wine server up between successive fixture runs.
        WINE_STARTUP.call_once(|| {
            let _ = Command::new("wineserver")
                .arg("-p30")
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn();
            // Boot the prefix with detached output before capturing a fixture.
            // Wine services can outlive their first client and inherit its pipes.
            let mut boot = Command::new("wine")
                .args(["cmd", "/c", "exit"])
                .env("WINEDEBUG", "-all")
                .env_remove("TMPDIR")
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()
                .expect("start Wine");
            let status = wait_child(&mut boot, Duration::from_secs(120)).expect("Wine prefix startup timed out");
            assert!(status.success(), "Wine prefix startup failed: {status}");
        });
    }
}

/// The system functions the programs call, with the bytes of arguments that
/// i386 names carry.
const SYSTEM: [(&str, &[(&str, u32)]); 2] = [
    (
        "kernel32",
        &[
            ("GetStdHandle", 4),
            ("WriteFile", 20),
            ("ExitProcess", 4),
            ("LoadLibraryA", 4),
            ("GetProcAddress", 8),
            ("VirtualProtect", 16),
        ],
    ),
    ("ntdll", &[("RtlCaptureStackBackTrace", 16), ("RtlLookupFunctionEntry", 12)]),
];

impl Pe {
    fn new(target: &'static Target) -> Option<Self> {
        let probe = tempfile::tempdir().ok()?;
        let clang = Command::new("clang")
            .arg(format!("--target={}", target.triple))
            .args(["-c", "-x", "c", "-", "-o"])
            .arg(probe.path().join("probe.obj"))
            .stdin(Stdio::null())
            .output()
            .is_ok_and(|o| o.status.success());
        if !clang || !["llvm-lib", "llvm-dlltool", "llvm-rc"].into_iter().all(available) {
            eprintln!("skipping: needs clang for COFF, llvm-lib, llvm-dlltool and llvm-rc");
            return None;
        }
        let run = target.run && (cfg!(windows) || available("wine"));
        let checker = std::env::var_os("BALD_RELINK_FUZZ_LEAN").map(PathBuf::from);
        // Relinks often match a scratch link in behaviour only.
        if !run && checker.is_none() && (target.gnu.is_some() || !available("llvm-pdbutil")) {
            eprintln!("skipping: needs Wine, or llvm-pdbutil for a program with a PDB");
            return None;
        }
        if run {
            start_wine();
        }
        Some(Pe {
            target,
            dialect: Dialect {
                tls: true,
                weak: true,
                // Protected stands for exported: see `source::with_exports`.
                visibilities: &[Vis::Default, Vis::Default, Vis::Protected],
                opt_levels: &["-O1", "-O2", "-Os", "-g"],
                hub_tail: source::RUNTIME,
                call_hook: Some("fuzz_walk"),
                data_hook: None,
                table: None,
                custom_section: Some(".fuzz"),
                imports: &[],
                shapes: true,
                archives: false,
                wasm: None,
                cxx: false,
            },
            run,
            checker,
        })
    }

    /// Whether links write a PDB. Where nothing runs the programs or has the
    /// checker compare them with their inputs, all do, to compare the images by.
    fn debug(&self, spec: &Spec) -> bool {
        let judged = self.run || self.checker.is_some();
        // Only beside /debug does /opt:ref,noicf leave a link to patch.
        let asked = |flags: &[&str]| flags.contains(&"/debug:full") || flags.contains(&"/opt:ref,noicf");
        self.target.gnu.is_none() && (!judged || asked(&spec.flags(self.link_flags())))
    }

    /// What the linker is given besides how to report.
    fn arguments(&self, spec: &Spec, out: &Path, resources: &str) -> Vec<OsString> {
        let mut command = Command::new("");
        let flags = spec.flags(self.link_flags());
        let library = |dll: &&str| spec.aux.join(format!("{dll}.lib"));
        if let Some(emulation) = self.target.gnu {
            command
                .args(["-m", emulation, "--incremental", "-e", if emulation == "i386pe" { "_entry" } else { "entry" }])
                .args(["--subsystem", "console"])
                .args(flags)
                .arg("-o")
                .arg(out.join("prog.exe"))
                .arg(spec.hub)
                .args(spec.objects)
                .args(spec.archive)
                .args(["kernel32", "ntdll"].iter().chain(&LIBRARIES).map(library));
            return command.get_args().map(OsStr::to_owned).collect();
        }
        command.args(["/incremental", "/entry:entry", "/subsystem:console", "/nodefaultlib"]).args(&flags);
        command.path_arg("/out", &out.join("prog.exe"));
        if self.debug(spec) {
            if !flags.contains(&"/debug:full") {
                command.arg("/debug:full");
            }
            command.path_arg("/pdb", &out.join("prog.pdb")).arg("/pdbaltpath:prog.pdb");
        }
        if spec.config.order.is_some() {
            command.arg(format!("/order:@{}", spec.aux.join("order.txt").display()));
        }
        command
            .arg(spec.hub)
            .args(spec.objects)
            .args(spec.archive)
            .args(["kernel32", "ntdll"].iter().map(library))
            .arg(spec.aux.join(resources))
            .args(LIBRARIES.iter().map(library))
            .arg(format!("/delayload:{DELAYED}.dll"));
        command.get_args().map(OsStr::to_owned).collect()
    }

    /// Have the Lean checker, if there is one, compare a program with its inputs.
    fn verify(&self, image: &Path, spec: &Spec) -> Result<(), String> {
        let Some(checker) = &self.checker else { return Ok(()) };
        // It does not know control-flow guard.
        if spec.flags(self.link_flags()).contains(&"/guard:cf") {
            return Ok(());
        }
        let linker = if self.target.gnu.is_some() {
            // Bald follows GNU ld and Microsoft's linker unless it has LLD's names.
            "ld"
        } else {
            // It reads resources only from objects. Linkers convert them too.
            let mut convert = Command::new("llvm-cvtres");
            convert.arg(format!(
                "/machine:{}",
                if self.target.dlltool == "i386:x86-64" { "x64" } else { self.target.dlltool }
            ));
            convert.path_arg("/out", &spec.aux.join("units.obj")).arg(spec.aux.join("units.res"));
            checked(&mut convert, 60)?;
            "link"
        };
        let mut command = Command::new(checker.join("PeLinkMeaningReplay"));
        command.arg(image).arg(linker).args(self.arguments(spec, image.parent().unwrap(), "units.obj"));
        let report = checked(&mut command, 300).map_err(|e| format!("{e}\n{command:?}"))?;
        if !report.contains(" 0 lost exception rows") {
            return Err(format!("{} lost exception rows: {report}\n{command:?}", image.display()));
        }
        Ok(())
    }

    fn clang(&self) -> Command {
        let mut command = Command::new("clang");
        command.arg(format!("--target={}", self.target.triple)).args([
            "-c",
            "-fno-builtin",
            "-Wno-ignored-attributes",
            "-Wno-unknown-attributes",
        ]);
        command
    }
}

impl Format for Pe {
    fn name(&self) -> String {
        self.target.name.into()
    }

    fn dialect(&self) -> &Dialect {
        &self.dialect
    }

    fn object_suffix(&self) -> &'static str {
        self.target.suffix
    }

    fn archive_name(&self) -> &'static str {
        "fuzz.lib"
    }

    fn setup(&self, dir: &Path) -> Result<(), String> {
        let i386 = self.target.dlltool == "i386";
        let write = |path: &Path, text: &str| std::fs::write(path, text).map_err(|e| e.to_string());
        for (dll, functions) in SYSTEM {
            let names = functions
                .iter()
                .map(|(name, size)| if i386 { format!("{name}@{size}\n") } else { format!("{name}\n") });
            let def = dir.join(format!("aux/{dll}.def"));
            write(&def, &format!("LIBRARY {dll}.dll\nEXPORTS\n{}", names.collect::<String>()))?;
            checked(
                Command::new("llvm-dlltool")
                    .args(["-k", "-m", self.target.dlltool, "-d"])
                    .arg(&def)
                    .arg("-l")
                    .arg(dir.join(format!("aux/{dll}.lib"))),
                60,
            )?;
        }
        for dll in LIBRARIES {
            let path = |suffix: &str| dir.join(format!("aux/{dll}.{suffix}"));
            write(&path("c"), &source::library_source(dll))?;
            checked(self.clang().arg("-O1").arg(path("c")).arg("-o").arg(path("obj")), 60)?;
            let mut link = Command::new(bald_executable());
            link.arg("--no-fork").env("BALD_CACHE", "0");
            if let Some(emulation) = self.target.gnu {
                link.args(["-m", emulation, "--shared", "-e", "0", "-o"]).arg(path("dll"));
                link.arg("--out-implib").arg(path("lib"));
            } else {
                link.args(["/dll", "/noentry", "/nodefaultlib"]);
                link.path_arg("/out", &path("dll")).path_arg("/implib", &path("lib"));
            }
            link.arg(path("obj"));
            checked(&mut link, 60)?;
            for out in ["live", "scratch"] {
                std::fs::copy(path("dll"), dir.join(format!("{out}/{dll}.dll"))).map_err(|e| e.to_string())?;
            }
        }
        Ok(())
    }

    fn compile(&self, source: &Path, object: &Path, flags: &[&str]) -> Result<(), String> {
        let mut command = self.clang();
        for flag in flags {
            match *flag {
                "-g" if self.target.gnu.is_some() => command.args(["-O0", "-g"]),
                "-g" => command.args(["-O0", "-g", "-gcodeview"]),
                flag => command.arg(flag),
            };
        }
        let text = std::fs::read_to_string(source).map_err(|e| e.to_string())?;
        let mut source = source.to_owned();
        if text.starts_with("/* unit") {
            source.set_extension("pe.c");
            let gnu = self.target.gnu.is_some();
            let prefix = if self.target.dlltool == "i386" { "_" } else { "" };
            let text = source::with_exports(&source::with_imports(&text, gnu), gnu, prefix);
            std::fs::write(&source, text).map_err(|e| e.to_string())?;
        }
        checked(command.arg(source).arg("-o").arg(object), 120).map(drop)
    }

    fn archive(&self, archive: &Path, members: &[PathBuf]) -> Result<(), String> {
        checked(Command::new("llvm-lib").path_arg("/out", archive).args(members), 60).map(drop)
    }

    fn link_flags(&self) -> &[&'static str] {
        match self.target.gnu {
            Some(_) => GNU_FLAGS,
            None if self.target.dlltool == "arm64" => ARM64_FLAGS,
            None => FLAGS,
        }
    }

    fn has_order(&self) -> bool {
        self.target.gnu.is_none()
    }

    fn write_aux(&self, spec: &Spec) -> Result<(), String> {
        if let Some(names) = spec.ordered_functions() {
            let path = spec.aux.join("order.txt");
            let text = names.join("\n") + "\n";
            bald_test_support_base::fs::write_if_changed(&path, &text).map_err(|e| e.to_string())?;
        }
        if self.target.gnu.is_none() {
            // A resource for each unit, so that edits add and remove some.
            let (script, compiled) = (spec.aux.join("units.rc"), spec.aux.join("units.res"));
            let units = spec.program.units.iter().map(|unit| unit.id);
            let text: String = units.map(source::resource).collect();
            if !std::fs::read_to_string(&script).is_ok_and(|old| old == text) {
                std::fs::write(&script, text).map_err(|e| e.to_string())?;
                checked(Command::new("llvm-rc").arg("/fo").arg(compiled).arg(script), 60)?;
            }
        }
        Ok(())
    }

    fn link(&self, spec: &Spec, out: &Path, cache: bool) -> LinkRun {
        let mut command = Command::new(bald_executable());
        if cache {
            command.env_remove("BALD_CACHE");
        } else {
            command.env("BALD_CACHE", "0");
        }
        command.args(["--no-fork", "--stats"]).args(self.arguments(spec, out, "units.res"));
        let mut run = LinkRun::default();
        run.run(&mut command);
        run.outputs.push("prog.exe".into());
        if self.debug(spec) {
            run.outputs.push("prog.pdb".into());
        }
        // The import library of an image with exports.
        if self.target.gnu.is_none() && out.join("prog.lib").exists() {
            run.outputs.push("prog.lib".into());
        }
        run
    }

    fn compare(
        &self,
        live: &Path,
        scratch: &Path,
        verdicts: &[Verdict],
        diverged: bool,
        spec: &Spec,
    ) -> Result<Same, String> {
        if live.extension().is_some_and(|e| e == "exe") {
            self.verify(live, spec).map_err(|e| match self.verify(scratch, spec) {
                Ok(()) => format!("{e}\nThe checker accepts the scratch link."),
                Err(_) => format!("{e}\nThe checker refuses the scratch link too."),
            })?;
        }
        if live.extension().is_some_and(|e| e == "lib") {
            return bytes_equal(live, scratch).map(|()| Same::Bytes);
        }
        let bytes = if live.extension().is_some_and(|e| e == "pdb") {
            pdb_equal(live, scratch)
        } else {
            image_equal(live, scratch)
        };
        let replaced = diverged || verdicts.contains(&Verdict::Replace);
        // Tail reserves grow for objects patches touched, so a full link
        // with a history lays sections out differently from a scratch one;
        // within one layout, bytes must agree. (The session tells of the
        // links after it: they find the outputs `diverged`.)
        let relaid = bytes.is_err()
            && verdicts.iter().all(|v| *v == Verdict::Full)
            && section_table(&live.with_extension("exe"))? != section_table(&scratch.with_extension("exe"))?;
        if bytes.is_ok() || !(replaced || relaid) {
            return bytes.map(|()| Same::Bytes);
        }
        // The scratch link's records, and (in `run`) the same behaviour.
        let collects = spec.flags(self.link_flags()).contains(&"/opt:ref,noicf");
        if live.extension().is_some_and(|e| e == "pdb") && available("llvm-pdbutil") {
            let (a, b) = (pdb_summary(live)?, pdb_summary(scratch)?);
            same_records(&a, &b, collects).map_err(|e| format!("{}: {e}", live.display()))?;
        }
        if live.extension().is_some_and(|e| e == "exe") {
            let (a, b) = (exported_names(live)?, exported_names(scratch)?);
            if a != b {
                return Err(format!("{} exports {a:?}, not {b:?}", live.display()));
            }
            let (a, b) = (resources(live)?, resources(scratch)?);
            if a != b {
                return Err(format!("{} holds the resources {a:#?}, not {b:#?}", live.display()));
            }
            if self.debug(spec) && available("llvm-pdbutil") {
                let image = |path: &Path| Image::read(path, places(&path.with_extension("pdb"))?);
                let mut inputs = Inputs::new(spec.hub.parent().unwrap());
                same_meaning(&image(live)?, &image(scratch)?, &mut inputs, collects)
                    .map_err(|e| format!("{}: {e}", live.display()))?;
            }
        }
        Ok(Same::Behaviour)
    }

    /// lld-link, and Bald as it, take one weak definition of a name.
    fn weak_clash(&self) -> bool {
        self.target.gnu.is_none()
    }

    fn unrun(&self) -> Option<&'static str> {
        // `Pe::new` leaves out hosts with neither.
        Some(match self.checker {
            Some(_) => "the Lean checker compares the image with its inputs",
            None => "the parts of the image, which its PDB places, are compared by what they refer to",
        })
    }

    fn run(&self, out: &Path) -> Option<Result<String, String>> {
        if !self.run {
            return None;
        }
        let exe = out.join("prog.exe");
        let mut command = if cfg!(windows) {
            Command::new(&exe)
        } else {
            let mut command = Command::new("wine");
            // Wine 9.0 aborts at start-up when TMPDIR is set.
            command.arg(&exe).env("WINEDEBUG", "-all").env_remove("TMPDIR");
            command
        };
        Some(checked(&mut command, 120))
    }
}

/// Each section's name, address and sizes.
fn section_table(image: &Path) -> Result<Vec<String>, String> {
    let text = checked(Command::new("llvm-readobj").arg("--sections").arg(image), 60)?;
    Ok(text
        .lines()
        .map(str::trim)
        .filter(|l| ["Name:", "VirtualSize:", "VirtualAddress:", "RawDataSize:"].iter().any(|k| l.starts_with(k)))
        .map(str::to_owned)
        .collect())
}

/// The names an image exports.
fn exported_names(image: &Path) -> Result<Vec<String>, String> {
    let text = checked(Command::new("llvm-readobj").arg("--coff-exports").arg(image), 60)?;
    let mut names: Vec<String> =
        text.lines().filter_map(|l| l.trim().strip_prefix("Name: ")).map(str::to_owned).collect();
    names.sort();
    Ok(names)
}

/// The tree and the bytes of an image's resources, without their places.
fn resources(image: &Path) -> Result<Vec<String>, String> {
    let text = checked(Command::new("llvm-readobj").arg("--coff-resources").arg(image), 60)?;
    let placed = |line: &&str| ["File:", "Base Table Address:", "DataRVA:"].iter().any(|key| line.starts_with(key));
    Ok(text.lines().map(str::trim).filter(|line| !placed(line)).map(str::to_owned).collect())
}

fn check(target: &'static Target) {
    if let Some(pe) = Pe::new(target) {
        fuzz(&pe, 2, 10);
    }
}

#[test]
fn pe_relinks_match_scratch_links() {
    check(&X64);
}

#[test]
fn pe_codegen_unit_relinks_match_scratch_links() {
    check(&X64_UNITS);
}

#[test]
fn pe_i386_relinks_match_scratch_links() {
    check(&I386);
}

/// Exports come and go, then exported functions grow and move without a
/// change of the exports.
const EXPORTS: &[Edit] = &[
    // /debug:full and /dll: only a DLL's patches write exports anew.
    Edit::LinkFlag(0),
    Edit::LinkFlag(4),
    Edit::Visibility(0, 0),
    Edit::Visibility(1, 0),
    Edit::Visibility(0, 2),
    Edit::Visibility(1, 2),
    Edit::Visibility(0, 0),
    Edit::Visibility(1, 0),
    Edit::Wide(0),
    Edit::Wide(1),
    Edit::Wide(0),
    Edit::Wide(1),
];

/// Functions take their types to other units.
const TYPES: &[Edit] = &[
    // /debug:full
    Edit::LinkFlag(0),
    Edit::MoveFunc(0, 0),
    Edit::MoveFunc(1, 0),
    Edit::MoveFunc(0, 1),
    Edit::MoveFunc(1, 1),
    Edit::Wide(0),
];

#[test]
fn pe_export_and_type_histories_match_scratch_links() {
    for (target, seeds, edits) in [(&ARM64, [304, 306], EXPORTS), (&X64, [305, 308], TYPES)] {
        if let Some(pe) = Pe::new(target) {
            for seed in seeds {
                eprintln!("{:?}", scenario(&pe, seed, edits));
            }
        }
    }
}

#[test]
fn pe_mingw_relinks_match_scratch_links() {
    check(&GNU_X64);
}

#[test]
fn pe_mingw_i386_relinks_match_scratch_links() {
    check(&GNU_I386);
}

#[test]
fn pe_arm64_relinks_match_scratch_links() {
    check(&ARM64);
}

/// The comparison by parts is not vacuous: one branch to another function is a
/// difference, though every byte is where it was.
#[test]
fn comparison_by_parts_sees_a_misdirected_call() {
    let Some(pe) = Pe::new(&ARM64) else { return };
    // (The Lean checker alone lets it run without.)
    if !available("llvm-pdbutil") {
        eprintln!("skipping: needs llvm-pdbutil");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let path = |name: &str| dir.path().join(name);
    std::fs::write(
        path("a.c"),
        "__declspec(noinline) int f(int x) { return x + 1; }\n\
         __declspec(noinline) int g(int x) { return x + 2; }\n\
         int entry(int x) { return f(x) * 3; }\n",
    )
    .unwrap();
    pe.compile(&path("a.c"), &path("a.obj"), &["-O1"]).unwrap();
    let mut link = Command::new(bald_executable());
    link.args(["--no-fork", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/debug:full"]);
    link.path_arg("/out", &path("a.exe")).path_arg("/pdb", &path("a.pdb")).arg(path("a.obj")).env("BALD_CACHE", "0");
    checked(&mut link, 60).unwrap();
    let read = |image: &str| Image::read(&path(image), places(&path("a.pdb")).unwrap()).unwrap();
    let mut bytes = std::fs::read(path("a.exe")).unwrap();
    same_meaning(&read("a.exe"), &read("a.exe"), &mut Inputs::new(dir.path()), false).unwrap();
    // The one `bl`, to `f`: aim it one instruction on.
    let call = bytes.as_chunks::<4>().0.iter().position(|word| word[3] >> 2 == 0x25).unwrap() * 4;
    let word = u32::from_le_bytes(bytes[call..call + 4].try_into().unwrap());
    let aimed = word & 0xfc00_0000 | (word + 1) & 0x03ff_ffff;
    bytes[call..call + 4].copy_from_slice(&aimed.to_le_bytes());
    std::fs::write(path("b.exe"), bytes).unwrap();
    same_meaning(&read("b.exe"), &read("a.exe"), &mut Inputs::new(dir.path()), false).unwrap_err();
}

const SCENARIO: &[Edit] = &[
    Edit::BodyConstant(0, 0),
    Edit::DataValues(0, 0),
    Edit::BodyResize(0, 0),
    Edit::BodyResize(1, 0),
    Edit::AddFunc(0),
    Edit::Rewire(0, 0),
    Edit::RemoveFunc(1, 0),
    Edit::AddGlobal(1),
    Edit::GlobalResize(0, 0),
    Edit::ToggleArchive(1),
    Edit::BodyConstant(1, 0),
    Edit::Touch(0),
    Edit::Racy(0, 0),
    Edit::ToggleSymlink(0),
    Edit::BodyConstant(0, 0),
    Edit::Revert(0),
    Edit::LinkFlag(0),
    Edit::BodyResize(0, 0),
    Edit::Order,
    Edit::BodyResize(0, 1),
    Edit::AddUnit,
    Edit::ReorderUnits,
    Edit::RemoveUnit(0),
];

#[test]
fn pe_scenarios_match_scratch_links() {
    for target in [&X64, &ARM64] {
        if let Some(pe) = Pe::new(target) {
            eprintln!("{:?}", scenario(&pe, 301, SCENARIO));
        }
    }
}
