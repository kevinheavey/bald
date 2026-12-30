use super::{link_log, pdbutil};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_drivers::write_fixture;
use bald_test_support_lto::{cache_snapshot, helper::helper_for_library};
use bald_test_support_pe::pe::{
    P, PeCommand, assert_runs_42, pdb_streams_without_invocation, pe_command, pe_section, pe_section_bytes, readobj,
    run, run_err, tools,
};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

fn library() -> Option<PathBuf> {
    if !tools() {
        return None;
    }
    let paths = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&paths) {
        for name in ["LTO.dll", "../lib/libLTO.dylib", "../lib/libLTO.so", "libLTO.so"] {
            let p = dir.join(name);
            if p.is_file() {
                return with_helper(p);
            }
        }
    }
    for dir in std::env::split_paths(&paths) {
        let clang = dir.join(if cfg!(windows) { "clang.exe" } else { "clang" });
        if let Ok(real) = clang.canonicalize()
            && let Some(bin) = real.parent()
        {
            for name in ["LTO.dll", "../lib/libLTO.so", "../lib/libLTO.dylib"] {
                let p = bin.join(name);
                if p.is_file() {
                    return with_helper(p);
                }
            }
        }
    }
    assert!(std::env::var_os("BALD_REQUIRE_PE_LTO").is_none(), "required compiler libLTO unavailable");
    eprintln!("skipping: PE LTO: no compiler libLTO on PATH");
    None
}
/// `library`, once bald can find a helper for it.
fn with_helper(library: PathBuf) -> Option<PathBuf> {
    let bald = Path::new(env!("CARGO_BIN_EXE_bald"));
    if helper_for_library(bald, &library) {
        return Some(library);
    }
    assert!(std::env::var_os("BALD_REQUIRE_PE_LTO").is_none(), "required native LTO helper unavailable");
    None
}
fn cc(t: &P, stem: &str, source: &str, target: &str, mode: &str) -> PathBuf {
    t.cc_flags(target, &format!("{stem}.c"), source, &[mode, "-O2", "-g", "-gcodeview", "-fno-stack-protector"])
}
fn archive(t: &P, stem: &str, objects: &[&Path], thin: bool) -> PathBuf {
    let path = t.path(&format!("{stem}.lib"));
    run(Command::new("llvm-ar").arg(if thin { "crsT" } else { "crs" }).arg(&path).args(objects));
    path
}
fn command(t: &P, library: &Path, machine: &str) -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_bald"));
    c.args([
        "--no-fork",
        "/entry:entry",
        "/nodefaultlib",
        "/subsystem:console",
        "/debug:full",
        "/incremental",
        "--stats",
        "--lto-library",
    ])
    .arg(library)
    .arg(format!("/machine:{machine}"))
    .path_arg("/out", &t.path("app.exe"))
    .path_arg("/pdb", &t.path("app.pdb"));
    c
}
fn disassemble(path: &Path) -> String {
    run(Command::new("llvm-objdump").arg("-d").arg(path))
}

/// `--exclude-libs` meets bitcode definitions, as GNU ld's export filter
/// does, in the objects code generation made, which no archive holds: an
/// excluded archive's bitcode is exported like the rest (GCC's LTO plugin
/// and GNU ld do the same), and `--exclude-symbols` still filters by name.
#[test]
fn excluded_bitcode_archives_export_as_gnu_ld_does() {
    let Some(lto) = library() else { return };
    let t = P::new();
    let main = t.cc("main.c", "int helper(void); int entry(void) { return helper(); }");
    let helper = cc(
        &t,
        "helper",
        "int helper(void) { return 42; } int unused(void) { return 7; }",
        "x86_64-pc-windows-msvc",
        "-flto",
    );
    for thin in [false, true] {
        let lib = archive(&t, if thin { "thin" } else { "regular" }, &[&helper], thin);
        let exports = |extra: &[&str]| {
            run(command(&t, &lto, "x64").args(["/dll", "--export-all-symbols"]).args(extra).arg(&main).arg(&lib));
            let table = readobj(&["--coff-exports"], &t.path("app.exe"));
            let mut names: Vec<String> =
                table.lines().filter_map(|line| line.trim().strip_prefix("Name: ")).map(str::to_owned).collect();
            names.sort();
            names
        };
        assert_eq!(exports(&["--exclude-libs=ALL"]), ["entry", "helper", "unused"]);
        assert_eq!(exports(&["--exclude-symbols=helper"]), ["entry", "unused"]);
    }
}

#[test]
fn full_and_thin_bitcode_link_mixed_archives_and_preserve_exports() {
    let Some(library) = library() else {
        return;
    };
    for (target, machine, immediate) in
        [("x86_64-pc-windows-msvc", "x64", "$0x2a"), ("aarch64-pc-windows-msvc", "arm64", "#0x2a")]
    {
        for (mode, thin_archive) in [("-flto", false), ("-flto=thin", true)] {
            let t = P::new();
            let entry = cc(
                &t,
                "entry",
                "extern int helper(void); __declspec(dllexport) int entry(void){return helper();}",
                target,
                mode,
            );
            let helper = cc(
                &t,
                "helper",
                "extern int native(void); int helper(void){return native()+22;} int kept(void){return 7;}",
                target,
                mode,
            );
            let native = cc(&t, "native", "int native(void){return 20;}", target, "-fno-lto");
            let dead = cc(&t, "dead", "extern int missing(void); int entry(void){return missing();}", target, mode);
            let lib = archive(&t, "mixed", &[&helper, &native, &dead], thin_archive);
            let mut c = command(&t, &library, machine);
            c.args(["/export:kept_alias=kept", "/include:kept"]).arg(&entry).arg(&lib);
            let cold = link_log(&mut c);
            assert!(cold.contains("pe-lto"), "{cold}");
            let exports = readobj(&["--coff-exports"], &t.path("app.exe"));
            for symbol in ["entry", "kept_alias"] {
                assert!(exports.contains(symbol), "{exports}");
            }
            let pdb = pdbutil(&["dump", "-symbols", "-l"], &t.path("app.pdb"));
            assert!(pdb.contains("helper.c"), "{pdb}");
            let warm = link_log(&mut c);
            assert!(warm.contains("null-link"), "{warm}");
            if machine == "x64"
                && let Some(mut runner) = pe_command(&t.path("app.exe"))
            {
                assert_eq!(runner.status().unwrap().code(), Some(42));
            }
            // A thin archive member is tracked independently of its envelope.
            cc(
                &t,
                "helper",
                "extern int native(void); int helper(void){return native()+23;} int kept(void){return 7;}",
                target,
                mode,
            );
            if !thin_archive {
                archive(&t, "mixed", &[&helper, &native, &dead], false);
            }
            let changed = link_log(&mut c);
            assert!(changed.contains("pe-lto"), "{machine} {mode}: {changed}");
            if machine == "x64"
                && let Some(mut runner) = pe_command(&t.path("app.exe"))
            {
                assert_eq!(runner.status().unwrap().code(), Some(43));
            }
            let changed_image = fs::read(t.path("app.exe")).unwrap();
            let changed_pdb = fs::read(t.path("app.pdb")).unwrap();
            run(c.env("BALD_CACHE", "0"));
            for (kind, changed) in [("exe", changed_image), ("pdb", changed_pdb)] {
                let fresh = fs::read(t.path(&format!("app.{kind}"))).unwrap();
                assert!(
                    changed == fresh,
                    "{machine} {mode}: {kind} differs from fresh output at {:?} (sizes {} / {})",
                    changed.iter().zip(&fresh).position(|(a, b)| a != b),
                    changed.len(),
                    fresh.len()
                );
            }
            // A source that used to be IR can become native COFF without
            // changing the thin archive itself. Its old imported code must go.
            c.env_remove("BALD_CACHE");
            run(&mut c);
            cc(
                &t,
                "helper",
                "extern int native(void); int helper(void){return native()+24;} int kept(void){return 7;}",
                target,
                "-fno-lto",
            );
            if !thin_archive {
                archive(&t, "mixed", &[&helper, &native, &dead], false);
            }
            let switched = link_log(&mut c);
            assert!(switched.contains("pe-lto"), "{machine} IR-to-native: {switched}");
            let switched_image = fs::read(t.path("app.exe")).unwrap();
            let switched_pdb = fs::read(t.path("app.pdb")).unwrap();
            run(c.env("BALD_CACHE", "0"));
            assert!(switched_image == fs::read(t.path("app.exe")).unwrap(), "IR-to-native image differs from fresh");
            assert!(switched_pdb == fs::read(t.path("app.pdb")).unwrap(), "IR-to-native PDB differs from fresh");
            // Two IR modules really optimize together: the call disappears.
            let constant = cc(&t, "constant", "int helper(void){return 42;}", target, mode);
            run(command(&t, &library, machine).arg(&entry).arg(&constant));
            let asm = disassemble(&t.path("app.exe"));
            assert!(asm.contains(immediate), "{asm}");
            assert!(!asm.contains("callq") && !asm.contains("\tbl\t"), "cross-module call survived: {asm}");
        }
    }
}

#[test]
fn lto_discovers_codegen_runtime_bitcode_and_default_libraries() {
    let Some(library) = library() else {
        return;
    };
    for (entry_mode, runtime_mode) in [("-flto", "-flto"), ("-flto=thin", "-flto=thin"), ("-flto=thin", "-flto")] {
        let t = P::new();
        let target = "x86_64-pc-windows-msvc";
        // Plain compiler defaults: mixed full/ThinLTO inputs differ in
        // EnableSplitLTOUnit.
        let compile = |stem: &str, source: &str, mode: &str| {
            t.cc_flags(target, &format!("{stem}.c"), source, &[mode, "-O2", "-g", "-gcodeview"])
        };
        let entry = compile(
            "entry",
            "#pragma comment(lib, \"runtime\")\n__declspec(dllexport) void entry(void*d,void*s,unsigned long long n){__builtin_memcpy(d,s,n);}",
            entry_mode,
        );
        let runtime = compile(
            "runtime",
            "void* memcpy(void*d,const void*s,unsigned long long n){volatile char *a=d;const volatile char *b=s;for(unsigned long long i=0;i<n;++i)a[i]=b[i];return d;}",
            runtime_mode,
        );
        let other = compile("other", "int anchor(void) { return 0; }", entry_mode);
        archive(&t, "runtime", &[&runtime], false);
        // Runtime discovery can select the pragma's bitcode memcpy member
        // before code generation, or after lowering llvm.memcpy.
        let log = link_log(
            Command::new(env!("CARGO_BIN_EXE_bald"))
                .args([
                    "-flavor",
                    "link",
                    "--no-fork",
                    "/machine:x64",
                    "/entry:entry",
                    "/subsystem:console",
                    "--stats",
                    "--lto-O1",
                    "--lto-library",
                ])
                .arg(&library)
                .path_arg("/libpath", t.dir.path())
                .path_arg("/out", &t.path("runtime-app.exe"))
                .arg(entry)
                .arg(other),
        );
        assert!(log.contains("pe-lto:"), "{log}");
    }
}

/// Code generation renumbers the link's symbol names. A library a member's
/// directive names was then searched under the old numbers, so native code
/// lost the definitions only that library has.
#[test]
fn a_members_default_library_serves_native_objects_beside_bitcode() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let object = |stem: &str, source: &str, mode: &str| cc(&t, stem, source, "x86_64-pc-windows-msvc", mode);
    let start = object(
        "start",
        "#pragma comment(lib, \"system\")\nint main(void); int entry(void){return main();}",
        "-fno-lto",
    );
    let system = object("system", "int system_call(int a){return a+40;}", "-fno-lto");
    archive(&t, "startup", &[&start], false);
    archive(&t, "system", &[&system], false);
    let native = object("native", "int system_call(int); int native(void){return system_call(2);}", "-fno-lto");
    for mode in ["-flto", "-flto=thin"] {
        let main = object("main", "int native(void); int main(void){return native();}", mode);
        run(Command::new(env!("CARGO_BIN_EXE_bald"))
            .args(["-flavor", "link", "--no-fork", "/entry:entry", "/subsystem:console", "--lto-library"])
            .arg(&library)
            .path_arg("/libpath", t.dir.path())
            .path_arg("/out", &t.path("app.exe"))
            .arg(main)
            .arg(&native)
            .arg(t.path("startup.lib")));
        assert_runs_42(&t.path("app.exe"));
    }
}

#[test]
fn lto_deduplicates_paths_and_rejects_wrong_targets_and_missing_libraries() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let target = "x86_64-pc-windows-msvc";
    let input = cc(&t, "entry", "int entry(void){return 42;}", target, "-flto");
    run(command(&t, &library, "x64").arg(&input).arg(&input));
    run(bald_test_support_lld::reference_lld(bald_test_support_lld::Flavor::LldLink)
        .args(["/entry:entry", "/subsystem:console", "/nodefaultlib"])
        .path_arg("/out", &t.path("duplicate-reference.exe"))
        .arg(&input)
        .arg(&input));
    run_err(command(&t, &t.path("missing-library"), "x64").arg(&input));
    let wrong = cc(&t, "wrong", "int entry(void){return 42;}", "x86_64-unknown-linux-gnu", "-flto");
    let wrong = run_err(command(&t, &library, "x64").arg(wrong));
    assert!(wrong.contains("not PE/COFF"), "{wrong}");
}

#[test]
fn native_definitions_override_weak_bitcode_and_library_discovery_works() {
    let Some(_) = library() else {
        return;
    };
    for (weak_mode, strong_mode) in [("-flto", "-fno-lto"), ("-flto=thin", "-flto"), ("-flto", "-flto=thin")] {
        let t = P::new();
        let target = "x86_64-pc-windows-msvc";
        let weak = cc(
            &t,
            "weak",
            "__attribute__((weak)) int choose(void){return 7;} __declspec(dllexport) int entry(void){return choose();}",
            target,
            weak_mode,
        );
        let native = cc(&t, "native", "int choose(void){return 42;}", target, strong_mode);
        let mut c = Command::new(env!("CARGO_BIN_EXE_bald"));
        c.args([
            "--no-fork",
            "/machine:x64",
            "/entry:entry",
            "/subsystem:console",
            "/nodefaultlib",
            "/opt:noref",
            "/incremental",
            "--stats",
        ])
        .path_arg("/out", &t.path("app.exe"))
        .arg(weak)
        .arg(native)
        .env("BALD_CACHE", t.path("cache"));
        run(&mut c);
        let asm = disassemble(&t.path("app.exe"));
        let native = asm.lines().find(|line| line.contains("$0x2a")).unwrap();
        let address = native.trim().split(':').next().unwrap();
        let entry = asm.split("<entry>:").nth(1).unwrap();
        assert!(
            entry.contains(&format!("0x{address}")) || entry.contains("$0x2a"),
            "entry does not use the native override: {asm}"
        );
        let warm = link_log(&mut c);
        assert!(warm.contains("null-link"), "{warm}");
        assert_runs_42(&t.path("app.exe"));
    }
}

#[test]
fn thinlto_cache_reuses_objects_across_parallel_and_edited_links() {
    let Some(library) = library() else {
        return;
    };
    for mixed in [false, true] {
        let t = P::new();
        let changing_mode = if mixed { "-flto" } else { "-flto=thin" };
        let target = "x86_64-pc-windows-msvc";
        let root = cc(
            &t,
            "root",
            "int changing(void), stable(void); int entry(void) { return changing() + stable(); }",
            target,
            "-flto=thin",
        );
        let changing = cc(
            &t,
            "changing",
            "int from_thin(void); __declspec(noinline) int changing(void) { return from_thin() + 1; }",
            target,
            changing_mode,
        );
        let stable = cc(
            &t,
            "stable",
            "int from_thin(void) { return 20; } __declspec(noinline) int stable(void) { return 20; }",
            target,
            "-flto=thin",
        );
        let cache = t.path("thin-cache");
        let mut c = command(&t, &library, "x64");
        c.args([&root, &changing, &stable]).path_arg("/lldltocache", &cache).env("BALD_CACHE", "0");
        run(c.arg("--threads=1"));
        let cold = cache_snapshot(&cache);
        assert_eq!(cold.len(), if mixed { 2 } else { 3 }, "ThinLTO must cache separate module objects");
        let first = fs::read(t.path("app.exe")).unwrap();
        run(c.arg("--threads=4"));
        assert_eq!(cache_snapshot(&cache), cold, "warm link must reuse backend objects");
        assert_eq!(fs::read(t.path("app.exe")).unwrap(), first);
        cc(
            &t,
            "changing",
            "int from_thin(void); __declspec(noinline) int changing(void) { return from_thin() + 2; }",
            target,
            changing_mode,
        );
        run(&mut c);
        let edited = fs::read(t.path("app.exe")).unwrap();
        assert_ne!(edited, first);
        let warm = cache_snapshot(&cache);
        if mixed {
            assert_eq!(warm, cold, "editing full-LTO code must reuse the ThinLTO objects");
        } else {
            assert!(warm.len() > cold.len() && warm.len() < cold.len() * 2);
        }
        assert!(
            cold.iter().any(|(key, old)| warm.get(key) == Some(old)),
            "unaffected backend objects should survive an edit"
        );
        let pdb = fs::read(t.path("app.pdb")).unwrap();
        fs::remove_dir_all(&cache).unwrap();
        run(&mut c);
        assert_eq!(fs::read(t.path("app.exe")).unwrap(), edited);
        assert_eq!(fs::read(t.path("app.pdb")).unwrap(), pdb);
        // Cache location and cache absence cannot alter CodeView object names,
        // the PE's GUID, or any PDB bytes. The checks above only compare cache
        // misses and hits with the same cache location.
        let mut fresh = command(&t, &library, "x64");
        fresh.args([&root, &changing, &stable]).arg("--threads=4").env("BALD_CACHE", "0");
        let other_cache = t.path("other-thin-cache");
        for cache_dir in [None, Some(&other_cache)] {
            if let Some(cache_dir) = cache_dir {
                fresh.path_arg("/lldltocache", cache_dir);
            }
            run(&mut fresh);
            for (kind, expected) in [("exe", &edited), ("pdb", &pdb)] {
                let actual = fs::read(t.path(&format!("app.{kind}"))).unwrap();
                if kind == "pdb" {
                    // The linker module faithfully records the changed cache
                    // arguments. Every other PDB stream must remain identical.
                    assert_ne!(*expected, actual, "different invocation must retain its PDB command line");
                    assert_eq!(
                        pdb_streams_without_invocation(expected),
                        pdb_streams_without_invocation(&actual),
                        "mixed={mixed} cache={cache_dir:?}"
                    );
                } else {
                    assert_eq!(*expected, actual, "mixed={mixed} cache={cache_dir:?}: {kind}");
                }
            }
        }
        assert_eq!(cache_snapshot(&other_cache).len(), if mixed { 2 } else { 3 });
        // Identical arguments keep linker provenance identical too. This pair
        // compares complete EXE and PDB bytes with and without a real cache.
        let automatic_cache = t.cache_dir("app.exe").join("app.exe.bald-cache.thinlto");
        assert!(!automatic_cache.exists());
        let mut automatic = command(&t, &library, "x64");
        automatic.args([&root, &changing, &stable]).arg("--threads=4").env_remove("BALD_CACHE");
        run(&mut automatic);
        assert_eq!(cache_snapshot(&automatic_cache).len(), if mixed { 2 } else { 3 });
        let automatic_image = fs::read(t.path("app.exe")).unwrap();
        let automatic_pdb = fs::read(t.path("app.pdb")).unwrap();
        run(automatic.env("BALD_CACHE", "0"));
        assert_eq!(automatic_image, fs::read(t.path("app.exe")).unwrap(), "same-argv cached/fresh EXE");
        assert_eq!(automatic_pdb, fs::read(t.path("app.pdb")).unwrap(), "same-argv cached/fresh PDB");
        assert_runs_42(&t.path("app.exe"));
        let invalid = write_fixture(t.path("cache-is-a-file"), b"keep me");
        let failed = run_err(c.path_arg("/lldltocache", &invalid));
        assert!(failed.contains("ThinLTO cache"), "{failed}");
        assert_eq!(fs::read(invalid).unwrap(), b"keep me");
    }
}

/// A weak definition in bitcode after a library does not keep out the member
/// that a reference queued: lld-link lets the member's strong one replace it.
/// Native objects, whose weak definitions are weak externals, do the same.
#[test]
fn a_later_weak_bitcode_definition_does_not_cancel_a_queued_member() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let target = "x86_64-pc-windows-msvc";
    let entry = cc(&t, "entry", "int choose(void); int entry(void){return choose();}", target, "-fno-lto");
    let member = cc(&t, "member", "int choose(void){return 42;}", target, "-fno-lto");
    let members = archive(&t, "members", &[&member], false);
    for mode in ["-fno-lto", "-flto", "-flto=thin"] {
        let weak = cc(&t, "weak", "__attribute__((weak)) int choose(void){return 7;}", target, mode);
        for inputs in [[&entry, &members, &weak], [&members, &entry, &weak]] {
            run(command(&t, &library, "x64").args(inputs));
            assert_runs_42(&t.path("app.exe"));
            let asm = disassemble(&t.path("app.exe"));
            assert!(asm.contains("$0x2a"), "{mode}: {asm}");
        }
    }
}

/// Common symbols share one place, so a later one does not cancel a queued
/// member either, in bitcode as in native objects.
#[test]
fn a_later_common_symbol_in_bitcode_does_not_cancel_a_queued_member() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let target = "x86_64-pc-windows-msvc";
    let source = "int shared[4]; __attribute__((used)) int marker = 0x5a5a5a5a;";
    let common = |stem: &str, source: &str, mode: &str| {
        t.cc_flags(target, &format!("{stem}.c"), source, &[mode, "-fcommon", "-O2"])
    };
    let entry = common("entry", "extern int shared[]; int entry(void){return shared[0];}", "-fno-lto");
    for mode in ["-fno-lto", "-flto", "-flto=thin"] {
        let members = archive(&t, "members", &[&common("member", source, mode)], false);
        for later in ["int shared[4];", "int shared[4] = {42};"] {
            let later = common("later", later, mode);
            run(command(&t, &library, "x64").args([&entry, &members, &later]));
            let data = pe_section_bytes(&t.path("app.exe"), b".data");
            assert!(data.windows(4).any(|word| word == [0x5a; 4]), "{mode}: the member was left out");
        }
    }
}

/// A strong definition in one bitcode file and an inline copy in another are
/// duplicates, as they are in native objects.
#[test]
fn a_strong_definition_beside_a_bitcode_comdat_is_a_duplicate() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    for (target, machine) in [("x86_64-pc-windows-msvc", "x64"), ("i686-pc-windows-msvc", "x86")] {
        let entry = cc(&t, "entry", "extern int choose; int entry(void){return choose;}", target, "-fno-lto");
        for mode in ["-flto", "-flto=thin"] {
            let strong = cc(&t, "strong", "int choose = 7;", target, mode);
            let comdat = cc(&t, "comdat", "__declspec(selectany) int choose = 11;", target, mode);
            for inputs in [[&entry, &strong, &comdat], [&entry, &comdat, &strong]] {
                let error = run_err(command(&t, &library, machine).args(inputs));
                assert!(error.contains("duplicate LLVM symbol") && error.contains("choose"), "{error}");
                run(command(&t, &library, machine).arg("/force:multiple").args(inputs));
            }
        }
    }
}

#[test]
fn mixed_lto_comdat_order_and_duplicate_strong_definitions_are_preserved() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let target = "x86_64-pc-windows-msvc";
    let entry = cc(&t, "entry", "extern int choose; int entry(void){return choose;}", target, "-fno-lto");
    for weak in [true, false] {
        let attribute = if weak { "__declspec(selectany)" } else { "" };
        let a = cc(&t, "a", &format!("{attribute} int choose = 7;"), target, "-flto=thin");
        let b = cc(&t, "b", &format!("{attribute} int choose = 11;"), target, "-flto");
        for (first, second, expected) in [(&a, &b, 7), (&b, &a, 11)] {
            let mut link = command(&t, &library, "x64");
            link.args([&entry, first, second]);
            if !weak {
                let error = run_err(&mut link);
                assert!(
                    error.contains("duplicate symbol `choose`") || error.contains("duplicate LLVM symbol: choose"),
                    "{error}"
                );
                continue;
            }
            run(&mut link);
            let data = pe_section_bytes(&t.path("app.exe"), b".data");
            assert_eq!(Le::get_at::<u32>(&data, 0) as i32, expected);
            if let Some(mut runner) = pe_command(&t.path("app.exe")) {
                assert_eq!(runner.output().unwrap().status.code(), Some(expected));
            }
        }
    }
}

#[test]
fn lto_comdat_selection_keeps_autortfm_prefix() {
    let Some(library) = library() else { return };
    let t = P::new();
    let compile = |mode: &str, name: &str, prefix: &str, value: u8| {
        let ir = t.path(&format!("{name}.ll"));
        let obj = t.path(&format!("{name}.obj"));
        fs::write(
            &ir,
            format!(
                "target triple = \"x86_64-pc-windows-msvc\"\n\
                 $entry = comdat any\n\
                 define internal i32 @closed() {{ ret i32 77 }}\n\
                 define linkonce_odr i32 @entry() comdat {prefix} {{ ret i32 {value} }}\n"
            ),
        )
        .unwrap();
        run(Command::new("clang")
            .args(["--target=x86_64-pc-windows-msvc", "-Wno-override-module", mode, "-c"])
            .arg(ir)
            .arg("-o")
            .arg(&obj));
        obj
    };
    const TAG: u64 = 0xa273_0000_0000_0000;
    let tagged = format!("prefix i64 add (i64 ptrtoint (ptr @closed to i64), i64 {TAG})");
    for mode in ["-flto", "-flto=thin"] {
        let plain = compile(mode, "plain", "", 11);
        let instrumented = compile(mode, "instrumented", &tagged, 29);
        for order in [[&plain, &instrumented], [&instrumented, &plain]] {
            run(command(&t, &library, "x64").env("BALD_CACHE", "0").arg("/opt:ref,noicf").args(order));
            let path = t.path("app.exe");
            let image = fs::read(&path).unwrap();
            let optional = Le::get_at::<u32>(&image, 60) as usize + 24;
            let entry = u64::from(Le::get_at::<u32>(&image, optional + 16));
            let base = Le::get_at::<u64>(&image, optional + 24);
            let (rva, text) = pe_section(&path, b".text");
            let offset = (entry - rva) as usize;
            assert_eq!(text[offset..offset + 6], *b"\xb8\x1d\0\0\0\xc3", "{mode}");
            let prefix = Le::get_at::<u64>(&text, offset - 8);
            assert_eq!(prefix & 0xffff_0000_0000_0000, TAG, "{mode}");
            let closed = ((prefix & 0x0000_ffff_ffff_ffff) - base - rva) as usize;
            assert_eq!(text[closed..closed + 6], *b"\xb8\x4d\0\0\0\xc3", "{mode}");
        }
    }
}

#[test]
fn lto_backend_options_change_codegen_and_separate_thin_cache_entries() {
    let Some(library) = library() else {
        return;
    };
    for mode in ["-flto", "-flto=thin"] {
        let t = P::new();
        let object = t.cc_flags(
            "x86_64-pc-windows-msvc",
            "code.c",
            "int value(int x){return x+1;} __declspec(dllexport) int entry(void){return value(41);}",
            &[mode, "-O0", "-Xclang", "-disable-O0-optnone"],
        );
        let cache = t.path("cache");
        let link = |option: &str| {
            let mut c = command(&t, &library, "x64");
            c.arg(&object).arg(option).path_arg("/lldltocache", &cache).env("BALD_CACHE", "0");
            run(&mut c);
            pe_section_bytes(&t.path("app.exe"), b".text")
        };
        let unoptimized = link("--lto-O0");
        let optimized = link("--lto-O3");
        assert_ne!(unoptimized, optimized, "{mode} ignored optimization level");
        assert_eq!(link("/mllvm:-O0"), unoptimized);
        assert_eq!(link("--lto-O3"), optimized);
        if mode == "-flto=thin" {
            let directories: Vec<_> = fs::read_dir(&cache)
                .unwrap()
                .map(Result::unwrap)
                .filter(|entry| entry.file_type().unwrap().is_dir())
                .collect();
            assert_eq!(directories.len(), 2, "backend settings require independent cache namespaces");
            for directory in directories {
                assert!(!cache_snapshot(&directory.path()).is_empty());
            }
        }
        write_fixture(t.path("app.exe"), b"previous image");
        let failed =
            run_err(command(&t, &library, "x64").arg(&object).args(["-mllvm", "-bald-nonexistent-backend-option"]));
        assert!(failed.contains("bald-nonexistent-backend-option"), "{failed}");
        assert_eq!(fs::read(t.path("app.exe")).unwrap(), b"previous image");
    }
}

/// Loading the member that defines the stack probe, which only generated code
/// calls, makes another LTO round. It may use the last round's objects, except
/// where the member also calls what bitcode defines and LLVM made local.
#[test]
fn a_member_that_only_generated_code_needs_links_like_an_input() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let target = "x86_64-pc-windows-msvc";
    let source = "void sink(char *); __attribute__((noinline)) int hidden(int x){ return x + 2; }\n\
                  int entry(void){ char b[4200]; sink(b); return hidden(b[0]); }";
    let entry = cc(&t, "entry", source, target, "-flto");
    let native = cc(&t, "native", "void sink(char *p){ *p = 40; }", target, "-fno-lto");
    let probe = "__attribute__((naked)) void __chkstk(void){ __asm__(\"ret\"); }";
    let caller = format!("{probe}\nint hidden(int); int caller(void){{ return hidden(1); }}");
    for (stem, source) in [("probe", probe), ("caller", caller.as_str())] {
        let member = cc(&t, stem, source, target, "-fno-lto");
        let members = archive(&t, stem, &[&member], false);
        for option in [None, Some("/force:multiple"), Some("/mllvm:-stats")] {
            run(command(&t, &library, "x64").args(option).args([&entry, &native, &members]));
            assert_runs_42(&t.path("app.exe"));
        }
    }
}

/// With bitcode inputs too, `/FORCE:MULTIPLE` and
/// `--allow-multiple-definition` keep the first of duplicate native
/// NODUPLICATES COMDATs (every function under `-ffunction-sections`), as
/// lld-link does and as a link without bitcode does.
#[test]
fn forced_duplicate_native_comdats_link_beside_bitcode() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let target = "x86_64-pc-windows-msvc";
    let sections = ["-O0", "-ffunction-sections"];
    // A COMDAT both the bitcode and a native object define has LLVM ask
    // for a native selection.
    let first =
        t.cc_flags(target, "first.c", "__declspec(selectany) int zero = 0;\nint dup(void){ return 1; }\n", &sections);
    let second = t.cc_flags(target, "second.c", "int dup(void){ return 2; }\n", &sections);
    let entry = cc(
        &t,
        "entry",
        "__declspec(selectany) int zero = 0;\n\
         int dup(void); int entry(void){ return dup() + zero; }",
        target,
        "-flto",
    );
    let mut refused = command(&t, &library, "x64");
    refused.args([&entry, &first, &second]);
    assert!(run_err(&mut refused).contains("dup"));
    for force in ["/force:multiple", "--allow-multiple-definition"] {
        let mut link = command(&t, &library, "x64");
        let output = link.arg(force).args([&entry, &first, &second]).output().unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{force}: {stderr}");
        // /FORCE:MULTIPLE warns; GNU --allow-multiple-definition is quiet.
        // Both retain the first body, checked by the executable below.
        assert_eq!(stderr.contains("duplicate COMDAT `dup` in"), force.starts_with('/'), "{force}: {stderr}");
        if let Some(mut runner) = pe_command(&t.path("app.exe")) {
            assert_eq!(runner.output().unwrap().status.code(), Some(1), "{force}");
        }
    }
}

/// GNU ld says nothing of the duplicates `--allow-multiple-definition` allows;
/// a warning here failed links with `--fatal-warnings`. ld.lld warns.
#[test]
fn allowed_duplicates_of_bitcode_are_silent_in_gnu_ld() {
    let Some(library) = library() else { return };
    let t = P::new();
    let target = "x86_64-w64-mingw32";
    let entry = cc(&t, "entry", "int f(void) { return 42; } int entry(void) { return f(); }", target, "-flto");
    let other = cc(&t, "other", "int f(void) { return 9; }", target, "-flto");
    let native = t.cc_flags(target, "native.c", "int f(void) { return 8; }", &["-O2"]);
    for (driver, warns) in [("ld", false), ("ld.lld", true)] {
        let mut link = Command::new(env!("CARGO_BIN_EXE_bald"));
        if warns {
            link.args(["-flavor", "gnu"]);
        }
        link.args(["-m", "i386pep", "-e", "entry", "--allow-multiple-definition"]);
        link.arg("--lto-library").arg(&library).arg("-o").arg(t.path("app.exe"));
        let output = link.args([&entry, &other, &native]).output().unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{driver}: {stderr}");
        assert_eq!(stderr.contains("duplicate symbol"), warns, "{driver}: {stderr}");
        assert_runs_42(&t.path("app.exe"));
    }
}

/// GNU `--wrap` reaches references inside LLVM bitcode, as lld does: a
/// bitcode caller of `foo` calls `__wrap_foo` whether `foo` is native,
/// bitcode in another module (where full LTO binds the call inside the
/// merged module) or ThinLTO, and `__real_foo` reaches `foo`.
#[test]
fn wrap_redirects_references_from_bitcode() {
    let Some(library) = library() else {
        return;
    };
    for (target, emulation, c) in [("x86_64-w64-mingw32", "i386pep", ""), ("i686-w64-mingw32", "i386pe", "_")] {
        let t = P::new();
        let entry_source = "int foo(void); int entry(void) { return foo(); }";
        let wrapped = "int foo(void) { return 2; }\n\
                       int __real_foo(void);\n\
                       int __wrap_foo(void) { return __real_foo() + 40; }";
        let native = t.cc_flags(target, "native.c", wrapped, &["-O2"]);
        for (entry_mode, foo_mode) in
            [("-flto", None), ("-flto", Some("-flto")), ("-flto=thin", Some("-flto=thin")), ("-O2", Some("-flto"))]
        {
            let entry = cc(&t, "entry", entry_source, target, entry_mode);
            let foo = match foo_mode {
                Some(mode) => cc(&t, "foo", wrapped, target, mode),
                None => native.clone(),
            };
            run(Command::new(env!("CARGO_BIN_EXE_bald"))
                .args(["--no-fork", "-m", emulation, "--subsystem", "console"])
                .arg("-e")
                .arg(format!("{c}entry"))
                .arg("--lto-library")
                .arg(&library)
                .arg("--wrap=foo")
                .arg("-o")
                .arg(t.path("app.exe"))
                .args([&entry, &foo]));
            assert_runs_42(&t.path("app.exe"));
        }
    }
}

/// i386 `/wrap` names are decorated also when bitcode alone names the machine,
/// loose or in an archive: without `/machine` the call reached `f`.
#[test]
fn wrap_reads_the_machine_from_bitcode() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let target = "i686-pc-windows-msvc";
    for mode in ["-flto", "-flto=thin"] {
        let entry = cc(&t, "entry", "int f(void); int entry(void) { return f(); }", target, mode);
        let wrapper = cc(&t, "wrapper", "int __wrap_f(void) { return 42; }", target, mode);
        let real = cc(&t, "real", "int f(void) { return 9; }", target, mode);
        let all = archive(&t, "all", &[&entry, &wrapper, &real], false);
        for inputs in [vec![entry, wrapper, real], vec![all]] {
            run(Command::new(env!("CARGO_BIN_EXE_bald"))
                .args(["-flavor", "link", "--no-fork", "/nodefaultlib", "/entry:entry", "/subsystem:console"])
                .args(["/safeseh:no", "/wrap:f", "/include:_entry"])
                .arg("--lto-library")
                .arg(&library)
                .path_arg("/out", &t.path("app.exe"))
                .args(&inputs)
                .env("BALD_CACHE", "0"));
            assert_runs_42(&t.path("app.exe"));
        }
    }
}

/// LLD resolves references by their original names before `/wrap` renames
/// them, so a bitcode reference to a wrapped name loads the archive member
/// that defines it, as a native one does. That member's initializers run.
#[test]
fn a_wrapped_bitcode_reference_loads_the_original_definition() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let target = "x86_64-pc-windows-msvc";
    for mode in ["-fno-lto", "-flto", "-flto=thin"] {
        let entry = cc(&t, "entry", "int f(void); int entry(void) { return f(); }", target, mode);
        let wrapper = cc(&t, "wrapper", "int __wrap_f(void) { return 42; }", target, mode);
        let member = cc(
            &t,
            "member",
            "__attribute__((used, section(\".extra\"))) int registered = 7; int f(void) { return 9; }",
            target,
            mode,
        );
        let member = archive(&t, "member", &[&member], false);
        run(command(&t, &library, "x64").arg("/wrap:f").args([&entry, &wrapper, &member]).env("BALD_CACHE", "0"));
        assert_eq!(pe_section_bytes(&t.path("app.exe"), b".extra")[..4], [7, 0, 0, 0], "{mode}");
        assert_runs_42(&t.path("app.exe"));
    }
}

/// The kept copy of a COMDAT outlives LTO when the copy it replaced was
/// `used`: that copy's `/INCLUDE` still names it.
#[test]
fn a_used_duplicate_keeps_the_selected_bitcode_comdat() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let target = "x86_64-pc-windows-msvc";
    let native = cc(&t, "native", "__declspec(selectany) int shared = 4;", target, "-fno-lto");
    for mode in ["-flto", "-flto=thin"] {
        let first = cc(
            &t,
            "first",
            "__declspec(selectany) int kept = 5; int g(void); int entry(void) { return g(); }",
            target,
            mode,
        );
        let second = cc(
            &t,
            "second",
            "__declspec(selectany) __attribute__((used)) int kept = 5;\n\
             __declspec(selectany) int shared = 4; int g(void) { return 42; }",
            target,
            mode,
        );
        run(command(&t, &library, "x64").args([&first, &second, &native]).env("BALD_CACHE", "0"));
        assert_runs_42(&t.path("app.exe"));
    }
}

/// A data import defines `__imp_X` alone, so `/alternatename` still supplies
/// X, and GC keeps the section that does. LTO gives each variable its own.
#[test]
fn an_alternate_name_beside_a_data_import_survives_gc() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let target = "x86_64-pc-windows-msvc";
    let definition = write_fixture(t.path("ext.def"), "LIBRARY ext.dll\nEXPORTS\n  value DATA\n");
    let import = t.path("ext.lib");
    run(Command::new("llvm-dlltool").args(["-m", "i386:x86-64", "-d"]).arg(&definition).arg("-l").arg(&import));
    let source = "int fallback = 42; extern int value; int entry(void) { return value; }\n\
        #pragma comment(linker, \"/alternatename:value=fallback\")\n";
    for mode in ["-fno-lto", "-flto", "-flto=thin"] {
        let object = t.cc_flags(target, "entry.c", source, &[mode, "-fdata-sections", "-O2"]);
        run(command(&t, &library, "x64").arg("/include:__imp_value").args([&object, &import]).env("BALD_CACHE", "0"));
        assert!(pe_section_bytes(&t.path("app.exe"), b".data").starts_with(&[42, 0, 0, 0]), "{mode}");
    }
}

/// A bitcode common between two native weak defaults takes the name before
/// the second one is read, as a native common does.
#[test]
fn a_bitcode_common_separates_native_weak_defaults() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let target = "x86_64-pc-windows-msvc";
    let entry = "int hook __attribute__((weak)) = 2; int g(void); int entry(void) { return g() + hook; }";
    let entry = cc(&t, "entry", entry, target, "-fno-lto");
    let last = cc(&t, "last", "int hook __attribute__((weak)) = 4;", target, "-fno-lto");
    for mode in ["-fno-lto", "-flto", "-flto=thin"] {
        let common = "__attribute__((common)) int hook; int g(void) { return 42; }";
        let common = cc(&t, "common", common, target, mode);
        run(command(&t, &library, "x64").args([&entry, &common, &last]).env("BALD_CACHE", "0"));
        assert_runs_42(&t.path("app.exe"));
        let error = run_err(command(&t, &library, "x64").args([&entry, &last, &common]).env("BALD_CACHE", "0"));
        assert!(error.contains("duplicate symbol: hook"), "{mode}: {error}");
    }
}

/// lld-link's LTO tuning, which Chromium-style Windows ThinLTO builds pass:
/// `/opt:lldltojobs=`, `/opt:lldltocgo=` (the code-generation level),
/// `/opt:lldltopartitions=`, `/lldltocachepolicy:` and `-mllvm:` with a
/// dash.
#[test]
fn lld_link_lto_tuning_options_take_effect() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let source = "volatile int seed = 100;\n\
        __declspec(noinline) int square(int x){ return x * x + (x >> 2); }\n\
        __declspec(noinline) int work(int n){ int s = 0; for (int i = 0; i < n; i++) s += square(i) ^ (s >> 3); return s; }\n\
        int entry(void){ return work(seed) & 0x7f; }\n";
    let full = t.cc_flags("x86_64-pc-windows-msvc", "full.c", source, &["-flto", "-O2"]);
    let link = |object: &Path, options: &[&str]| {
        let mut c = command(&t, &library, "x64");
        c.arg(object).args(options).env("BALD_CACHE", "0");
        run(&mut c);
        pe_section_bytes(&t.path("app.exe"), b".text")
    };
    let default = link(&full, &[]);
    let level0 = link(&full, &["/opt:lldltocgo=0"]);
    assert_ne!(level0, default, "/opt:lldltocgo=0 changed nothing");
    assert_eq!(link(&full, &["/OPT:LLDLTOCGO=2"]), default);
    assert_eq!(
        link(&full, &["/opt:lldltojobs=all", "/opt:lldltopartitions=2", "-mllvm:-import-instr-limit=5"]),
        link(&full, &["/opt:lldltopartitions=2"])
    );
    for (option, message) in [
        ("/opt:lldltocgo=4", "invalid codegen optimization level: 4"),
        ("/opt:lldltojobs=x", "invalid job count: x"),
        ("/opt:lldltopartitions=0", "invalid partition count: 0"),
        ("/lldltocachepolicy:bogus=1", "Unknown key: 'bogus'"),
    ] {
        let error = run_err(command(&t, &library, "x64").arg(&full).arg(option));
        assert!(error.contains(message), "{option}: {error}");
    }
    // The policy prunes the ThinLTO cache to one file, as lld-link's does.
    let thin = t.cc_flags("x86_64-pc-windows-msvc", "thin.c", source, &["-flto=thin", "-O2"]);
    let other =
        t.cc_flags("x86_64-pc-windows-msvc", "other.c", "int other(int x){ return x + 1; }\n", &["-flto=thin", "-O2"]);
    let cached = |policy: &[&str]| {
        let cache = t.path("policy-cache");
        let _ = fs::remove_dir_all(&cache);
        let mut c = command(&t, &library, "x64");
        c.args([&thin, &other]).path_arg("/lldltocache", &cache).args(policy).env("BALD_CACHE", "0");
        run(&mut c);
        let mut files = 0;
        // Pruning leaves LLVM's `llvmcache.timestamp` in the root beside the
        // namespaces.
        for namespace in fs::read_dir(&cache).unwrap() {
            let namespace = namespace.unwrap().path();
            if !namespace.is_dir() {
                continue;
            }
            files += fs::read_dir(namespace)
                .unwrap()
                .filter(|entry| entry.as_ref().unwrap().file_name().to_string_lossy().starts_with("llvmcache-"))
                .count();
        }
        files
    };
    assert_eq!(cached(&[]), 2);
    assert_eq!(cached(&["/lldltocachepolicy:prune_interval=0s:cache_size_files=1"]), 1);
}

/// clang's MinGW driver passes ld.lld's LTO options (`-plugin-opt=O0`,
/// `-plugin-opt=mcpu=`, `-plugin-opt=jobs=`, `--thinlto-cache-dir=`), which
/// ld.lld's MinGW driver hands to lld-link: a GNU-style PE link takes them.
#[test]
fn mingw_links_take_ld_lld_lto_options() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let object = t.cc_flags(
        "x86_64-w64-mingw32",
        "code.c",
        "volatile int seed = 3;\nint value(int x){ return x * x + 1; }\nint entry(void){ return value(seed); }\n",
        &["-flto=thin", "-O0", "-Xclang", "-disable-O0-optnone"],
    );
    let link = |options: &[&str]| mingw_text(&t, &library, &object, options);
    let unoptimized = link(&["-plugin-opt=O0", "-plugin-opt=thinlto"]);
    assert_eq!(unoptimized, link(&["--lto-O0"]));
    assert_ne!(unoptimized, link(&["-plugin-opt=O3", "-plugin-opt=mcpu=x86-64"]));
    let cache = t.path("thin-cache");
    link(&[
        &format!("--thinlto-cache-dir={}", cache.display()),
        "--thinlto-jobs=2",
        "--thinlto-cache-policy=cache_size=50%",
    ]);
    let entries = cache_snapshot(&cache);
    assert!(!entries.is_empty(), "--thinlto-cache-dir wrote no cache");
    let error = run_err(
        Command::new(env!("CARGO_BIN_EXE_bald"))
            .args(["--no-fork", "-m", "i386pep", "-e", "entry", "-o"])
            .arg(t.path("bad.exe"))
            .arg(&object)
            .arg("--thinlto-cache-policy=bogus=1"),
    );
    assert!(error.contains("Unknown key: 'bogus'"), "{error}");
    let error = run_err(
        Command::new(env!("CARGO_BIN_EXE_bald"))
            .args(["--no-fork", "-m", "i386pep", "-e", "entry", "--lto-library"])
            .arg(&library)
            .arg("-o")
            .arg(t.path("bad.exe"))
            .arg(&object)
            .arg("-plugin-opt=-bald-nonexistent-backend-option")
            .env("BALD_CACHE", "0"),
    );
    assert!(error.contains("bald-nonexistent-backend-option"), "{error}");
}

/// lld-link's i386 default `/SAFESEH` holds for LTO links: the generated
/// object carries LLVM's @feat.00, and the compiled bitcode's directive
/// view, which stays in the link, marks itself compatible too. Every i386
/// link with bitcode failed "is not compatible with SEH".
#[test]
fn i386_lto_links_keep_safeseh() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let bitcode = t.cc_flags(
        "i686-pc-windows-msvc",
        "code.c",
        "__declspec(noinline) int value(int x){ return x + 1; }\nint entry(void){ return value(41); }\n",
        &["-flto", "-O2"],
    );
    let native = t.cc_target("i686-pc-windows-msvc", "native.c", "int helper(void){ return 1; }\n");
    for inputs in [&[&bitcode][..], &[&bitcode, &native]] {
        let mut c = Command::new(env!("CARGO_BIN_EXE_bald"));
        c.args(["--no-fork", "/entry:entry", "/nodefaultlib", "/subsystem:console"])
            .arg("--lto-library")
            .arg(&library)
            .arg("/machine:x86")
            .path_arg("/out", &t.path("app.exe"))
            .args(inputs)
            .env("BALD_CACHE", "0");
        run(&mut c);
        assert_runs_42(&t.path("app.exe"));
    }
}

/// An lld-link command line of bitcode alone, with no `/machine:`, takes
/// the machine from the bitcode's triple, as lld-link does.
#[test]
fn bitcode_only_lld_link_links_infer_the_machine() {
    if library().is_none() {
        return;
    }
    let t = P::new();
    for (target, machine) in
        [("x86_64-pc-windows-msvc", "AMD64"), ("aarch64-pc-windows-msvc", "ARM64"), ("i686-pc-windows-msvc", "I386")]
    {
        let bitcode = t.cc_flags(target, &format!("{machine}.c"), "int entry(void){ return 42; }\n", &["-flto", "-O2"]);
        let image = t.path(&format!("{machine}.exe"));
        run(Command::new(env!("CARGO_BIN_EXE_bald"))
            .args(["--no-fork", "/entry:entry", "/nodefaultlib", "/subsystem:console"])
            .path_arg("/out", &image)
            .arg(&bitcode)
            .env("BALD_CACHE", "0"));
        let header = readobj(&["--file-headers"], &image);
        assert!(header.contains(&format!("IMAGE_FILE_MACHINE_{machine}")), "{header}");
    }
}

/// ld.lld's `--lto-CGO<n>`, which its MinGW driver passes to lld-link as
/// `/opt:lldltocgo=<n>`: a GNU-style PE link sets the code-generation level.
#[test]
fn mingw_links_take_lto_cgo() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let object = t.cc_flags(
        "x86_64-w64-mingw32",
        "code.c",
        "volatile int seed = 100;\n\
         __declspec(noinline) int square(int x){ return x * x + (x >> 2); }\n\
         __declspec(noinline) int work(int n){ int s = 0; for (int i = 0; i < n; i++) s += square(i) ^ (s >> 3); return s; }\n\
         int entry(void){ return work(seed) & 0x7f; }\n",
        &["-flto", "-O2"],
    );
    let link = |options: &[&str]| mingw_text(&t, &library, &object, options);
    let default = link(&[]);
    assert_ne!(link(&["--lto-CGO0"]), default);
    assert_eq!(link(&["--lto-CGO2"]), default);
    let error = run_err(
        Command::new(env!("CARGO_BIN_EXE_bald"))
            .args(["--no-fork", "-m", "i386pep", "-e", "entry", "-o"])
            .arg(t.path("bad.exe"))
            .arg(&object)
            .arg("--lto-CGO4"),
    );
    assert!(error.contains("invalid codegen optimization level: 4"), "{error}");
}

/// lld-link 23 writes `/lto-obj-path:`'s object only for
/// `/thinlto-index-only`: otherwise the option
/// changes nothing, and writes no file, as in lld-link.
#[test]
fn lto_obj_path_changes_nothing_without_index_only() {
    let Some(library) = library() else {
        return;
    };
    let t = P::new();
    let object = t.cc_flags("x86_64-pc-windows-msvc", "code.c", "int entry(void){ return 42; }\n", &["-flto", "-O2"]);
    let link = |options: &[String]| {
        let mut c = command(&t, &library, "x64");
        c.arg(&object).args(options).env("BALD_CACHE", "0");
        run(&mut c);
        pe_section_bytes(&t.path("app.exe"), b".text")
    };
    let path = t.path("native.obj");
    assert_eq!(link(&[format!("/lto-obj-path:{}", path.display())]), link(&[]));
    assert!(!path.exists());
}

/// lld-link's `/fat-lto-objects`: a fat object (machine code with bitcode in
/// `.llvm.lto`, as clang's `-ffat-lto-objects` writes it) links as its
/// bitcode, loose or as an archive member; without it, as its machine code.
/// Here the two return different values, so the exit status tells which.
#[test]
fn fat_lto_objects_link_their_bitcode() {
    let Some(library) = library() else {
        return;
    };
    let Some(t) = P::with_tools() else { return };
    let native = t.cc("native.c", "int value(void){ return 41; }\n");
    let bitcode =
        t.cc_flags("x86_64-pc-windows-msvc", "bitcode.c", "int value(void){ return 42; }\n", &["-flto", "-O2"]);
    let fat = t.path("fat.obj");
    run(Command::new("llvm-objcopy")
        .arg(format!("--add-section=.llvm.lto={}", bitcode.display()))
        .args(["--set-section-flags", ".llvm.lto=exclude"])
        .arg(&native)
        .arg(&fat));
    let main = t.cc("main.c", "int value(void);\nint entry(void){ return value(); }\n");
    let lib = archive(&t, "fat", &[&fat], false);
    for inputs in [vec![main.clone(), fat.clone()], vec![main.clone(), lib.clone()]] {
        for (option, expected) in [(None, 41), (Some("/fat-lto-objects"), 42)] {
            let image = t.path("app.exe");
            run(Command::new(env!("CARGO_BIN_EXE_bald"))
                .args(["--no-fork", "/entry:entry", "/nodefaultlib", "/subsystem:console"])
                .arg("--lto-library")
                .arg(&library)
                .path_arg("/out", &image)
                .args(&inputs)
                .args(option)
                .env("BALD_CACHE", "0"));
            if let Some(mut runner) = pe_command(&image) {
                assert_eq!(runner.status().unwrap().code(), Some(expected), "{option:?}");
            }
        }
    }
}

fn mingw_text(t: &P, library: &Path, object: &Path, options: &[&str]) -> Vec<u8> {
    let image = t.path("app.exe");
    run(Command::new(env!("CARGO_BIN_EXE_bald"))
        .args(["--no-fork", "-m", "i386pep", "-e", "entry", "--lto-library"])
        .arg(library)
        .arg("-o")
        .arg(&image)
        .arg(object)
        .args(options)
        .env("BALD_CACHE", "0"));
    pe_section_bytes(&image, b".text")
}

#[test]
fn edited_fat_objects_recompile_the_embedded_bitcode() {
    let Some(library) = library() else { return };
    for storage in [None, Some(false), Some(true)] {
        let t = P::new();
        let entry = t.cc("entry.c", "int value(void); int entry(void){return value();}");
        let native = t.cc("native.c", "int value(void){return 41;}");
        let fat = t.path("fat.obj");
        let compile = |value| {
            let ir =
                cc(&t, "ir", &format!("int value(void){{return {value};}}"), "x86_64-pc-windows-msvc", "-flto=thin");
            run(Command::new("llvm-objcopy")
                .arg(format!("--add-section=.llvm.lto={}", ir.display()))
                .args(["--set-section-flags", ".llvm.lto=exclude"])
                .arg(&native)
                .arg(&fat));
        };
        compile(42);
        let input = storage.map_or_else(|| fat.clone(), |thin| archive(&t, "fat", &[&fat], thin));
        let mut cmd = command(&t, &library, "x64");
        cmd.arg("/fat-lto-objects").arg(&entry).arg(&input);
        run(&mut cmd);
        assert!(link_log(&mut cmd).contains("null-link"));
        compile(43);
        if storage == Some(false) {
            archive(&t, "fat", &[&fat], false);
        }
        let changed = link_log(&mut cmd);
        assert!(changed.contains("pe-lto"), "{storage:?}: {changed}");
        let image = fs::read(t.path("app.exe")).unwrap();
        let pdb = fs::read(t.path("app.pdb")).unwrap();
        run(cmd.env("BALD_CACHE", "0"));
        assert!(image == fs::read(t.path("app.exe")).unwrap(), "fat ThinLTO executable differs from a fresh link");
        assert!(pdb == fs::read(t.path("app.pdb")).unwrap(), "fat ThinLTO PDB differs from a fresh link");
        cmd.env_remove("BALD_CACHE");
        run(&mut cmd);
        fs::copy(&native, &fat).unwrap();
        if storage == Some(false) {
            archive(&t, "fat", &[&fat], false);
        }
        let switched = link_log(&mut cmd);
        assert!(!switched.contains("null-link"), "{switched}");
        // Once no IR remains, a native patch may preserve spare layout. Prove
        // the entry's tail call reaches the native body, rather than old IR.
        let text = pe_section_bytes(&t.path("app.exe"), b".text");
        assert_eq!(text[0], 0xe9);
        let target = (5 + i64::from(Le::get_at::<u32>(&text, 1) as i32)) as usize;
        assert_eq!(&text[target..target + 6], b"\xb8\x29\0\0\0\xc3");
        if let Some(mut runner) = pe_command(&t.path("app.exe")) {
            assert_eq!(runner.status().unwrap().code(), Some(41));
        }
        let image = fs::read(t.path("app.exe")).unwrap();
        let pdb = fs::read(t.path("app.pdb")).unwrap();
        run(cmd.env("BALD_CACHE", "0"));
        assert!(
            switched.contains("patch-link") || image == fs::read(t.path("app.exe")).unwrap(),
            "{storage:?}: native fallback image differs from fresh: {switched}"
        );
        assert!(
            switched.contains("patch-link") || pdb == fs::read(t.path("app.pdb")).unwrap(),
            "native fallback PDB differs from fresh"
        );
    }
}

#[test]
fn fat_object_ir_with_transitive_bitcode_edits_matches_fresh_links() {
    let Some(library) = library() else { return };
    let target = "x86_64-windows-gnu";
    let t = P::new();
    let entry = t.cc_flags(target, "entry.c", "int value(void); int entry(void){return value();}", &[]);
    let native = t.cc_flags(target, "native.c", "int value(void){return 41;}", &[]);
    for mode in ["-flto=full", "-flto=thin"] {
        for storage in [None, Some(false), Some(true)] {
            for value in [42, 43, 44] {
                let ir = t.cc_flags(
                    target,
                    "ir.c",
                    &format!("int dependency(void); int value(void){{return dependency()+{};}}", value % 2),
                    &[mode],
                );
                let dependency =
                    t.cc_flags(target, "dep.c", &format!("int dependency(void){{return {value};}}"), &[mode]);
                let fat = t.path("fat.obj");
                run(Command::new("llvm-objcopy")
                    .arg(format!("--add-section=.llvm.lto={}", ir.display()))
                    .args(["--set-section-flags", ".llvm.lto=exclude"])
                    .arg(&native)
                    .arg(&fat));
                let input = storage.map_or(fat, |thin| {
                    let _ = fs::remove_file(t.path("fat.lib"));
                    archive(&t, "fat", &[&t.path("fat.obj")], thin)
                });
                let mut cmd = command(&t, &library, "x64");
                cmd.args(["--threads=1", "/fat-lto-objects"]).arg(&entry).arg(&input).arg(&dependency);
                cmd.env("BALD_CACHE", t.path("cache"));
                let what = format!("{mode} {storage:?} {value}");
                assert!(link_log(&mut cmd).contains("pe-lto:"), "{what}");
                let image = fs::read(t.path("app.exe")).unwrap();
                let pdb = fs::read(t.path("app.pdb")).unwrap();
                assert!(link_log(&mut cmd).contains("null-link:"), "{what}");
                run(cmd.env("BALD_CACHE", "0"));
                assert!(image == fs::read(t.path("app.exe")).unwrap(), "{what}: image differs from a fresh link");
                assert!(pdb == fs::read(t.path("app.pdb")).unwrap(), "{what}: PDB differs from a fresh link");
            }
        }
    }
}

/// lld-link's PDB has no module for a bitcode input. A patch counted one, so
/// an edited native object's symbols replaced the next object's.
#[test]
fn native_edits_beside_bitcode_update_their_own_pdb_module() {
    let Some(library) = library() else { return };
    let target = "x86_64-pc-windows-msvc";
    for replace in ["1", "0"] {
        let t = P::new();
        let ir = cc(&t, "ir", "int from_ir(void){return 1;}", target, "-flto");
        let edited = |value| cc(&t, "edited", &format!("int edited(void){{return {value};}}"), target, "-fno-lto");
        let first = edited(20);
        let entry = cc(
            &t,
            "entry",
            "int from_ir(void); int edited(void); int entry(void){return from_ir()+edited();}",
            target,
            "-fno-lto",
        );
        let mut cmd = command(&t, &library, "x64");
        cmd.args([&ir, &first, &entry])
            .env("BALD_CACHE", t.path("cache"))
            .env("BALD_INTERNAL_TEST_PE_REPLACE", replace);
        run(&mut cmd);
        edited(41);
        let log = link_log(&mut cmd);
        assert!(log.contains("patch-link"), "{replace}: {log}");
        let symbols = pdbutil(&["dump", "-symbols"], &t.path("app.pdb"));
        for name in ["`from_ir`", "`edited`", "`entry`"] {
            let procedures = symbols.lines().filter(|line| line.contains("S_GPROC32") && line.contains(name)).count();
            assert_eq!(procedures, 1, "{replace} {name}: {symbols}");
        }
        assert_runs_42(&t.path("app.exe"));
    }
}

/// A DLL exports an inline function a library's bitcode member marks
/// `dllexport`, though an object's plain copy prevails, as lld-link does. The
/// extraction that follows LTO no longer took the member, whose ThinLTO
/// object has no `/EXPORT` for the copy it dropped: the export was lost.
#[test]
fn library_bitcode_keeps_the_exports_of_copies_that_do_not_prevail() {
    let Some(library) = library() else { return };
    let target = "x86_64-pc-windows-msvc";
    let t = P::new();
    let used = "__declspec(noinline) inline int shared(void){return 1;}";
    let sources = [
        ("app", format!("{used} int member(void); int entry(void){{return shared()+member();}}")),
        ("member", format!("__declspec(dllexport) {used} __declspec(noinline) int member(void){{return 41;}}")),
    ];
    for mode in ["-flto=thin", "-flto"] {
        let [app, member] = sources.each_ref().map(|(stem, source)| cc(&t, stem, source, target, mode));
        let member = archive(&t, "member", &[&member], false);
        for inputs in [[&app, &member], [&member, &app]] {
            run(command(&t, &library, "x64").arg("/dll").args(inputs).env("BALD_CACHE", "0"));
            let exports = readobj(&["--coff-exports"], &t.path("app.exe"));
            assert!(exports.contains("Name: shared"), "{mode}: {exports}");
        }
    }
}

/// A library's bitcode member loads for a variable the next object also
/// defines, both in COMDATs: no duplicate, so its other contributions stay,
/// as in lld-link. Bald took the pair for a duplicate-symbol error and left
/// the member, and any initializer it registers, out.
#[test]
fn library_bitcode_loaded_for_a_duplicated_comdat_stays() {
    let Some(library) = library() else { return };
    let target = "x86_64-pc-windows-msvc";
    let t = P::new();
    let app = cc(&t, "app", "extern int shared; int entry(void){return shared;}", target, "-fno-lto");
    let copy = cc(&t, "copy", "__declspec(selectany) int shared = 42;", target, "-fno-lto");
    for mode in ["-flto=thin", "-flto"] {
        let member = cc(
            &t,
            "member",
            "__declspec(selectany) int shared = 42;\n\
             __attribute__((used, section(\".extra\"))) int registered = 7;",
            target,
            mode,
        );
        let member = archive(&t, "member", &[&member], false);
        run(command(&t, &library, "x64").args([&member, &app, &copy]).env("BALD_CACHE", "0"));
        assert_eq!(pe_section_bytes(&t.path("app.exe"), b".extra")[..4], 7u32.to_le_bytes(), "{mode}");
        assert_runs_42(&t.path("app.exe"));
    }
}
