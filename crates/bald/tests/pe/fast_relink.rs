use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_base::{bald_executable, elf_core::tag_cache_directory};
#[cfg(unix)]
use bald_test_support_coarse_mount::CoarseMount;
#[cfg(unix)]
use bald_test_support_output_edits::coarse_times_prove_the_output;
use bald_test_support_output_edits::flip_byte_keeping_mtime;
use bald_test_support_pe::pe::{
    P, PeCommand, assert_exit_in_prefix, assert_ok, assert_runs_42, file_has_u64, has, header_field,
    pdb_streams_without_invocation, pe_data_directory, pe_section_bytes, read_at_rva, readobj, run_arm64_pe_payload,
    stderr, tools, wait_for_teardown,
};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    time::SystemTime,
};

const X64: &str = "x86_64-pc-windows-msvc";
const ARM64: &str = "aarch64-pc-windows-msvc";
const CODEVIEW_O0: &[&str] = &["-g", "-gcodeview", "-O0"];

/// An incremental `/debug:full` link writing `<name>.exe` and `<name>.pdb`.
fn incremental(t: &P, name: &str) -> Command {
    let mut command = Command::new(bald_executable());
    command
        .arg("--no-fork")
        .args(["/incremental", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/debug:full"])
        .arg(format!("/out:{}", t.path(&format!("{name}.exe")).display()))
        .arg(format!("/pdb:{}", t.path(&format!("{name}.pdb")).display()));
    command
}

/// Outputs that are deleted come back only from a cache on their own volume,
/// where Cargo's target directory has it. The user's may be on another.
fn keep_cache_beside(t: &P) {
    tag_cache_directory(t.dir.path());
}

#[track_caller]
fn run_link(command: &mut Command) -> Output {
    let out = command.output().unwrap();
    assert_ok(&out);
    out
}

fn app_command(t: &P, object: &Path, extra: &[&str]) -> Command {
    let mut command = incremental(t, "app");
    command.arg("--stats").arg(object).args(extra).env_remove("BALD_CACHE");
    command
}

fn link(t: &P, object: &Path, extra: &[&str]) -> Output {
    // These tests prove the in-place patch; re-placing has its own below.
    run_link(app_command(t, object, extra).env("BALD_INTERNAL_TEST_PE_REPLACE", "0"))
}

/// Like `link`, with re-placing patches allowed.
fn link_replacing(t: &P, object: &Path, extra: &[&str]) -> Output {
    run_link(&mut app_command(t, object, extra))
}

fn null(out: &Output) -> bool {
    stderr(out).contains("null-link")
}

fn patched(out: &Output) -> bool {
    stderr(out).contains("patch-link")
}

fn full_link(out: &Output) -> bool {
    !null(out) && !patched(out)
}

fn assert_patched(out: &Output, context: &str) {
    assert!(patched(out), "{context}: {}", stderr(out));
}

#[track_caller]
fn assert_full(out: &Output, context: &str) {
    assert!(full_link(out), "{context}: {}", stderr(out));
}

#[track_caller]
fn assert_fallback(out: &Output, context: &str, reason: &str) {
    assert_full(out, context);
    assert!(stderr(out).contains(reason), "{context}: expected {reason:?} in {}", stderr(out));
}

/// On Windows, run app.exe and check its exit code.
fn assert_exit(t: &P, expected: i32) {
    if cfg!(windows) {
        assert_eq!(Command::new(t.path("app.exe")).status().unwrap().code(), Some(expected));
    }
}

fn check_nopdb_patch(t: &P, objects: &[&Path], expected: i32, context: &str) {
    assert_patched(&link_nopdb(t, objects), context);
    assert_exit(t, expected);
}

fn check_replacing_patch(t: &P, object: &Path, extra: &[&str], expected: i32, context: &str) {
    assert_patched(&link_replacing(t, object, extra), context);
    assert_exit(t, expected);
}

fn read(t: &P, name: &str) -> Vec<u8> {
    fs::read(t.path(name)).unwrap()
}

fn pdb_len(t: &P) -> u64 {
    fs::metadata(t.path("app.pdb")).unwrap().len()
}

fn drop_cache(t: &P) {
    fs::remove_file(t.cache_dir("app.exe").join("app.exe.bald-cache")).unwrap();
}

fn set_mtime(path: &Path, time: SystemTime) {
    fs::OpenOptions::new().write(true).open(path).unwrap().set_times(fs::FileTimes::new().set_modified(time)).unwrap();
}

/// An x86-64 object with unoptimized CodeView debug info.
fn cv(t: &P, name: &str, src: &str) -> PathBuf {
    t.cc_flags(X64, name, src, CODEVIEW_O0)
}

/// The live outputs null-link, and a cacheless full relink reproduces them.
fn equal_to_scratch(t: &P, object: &Path, extra: &[&str]) {
    let image = read(t, "app.exe");
    let pdb = read(t, "app.pdb");
    assert!(null(&link(t, object, extra)));
    drop_cache(t);
    assert_full(&link(t, object, extra), "scratch");
    assert_eq!(read(t, "app.exe"), image);
    assert_eq!(read(t, "app.pdb"), pdb);
}

fn link_scratch(t: &P, object: &Path, extra: &[&str]) {
    run_link(incremental(t, "scratch").arg(object).args(extra).env("BALD_CACHE", "0"));
}

/// Like `equal_to_scratch`, but links to separate files (needs a fixed
/// /pdbaltpath) so the live cache and predecessor survive for the next edit.
fn equal_to_scratch_retained(t: &P, object: &Path, extra: &[&str]) {
    link_scratch(t, object, extra);
    assert_eq!(read(t, "app.exe"), read(t, "scratch.exe"), "app.exe");
    // The PDBs' `* Linker *` modules record their own command lines.
    assert!(
        pdb_streams_without_invocation(&read(t, "app.pdb")) == pdb_streams_without_invocation(&read(t, "scratch.pdb")),
        "app.pdb"
    );
}

#[test]
fn null_touch_changed_input_and_side_output_recovery() {
    let Some(t) = P::with_tools() else { return };
    keep_cache_beside(&t);
    let o = t.cc("entry.c", "int entry(void){return 42;}");
    assert!(!null(&link(&t, &o, &[])));
    let image = read(&t, "app.exe");
    let pdb = read(&t, "app.pdb");
    let result = link(&t, &o, &[]);
    assert!(null(&result), "{}", stderr(&result));
    assert!(null(&link(&t, &o, &[])));
    set_mtime(&o, SystemTime::now());
    assert!(null(&link(&t, &o, &[])));
    for path in [
        t.path("app.pdb"),
        t.path("app.exe"),
        t.cache_dir("app.exe").join("app.exe.bald-cache"),
        t.cache_dir("app.exe").join("app.exe.bald-cache.pe-outputs"),
    ] {
        fs::remove_file(&path).unwrap();
        let name = path.file_name().unwrap().to_str().unwrap();
        // Windows restores a deleted image or PDB from the copy kept beside
        // the cache (see deleted_outputs_are_restored_from_the_kept_copies).
        let restored = name.ends_with(".pdb") || (cfg!(windows) && name.ends_with(".exe"));
        assert_eq!(null(&link(&t, &o, &[])), restored, "missing {name}");
        assert_eq!(read(&t, "app.exe"), image);
        assert_eq!(read(&t, "app.pdb"), pdb);
        assert!(null(&link(&t, &o, &[])));
    }
    assert!(!null(&link(&t, &o, &["/subsystem:windows"])));
    assert!(null(&link(&t, &o, &["/subsystem:windows"])));
    t.cc("entry.c", "int entry(void){return 43;}");
    assert!(!null(&link(&t, &o, &[])));
    assert_ne!(read(&t, "app.exe"), image);
}

/// A relink with nothing to do dates every output it keeps as a full link
/// would: Ninja, told of a PDB or map older than an input, linked for ever.
/// An import library keeps its time while its contents do.
#[test]
fn unchanged_relinks_renew_every_output_but_the_import_library() {
    let Some(t) = P::with_tools() else { return };
    let o = t.cc("entry.c", "__declspec(dllexport) int entry(void){return 42;}");
    let map = format!("/map:{}", t.path("app.map").display());
    let modified = |name: &str| fs::metadata(t.path(name)).unwrap().modified().unwrap();
    let library = {
        assert!(!null(&link(&t, &o, &[&map])));
        modified("app.lib")
    };
    for round in 0..3 {
        std::thread::sleep(std::time::Duration::from_millis(20));
        // Newer than the outputs, but not than the coarse clock of files.
        set_mtime(&o, SystemTime::now() - std::time::Duration::from_millis(10));
        let result = link(&t, &o, &[&map]);
        assert!(null(&result), "round {round}: {}", stderr(&result));
        for output in ["app.exe", "app.pdb", "app.map"] {
            assert!(modified(output) >= fs::metadata(&o).unwrap().modified().unwrap(), "round {round}: {output}");
        }
        assert_eq!(modified("app.lib"), library);
        // The new times are the ones recorded.
        assert!(null(&link(&t, &o, &[&map])));
    }
    // An edit by another hand still ends the reuse.
    flip_byte_keeping_mtime(&t.path("app.pdb"), |length| length - 1);
    if cfg!(unix) {
        assert_full(&link(&t, &o, &[&map]), "edited PDB");
    }
}

/// The cache of a link that did not fork kept no hash of an input over 4 MB,
/// so the copies of its side outputs could not be proved, and each unchanged
/// relink made them again.
#[test]
fn an_unforked_link_with_a_large_input_can_restore_its_side_outputs() {
    let Some(t) = P::with_tools() else { return };
    // Large in names: a large section can be hashed as it is copied.
    let names: String = (0..700).map(|i| format!("int g{i}_{};", "x".repeat(8000))).collect();
    let o = t.cc("entry.c", &format!("{names}int entry(void){{return 42;}}"));
    assert!(fs::metadata(&o).unwrap().len() > 4 << 20);
    // A file written just now is hashed in any case.
    std::thread::sleep(std::time::Duration::from_millis(200));
    let map = format!("/map:{}", t.path("app.map").display());
    assert!(!null(&link(&t, &o, &[&map])));
    let (image, side) = (read(&t, "app.exe"), read(&t, "app.map"));
    fs::remove_file(t.path("app.map")).unwrap();
    let result = link(&t, &o, &[&map]);
    assert!(null(&result), "{}", stderr(&result));
    assert_eq!((read(&t, "app.exe"), read(&t, "app.map")), (image, side));
}

#[test]
fn output_edits_that_restore_the_mtime_link_in_full() {
    let Some(t) = P::with_tools() else { return };
    let o = t.cc("entry.c", "int entry(void){return 42;}");
    assert!(!null(&link(&t, &o, &[])));
    assert!(null(&link(&t, &o, &[])));
    let image = read(&t, "app.exe");
    // The ctime, Windows' handle ChangeTime, moves even when the mtime is put back.
    flip_byte_keeping_mtime(&t.path("app.exe"), |length| length - 1);
    let relinked = link(&t, &o, &[]);
    assert_full(&relinked, "edited output");
    assert_eq!(read(&t, "app.exe"), image);
    assert!(null(&link(&t, &o, &[])));
    // The same for the PDB, a side output the cache proves separately. Its
    // proof keeps no change time on Windows: rustc deletes the PDB and the
    // relink restores bald's retained hard link, moving it on every link.
    let pdb = read(&t, "app.pdb");
    flip_byte_keeping_mtime(&t.path("app.pdb"), |length| length - 1);
    let relinked = link(&t, &o, &[]);
    if cfg!(unix) {
        assert_full(&relinked, "edited PDB");
        assert_eq!(read(&t, "app.pdb"), pdb);
        assert!(null(&link(&t, &o, &[])));
    }
}

/// An output another name links to is not patched in place, which would
/// write through that name too: the relink declines and links in full
/// rather than failing. (Cargo's uplift of rustc's output is the exception
/// below.)
#[test]
fn an_output_with_another_hard_link_links_in_full() {
    let Some(t) = P::with_tools() else { return };
    let o = t.cc("entry.c", "int entry(void){return 42;}");
    assert!(!null(&link(&t, &o, &[])));
    assert!(null(&link(&t, &o, &[])));
    fs::hard_link(t.path("app.exe"), t.path("uplifted.exe")).unwrap();
    let edited = t.cc("entry.c", "int entry(void){return 7;}");
    let relinked = link(&t, &edited, &[]);
    assert_full(&relinked, "an output with another hard link");
    assert_exit(&t, 7);
}

/// rustc's debug links (`/DEBUG` with `/OPT:REF,NOICF`, no `/INCREMENTAL`):
/// the first leaves no room for patches, the second does, and then edits
/// patch, though Cargo deletes the image and the PDB before each link.
/// Unused code stays out throughout, until something calls it.
#[test]
fn a_debug_link_without_unused_code_patches_from_its_second_link_on() {
    let Some(t) = P::with_tools() else { return };
    keep_cache_beside(&t);
    fs::create_dir_all(t.path("rustcAbC123")).unwrap();
    let object = |name: &str, source: &str| {
        let compiled = t.cc_flags(X64, "part.c", source, &["-ffunction-sections", "-g", "-gcodeview"]);
        let object = t.path(&format!("rustcAbC123/{name}.o"));
        fs::copy(compiled, &object).unwrap();
        object
    };
    let entry = |body: &str| object("entry", &format!("int used(void);int unused(void);int entry(void){{{body}}}"));
    let library = |more: &str| {
        object(
            "library",
            &format!(
                "int deep(void){{return 100;}}int used(void){{return 40;}}int unused(void){{return deep()+3;}}{more}"
            ),
        )
    };
    let link = |objects: &[&PathBuf], optimize: &str| {
        let mut command = Command::new(bald_executable());
        command
            .arg("--no-fork")
            .args(["/entry:entry", "/subsystem:console", "/nodefaultlib", "/debug", optimize, "--stats"])
            .path_arg("/out", &t.path("app.exe"))
            .path_arg("/pdb", &t.path("app.pdb"))
            .args(objects)
            .env_remove("BALD_CACHE")
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL");
        run_link(&mut command)
    };
    let delete = || ["app.exe", "app.pdb"].map(|name| fs::remove_file(t.path(name)).unwrap());
    let holds = |name: &str| {
        let output = Command::new("llvm-pdbutil").args(["dump", "--publics"]).arg(t.path("app.pdb")).output().unwrap();
        String::from_utf8_lossy(&output.stdout).contains(&format!("`{name}`"))
    };
    let rustc = "/opt:ref,noicf";
    let library_object = library("");
    let first = entry("return used()+2;");
    let objects = [&first, &library_object];
    assert!(stderr(&link(&objects, rustc)).contains("cache preparation deferred (first link)"));
    let plain = fs::metadata(t.path("app.exe")).unwrap().len();
    assert!(!holds("unused") && !holds("deep"));
    delete();
    assert_full(&link(&objects, rustc), "the second link");
    assert!(plain < fs::metadata(t.path("app.exe")).unwrap().len(), "the first link left room for patches");
    assert!(!holds("unused") && !holds("deep"));
    assert_exit(&t, 42);
    let edits: [(&str, &str, i32, bool); 6] = [
        ("return used()+3;", "", 43, false),
        ("return used()+unused();", "", 143, true),
        ("return used()+unused()+1;", "int unasked(void){return deep();}", 144, true),
        ("return used()+4;", "int unasked(void){return deep()+unused();}", 44, false),
        // clang inlines both calls.
        ("int unasked(void);return used()+unasked();", "int unasked(void){return deep()+unused();}", 243, false),
        ("return used()-1;", "", 39, false),
    ];
    for (body, more, code, reached) in edits {
        entry(body);
        library(more);
        delete();
        assert_patched(&link(&objects, rustc), body);
        assert_exit(&t, code);
        // What only an earlier contents reached may stay, in objects the
        // patch did not lay out again.
        assert!(!reached || holds("unused"), "{body}");
        assert_eq!(holds("unasked"), body.contains("unasked"), "{body}");
    }
    // A link that changes nothing leaves the next one as much to patch.
    delete();
    assert!(stderr(&link(&objects, rustc)).contains("null-link"));
    entry("return used()-2;");
    delete();
    assert_patched(&link(&objects, rustc), "after a null link");
    assert_exit(&t, 38);
    // An explicit /OPT:REF alone still asks for the plain layout.
    entry("return used()+4;");
    assert_full(&link(&objects, "/opt:ref"), "/opt:ref without noicf");
    entry("return used()+5;");
    assert_full(&link(&objects, "/opt:ref"), "/opt:ref without noicf");
    assert_exit(&t, 45);
}

/// The first edit of an archive member after a full link finds its old places through its names.
/// A variable whose new section the image lacks must not stay at one, with the old permissions.
#[test]
fn a_members_first_edit_moves_a_variable_to_a_new_section() {
    let Some(t) = P::with_tools() else { return };
    let library = t.path("part.lib");
    // Clang drops `shared` from `#pragma section`.
    let member = |definition: &str| {
        let source = format!("{definition}int kept=5;int f(void){{return moved[4]+kept;}}");
        let object = t.cc_flags(X64, "part.c", &source, &["-ffunction-sections", "-g", "-gcodeview"]);
        let _ = fs::remove_file(&library);
        assert!(Command::new("llvm-ar").arg("rcs").arg(&library).arg(object).status().unwrap().success());
    };
    let first = t.cc("entry.c", "int f(void);int entry(void){return f();}");
    let link = || {
        let mut command = incremental(&t, "app");
        run_link(command.args(["/opt:ref,noicf", "--stats"]).args([&first, &library]))
    };
    for (flags, characteristics) in [("dw", "0xC0000040"), ("dr", "0x40000040"), ("dws", "0xD0000040")] {
        // Each full link leaves the member's layout to its first edit.
        let _ = fs::remove_dir_all(t.cache_dir("app.exe"));
        member("int moved[5]={1,2,3,4,6};");
        assert_full(&link(), "a full link");
        member("int moved[5]={1,2,3,4,7};");
        assert_patched(&link(), "an ordinary first edit");
        drop_cache(&t);
        assert_full(&link(), "a full link");
        let assembly =
            format!(r#".section .other,\"{flags}\"\n.globl moved\n.p2align 2\nmoved: .long 1,2,3,4,7\n.text"#);
        member(&format!("extern int moved[5];__asm__(\"{assembly}\");"));
        assert_fallback(&link(), flags, "has no output section for .other");
        let sections = readobj(&["--sections"], &t.path("app.exe"));
        let other = sections.split("Name: ").find(|section| section.starts_with(".other")).unwrap();
        assert!(other.contains(characteristics), "{flags}: {other}");
        assert_exit(&t, 12);
    }
}

/// Cargo deletes a `cdylib`'s import library too, with the image and the PDB.
#[test]
fn a_rust_dll_patches_after_cargo_deletes_its_import_library() {
    let Some(t) = P::with_tools() else { return };
    keep_cache_beside(&t);
    fs::create_dir_all(t.path("rustcAbC123")).unwrap();
    let object = |body: &str| {
        let source = format!(
            "int helper(void){{return 40;}}int f(void){{{body}}}
             __declspec(dllexport) int framed(int n){{volatile int x[9];for(int i=0;i<9;i++)x[i]=n;return x[n];}}"
        );
        let compiled = t.cc_flags(X64, "part.c", &source, &["-ffunction-sections", "-g", "-gcodeview"]);
        let object = t.path("rustcAbC123/part.o");
        fs::copy(compiled, &object).unwrap();
        object
    };
    let outputs = ["a.dll", "a.pdb", "a.dll.lib"];
    let link = |object: &Path| {
        let mut command = Command::new(bald_executable());
        command
            .args([
                "--no-fork",
                "/dll",
                "/noentry",
                "/nodefaultlib",
                "/debug",
                "/opt:ref,noicf",
                "/export:f",
                "--stats",
            ])
            .path_arg("/out", &t.path(outputs[0]))
            .path_arg("/pdb", &t.path(outputs[1]))
            .path_arg("/implib", &t.path(outputs[2]))
            .arg(object)
            .env_remove("BALD_CACHE")
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL");
        run_link(&mut command)
    };
    let delete = || outputs.map(|name| fs::remove_file(t.path(name)).unwrap());
    link(&object("return helper()+2;"));
    let library = fs::read(t.path(outputs[2])).unwrap();
    delete();
    assert_full(&link(&object("return helper()+3;")), "the second link");
    let grown = "volatile int x=1;for(int i=0;i<9;i++)x+=helper();return x;";
    for body in ["return helper()+4;", grown, "return helper()+5;"] {
        delete();
        assert_patched(&link(&object(body)), body);
        assert!(fs::read(t.path(outputs[2])).unwrap() == library, "{body}: the import library");
        assert!(readobj(&["--coff-exports"], &t.path(outputs[0])).contains("Name: f"), "{body}");
    }
    delete();
    // Not compiled again: Clang writes the time into an object.
    assert!(stderr(&link(&t.path("rustcAbC123/part.o"))).contains("null-link"));
    delete();
    assert_patched(&link(&object("return helper()+6;")), "after a null link");
}

/// A crate's DLL as rustc links it, by either linker, with its side outputs.
struct RustDll {
    t: P,
    gnu: bool,
}

impl RustDll {
    /// The DLL linked, and patched twice, so that copies are kept.
    fn new(gnu: bool) -> Option<Self> {
        let t = P::with_tools()?;
        keep_cache_beside(&t);
        fs::create_dir_all(t.path("rustcAbC123")).unwrap();
        let dll = Self { t, gnu };
        dll.good("return helper()+2;");
        dll.delete(dll.outputs());
        dll.good("return helper()+3;");
        dll.patch();
        Some(dll)
    }
    /// The image first.
    fn outputs(&self) -> &'static [&'static str] {
        if self.gnu { &["a.dll", "a.dll.lib"] } else { &["a.dll", "a.pdb", "a.dll.lib"] }
    }
    fn delete(&self, names: &[&str]) {
        names.iter().for_each(|name| fs::remove_file(self.t.path(name)).unwrap());
    }
    fn left(&self) -> Vec<(&'static str, Vec<u8>)> {
        let read = |name: &&'static str| Some((*name, fs::read(self.t.path(name)).ok()?));
        self.outputs().iter().filter_map(read).collect()
    }
    fn program(&self) -> PathBuf {
        if self.gnu { bald_test_support_base::bald_as(self.t.dir.path(), "ld") } else { bald_executable() }
    }
    fn command(&self, body: &str) -> Command {
        let (t, target) = (&self.t, if self.gnu { "x86_64-w64-windows-gnu" } else { X64 });
        let source =
            format!("int nowhere(void);int helper(void){{return 40;}}__declspec(dllexport) int f(void){{{body}}}");
        let compiled = t.cc_flags(target, "part.c", &source, &["-ffunction-sections"]);
        fs::copy(compiled, t.path("rustcAbC123/part.o")).unwrap();
        let mut command = Command::new(self.program());
        if self.gnu {
            command.args(["-m", "i386pep", "-shared", "-e", "0", "--no-fork", "--incremental", "--stats"]);
            command.args(["--out-implib", "a.dll.lib", "-o", "a.dll"]);
        } else {
            command
                .args(["--no-fork", "/dll", "/noentry", "/nodefaultlib", "/debug", "/opt:ref,noicf", "--stats"])
                .args(["/out:a.dll", "/pdb:a.pdb", "/implib:a.dll.lib"]);
        }
        command
            .arg("rustcAbC123/part.o")
            .current_dir(t.dir.path())
            .env_remove("BALD_CACHE")
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL");
        command
    }
    fn link(&self, body: &str, flags: &[&str]) -> Output {
        self.command(body).args(flags).output().unwrap()
    }
    fn good(&self, body: &str) -> Output {
        let out = self.link(body, &[]);
        assert_ok(&out);
        assert_eq!(self.left().len(), self.outputs().len(), "{body}");
        assert!(readobj(&["--coff-exports"], &self.t.path("a.dll")).contains("Name: f"), "{body}");
        out
    }
    fn fails(&self, flags: &[&str]) {
        let out = self.link("return nowhere();", flags);
        assert!(!out.status.success() && stderr(&out).contains("nowhere"), "{}", stderr(&out));
    }
    /// Two edits after Cargo deleted the last build: the second is patched.
    fn patch(&self) {
        self.delete(self.outputs());
        self.good("return helper()+4;");
        self.delete(self.outputs());
        assert_patched(&self.good("return helper()+5;"), "a second edit");
    }
}

/// Bald puts back the outputs that Cargo deleted, to patch them. When the link
/// then failed, they stayed, as if the build had made them: the old DLL, PDB
/// and import library, and for windows-gnu the import library.
#[test]
fn a_failed_link_leaves_no_output_that_cargo_deleted() {
    for gnu in [false, true] {
        let Some(dll) = RustDll::new(gnu) else { return };
        let stack = if gnu { "--stack=2000000" } else { "/stack:2000000" };
        // A patch declined for a full link that fails, and one never tried.
        for flags in [&[][..], &[stack]] {
            dll.delete(dll.outputs());
            dll.fails(flags);
            assert!(dll.left().is_empty(), "{gnu}, {flags:?}: {:?}", dll.t.dir.path());
            // Nothing is there to restore the second time.
            dll.fails(flags);
            assert!(dll.left().is_empty(), "{gnu}, {flags:?}, again");
            dll.good("return helper()+6;");
            dll.patch();
        }
        if gnu {
            // GNU ld removes its output whether or not it was there.
            continue;
        }
        // Each output for itself: what was there when the link began stays.
        for name in dll.outputs() {
            let mut before = dll.left();
            before.retain(|(other, _)| other != name);
            dll.delete(&[name]);
            dll.fails(&[]);
            assert!(dll.left() == before, "only {name} was deleted");
            dll.good("return helper()+7;");
            dll.patch();
        }
        let before = dll.left();
        dll.fails(&[]);
        assert!(dll.left() == before, "nothing was deleted");
    }
}

/// Nor does one whose first process is ended, as a cancelled build does: the
/// worker (`bald_subprocess::early_exit`) stops too, and takes back what it put
/// there. Of a link that was publishing, some new outputs can stay.
#[cfg(windows)]
#[test]
fn a_cancelled_link_leaves_no_output_that_cargo_deleted() {
    use std::io::Read as _;
    // Wine keeps a process for ever that is ended before its first instruction.
    let wine = Path::new(r"C:\windows\system32\winecfg.exe").exists();
    bald_test_support_host_tools::skip_unless!(!wine, "skipping: Wine can hang");
    let mut time = std::time::Duration::ZERO;
    for step in 0..=12 {
        // The link after the first one with a new cache is patched.
        let Some(t) = P::with_tools() else { return };
        keep_cache_beside(&t);
        fs::create_dir_all(t.path("rustcAbC123")).unwrap();
        let dll = RustDll { t, gnu: true };
        dll.good("return helper()+7;");
        let old = dll.left().swap_remove(0);
        dll.delete(dll.outputs());
        // --incremental, which this command has, asks for a worker.
        let mut link = dll.command("return helper()+6;");
        let mut link = link.arg("--fork").stderr(std::process::Stdio::piped()).spawn().unwrap();
        let (mut end, began) = (link.stderr.take().unwrap(), std::time::Instant::now());
        if step != 0 {
            std::thread::sleep((time * (step + 8) / 20).saturating_sub(began.elapsed()));
            let _ = link.kill();
        }
        // Until the worker has ended, or has released its caller.
        end.read_to_end(&mut Vec::new()).unwrap();
        let status = link.wait().unwrap();
        if step == 0 {
            assert!(status.success() && dll.left().len() == dll.outputs().len());
            time = began.elapsed();
        }
        assert!(!dll.left().contains(&old), "ended at {step} + 8 of 20 parts of {time:?}");
    }
}

/// Nor does one that is interrupted, at whichever rename: outputs are only
/// there once they are the finished link's.
#[cfg(target_os = "linux")]
#[test]
fn an_interrupted_link_leaves_no_output_that_cargo_deleted() {
    bald_test_support_host_tools::skip_unless!(has("strace"));
    let body = "return helper()+6;";
    for gnu in [false, true] {
        let Some(dll) = RustDll::new(gnu) else { return };
        dll.delete(dll.outputs());
        dll.good(body);
        // The PDB's bytes also depend on the patches before.
        let finished = dll.left().swap_remove(0);
        for at in 1.. {
            dll.patch();
            dll.delete(dll.outputs());
            let link = dll.command(body);
            let out = Command::new("strace")
                .args(["-f", "-qq", "-o", "trace", "-e", "trace=rename"])
                .args(["-e", &format!("inject=rename:signal=SIGTERM:when={at}"), "--"])
                .arg(link.get_program())
                .args(link.get_args())
                .current_dir(dll.t.dir.path())
                .env_remove("BALD_CACHE")
                .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL")
                .output()
                .unwrap();
            let trace = fs::read_to_string(dll.t.path("trace")).unwrap();
            if trace.is_empty() {
                eprintln!("skipping: strace cannot trace here: {}", stderr(&out));
                return;
            }
            let left = dll.left();
            let done = left.len() == dll.outputs().len() && left[0] == finished;
            assert!(left.is_empty() || done, "{gnu}, rename {at}: {trace}");
            let working = fs::read_dir(dll.t.dir.path()).unwrap().map(|entry| entry.unwrap().file_name());
            let working: Vec<_> = working
                .filter(|name| name.to_str().is_some_and(|name| name.contains(".bald-") && !name.ends_with(".d")))
                .collect();
            assert!(working.is_empty(), "{gnu}, rename {at}: {working:?}");
            if out.status.success() {
                assert!(trace.contains("a.dll.bald-cache.output\", \"a.dll\")") && done, "{trace}");
                break;
            }
            left.iter().for_each(|(name, _)| dll.delete(&[name]));
            dll.good(body);
        }
    }
}

/// rustc's output, which cargo hard-links after each build (its uplift),
/// is patched through that name on Windows. Unix requires a single link
/// and replaces the output while leaving the uplift intact.
/// From `deps`, the uplift is the same name one directory up; from a newer
/// cargo's build directory (`build/<package>/<hash>/out`), the profile
/// directory under the binary's hyphenated name, its PDB as rustc names it.
#[test]
fn a_rustc_output_patches_through_cargo_uplift() {
    bald_test_support_host_tools::skip_unless!(tools());
    let layouts: [(&str, [(&str, &str); 2]); 2] = [
        ("deps/app", [("deps/app.exe", "app.exe"), ("deps/app.pdb", "app.pdb")]),
        (
            "build/my-app/0123abcd/out/my_app",
            [
                ("build/my-app/0123abcd/out/my_app.exe", "my-app.exe"),
                ("build/my-app/0123abcd/out/my_app.pdb", "my_app.pdb"),
            ],
        ),
    ];
    for (output, uplifts) in layouts {
        let t = P::new();
        fs::create_dir_all(t.path(output).parent().unwrap()).unwrap();
        // A rustc per-link temporary directory names the input as rustc's.
        fs::create_dir_all(t.path("rustcAbC123")).unwrap();
        let object = |source: &str| {
            let compiled = t.cc("entry.c", source);
            let object = t.path("rustcAbC123/entry.o");
            fs::copy(compiled, &object).unwrap();
            object
        };
        let link =
            |object: &Path| run_link(incremental(&t, output).arg("--stats").arg(object).env_remove("BALD_CACHE"));
        let first = object("int entry(void){return 42;}");
        assert!(!null(&link(&first)));
        assert!(null(&link(&first)));
        for (linked, uplift) in uplifts {
            fs::hard_link(t.path(linked), t.path(uplift)).unwrap();
        }
        let original = fs::read(t.path(uplifts[0].1)).unwrap();
        let relinked = link(&object("int entry(void){return 7;}"));
        if cfg!(windows) {
            assert_patched(&relinked, &format!("an output with cargo's uplift ({output})"));
            for exe in [uplifts[0].1, uplifts[0].0] {
                assert_eq!(Command::new(t.path(exe)).status().unwrap().code(), Some(7), "{exe}");
            }
        } else {
            assert_full(&relinked, "Unix preserves other hard links");
            assert!(stderr(&relinked).contains("other hard links"));
            assert_eq!(fs::read(t.path(uplifts[0].1)).unwrap(), original);
            assert_ne!(fs::read(t.path(uplifts[0].0)).unwrap(), original);
        }
    }
}

#[test]
fn missing_library_candidate_appearing_invalidates_null() {
    let Some(t) = P::with_tools() else { return };
    let o = t.cc(
        "entry.c",
        "#pragma comment(linker, \"/defaultlib:helper\")\nint value(void); int entry(void){return value();}",
    );
    fs::create_dir(t.path("early")).unwrap();
    fs::create_dir(t.path("late")).unwrap();
    let helper = t.cc("helper.c", "int value(void){return 42;}");
    t.llvm_ar("late/helper.lib", &[&helper]);
    let dirs = [format!("/libpath:{}", t.path("early").display()), format!("/libpath:{}", t.path("late").display())];
    let args = [dirs[0].as_str(), dirs[1].as_str(), "-lhelper"];
    assert!(!null(&link(&t, &o, &args)));
    assert!(null(&link(&t, &o, &args)));
    t.llvm_ar("early/helper.lib", &[&helper]);
    assert!(!null(&link(&t, &o, &args)));
    assert!(null(&link(&t, &o, &args)));
}

#[test]
fn a_newer_winsysroot_toolset_invalidates_null() {
    // /winsysroot searches the highest MSVC version it finds, which the
    // command line does not name: installing a newer one must relink.
    let Some(t) = P::with_tools() else { return };
    let o = t.cc("entry.c", "int value(void); int entry(void){return value();}");
    let old = t.cc("old.c", "int value(void){return 30;}");
    let new = t.cc("new.c", "int value(void){return 40;}");
    let tools = t.path("root/VC/Tools/MSVC");
    fs::create_dir_all(tools.join("14.30.0/lib/x64")).unwrap();
    t.llvm_ar("root/VC/Tools/MSVC/14.30.0/lib/x64/foo.lib", &[&old]);
    let root = format!("/winsysroot:{}", t.path("root").display());
    let args = [root.as_str(), "foo.lib"];
    assert!(!null(&link(&t, &o, &args)));
    assert!(null(&link(&t, &o, &args)));
    fs::create_dir_all(tools.join("14.40.0/lib/x64")).unwrap();
    t.llvm_ar("root/VC/Tools/MSVC/14.40.0/lib/x64/foo.lib", &[&new]);
    assert!(!null(&link(&t, &o, &args)));
    equal_to_scratch(&t, &o, &args);
}

#[test]
fn code_edit_patches_image_and_pdb_identically_to_full_link() {
    fixed_size_edit(P::cc, &[], true);
}

fn fixed_size_edit(cc: fn(&P, &str, &str) -> PathBuf, args: &[&str], runs: bool) {
    let Some(t) = P::with_tools() else { return };
    let o = cc(&t, "entry.c", "int entry(void){return 42;}");
    link(&t, &o, args);
    cc(&t, "entry.c", "int entry(void){return 43;}");
    assert_patched(&link(&t, &o, args), "");
    equal_to_scratch(&t, &o, args);
    if runs {
        assert_exit(&t, 43);
    }
}

/// A FIFO among the files an incremental link keeps beside its cache holds
/// nothing: each link runs, as lld-link (which keeps none) does, instead of
/// waiting on the FIFO for a writer that never comes.
#[cfg(unix)]
#[test]
fn fifos_beside_the_cache_hold_no_relink_state() {
    let Some(t) = P::with_tools() else { return };
    let mut value = 42;
    for suffix in [".pe-churn", ".pe-incr", ".pe-outputs", ".pe-patch", ".pe-hot", ".pe-warnings"] {
        let o = t.cc("entry.c", &format!("int entry(void){{return {value};}}"));
        link(&t, &o, &[]);
        let fifo = t.cache_dir("app.exe").join(format!("app.exe.bald-cache{suffix}"));
        let _ = fs::remove_file(&fifo);
        if !Command::new("mkfifo").arg(&fifo).status().is_ok_and(|s| s.success()) {
            return;
        }
        value += 1;
        let o = t.cc("entry.c", &format!("int entry(void){{return {value};}}"));
        for attempt in ["edited", "unchanged"] {
            let mut child = incremental(&t, "app")
                .arg(&o)
                .env_remove("BALD_CACHE")
                .stdout(std::process::Stdio::null())
                .stderr(std::process::Stdio::null())
                .spawn()
                .unwrap();
            let status = bald_test_support_drivers::wait_child(&mut child, std::time::Duration::from_secs(60));
            assert!(
                status.is_some_and(|status| status.success()),
                "{attempt} link with a FIFO at {suffix}: {status:?}"
            );
        }
        let _ = fs::remove_file(&fifo);
    }
}

#[test]
fn file_scope_type_records_patch_or_rebuild_like_a_fresh_pdb() {
    // A file-scope S_UDT lives in the global records, referenced by its module.
    let Some(t) = P::with_tools() else { return };
    let source = |body: &str, fields: &str| {
        format!("typedef struct Pair {{ {fields} }} Pair;\nPair pair;\nint entry(void){{{body}}}\n")
    };
    let o = cv(&t, "entry.c", &source("return pair.a;", "int a;"));
    link(&t, &o, &[]);
    // Unchanged types: the rebuilt module carries its references.
    cv(&t, "entry.c", &source("return pair.a + 1;", "int a;"));
    assert_patched(&link(&t, &o, &[]), "code-only edit");
    equal_to_scratch(&t, &o, &[]);
    // A changed type must not reuse the old global record.
    cv(&t, "entry.c", &source("return pair.a + pair.b;", "int a; int b;"));
    link(&t, &o, &[]);
    equal_to_scratch(&t, &o, &[]);
}

#[test]
fn function_size_drift_without_debug_metadata_patches_within_slot() {
    let Some(t) = P::with_tools() else { return };
    let o = t.cc("entry.c", "int entry(int x){return x*3+7;}");
    link(&t, &o, &["/debug:none"]);
    t.cc("entry.c", "int entry(int x){return (x*3+7) ^ 19;}");
    assert_patched(&link(&t, &o, &["/debug:none"]), "");
    let bytes = read(&t, "app.exe");
    drop_cache(&t);
    link(&t, &o, &["/debug:none"]);
    assert_eq!(read(&t, "app.exe"), bytes);
}

#[test]
fn corrupted_patch_and_replaced_pdb_force_safe_full_link() {
    let Some(t) = P::with_tools() else { return };
    let o = t.cc("entry.c", "int entry(void){return 42;}");
    link(&t, &o, &[]);
    let path = t.path("app.pdb");
    let mtime = fs::metadata(&path).unwrap().modified().unwrap();
    let bytes = fs::read(&path).unwrap();
    fs::rename(&path, t.path("previous.pdb")).unwrap();
    fs::write(&path, &bytes).unwrap();
    set_mtime(&path, mtime);
    assert!(!null(&link(&t, &o, &[])));
    for broken in [vec![], b"notstate".to_vec(), vec![0xff; 300]] {
        fs::write(t.cache_dir("app.exe").join("app.exe.bald-cache.pe-patch"), broken).unwrap();
        t.cc("entry.c", "int entry(void){return 43;}");
        assert!(!patched(&link(&t, &o, &[])));
        drop_cache(&t);
        t.cc("entry.c", "int entry(void){return 42;}");
        link(&t, &o, &[]);
    }
}

#[test]
fn null_and_patch_keep_dependency_reports() {
    let Some(t) = P::with_tools() else { return };
    let o = t.cc("entry.c", "int entry(void){return 42;}");
    let option = format!("--dependency-file={}", t.path("app.d").display());
    link(&t, &o, &[&option]);
    let before = read(&t, "app.d");
    assert!(null(&link(&t, &o, &[&option])));
    assert_eq!(read(&t, "app.d"), before);
    t.cc("entry.c", "int entry(void){return 43;}");
    link(&t, &o, &[&option]);
    assert_eq!(read(&t, "app.d"), before);
}

#[test]
fn arm64_fixed_size_edit_matches_fresh_pdb_and_image() {
    fixed_size_edit(P::cc_arm64, &["/machine:arm64"], false);
}

#[test]
fn relocating_code_preserves_applied_addresses_and_rejects_target_changes() {
    let Some(t) = P::with_tools() else { return };
    let source = |value: i32, target: &str| {
        format!(
            ".text\n.globl entry\nentry:\n leaq {target}(%rip), %rcx\n .fill 32,1,0x90\n movl ${value},%eax\n retq\n.data\nfirst: .quad 10\nsecond: .quad 20\n"
        )
    };
    let o = t.cc("entry.s", &source(42, "first"));
    link(&t, &o, &[]);
    t.cc("entry.s", &source(43, "first"));
    assert_patched(&link(&t, &o, &[]), "");
    equal_to_scratch(&t, &o, &[]);
    t.cc("entry.s", &source(44, "second"));
    assert!(!patched(&link(&t, &o, &[])));
    assert_exit(&t, 44);
}

#[test]
fn data_that_controls_load_config_header_requires_full_relink() {
    let Some(t) = P::with_tools() else { return };
    let source = |size| {
        format!(
            "struct Config {{ unsigned size; unsigned bytes[7]; }}; struct Config _load_config_used = {{ {size}, {{0}} }}; int entry(void){{return 0;}}"
        )
    };
    let o = t.cc("entry.c", &source(16));
    link(&t, &o, &[]);
    t.cc("entry.c", &source(24));
    assert!(!patched(&link(&t, &o, &[])));
    equal_to_scratch(&t, &o, &[]);
}

#[test]
fn codeview_edits_and_fallbacks_match_scratch() {
    bald_test_support_host_tools::skip_unless!(tools());
    for target in [X64, ARM64] {
        let t = P::new();
        let peer = t.cc_target(target, "peer.c", "int peer(void){return 39;}");
        let extra = [peer.to_str().unwrap()];
        let compile = |text: &str| t.cc_flags(target, "entry.c", text, CODEVIEW_O0);
        let initial = if target == ARM64 {
            "int peer(void); int entry(void){int value=peer();return value+3;}"
        } else {
            "int peer(void); int entry(void){return peer()+3;}"
        };
        let object = compile(initial);
        link(&t, &object, &extra);
        for source in [
            "int peer(void);\nint entry(void){\n int value=peer();\n return value+4;\n}\n",
            "int peer(void);\nint entry(void){\n struct Pair {int a;};\n struct Pair value={peer()};\n return value.a+5;\n}\n",
            initial,
        ] {
            compile(source);
            assert!(!null(&link(&t, &object, &extra)));
            equal_to_scratch(&t, &object, &extra);
        }
        if target == X64 {
            assert_exit(&t, 42);
        }
    }
}

#[test]
fn moved_and_added_relocations_rebuild_base_relocation_table() {
    let Some(t) = P::with_tools() else { return };
    let peer = t.cc("peer.c", "int peer(void){return 1;}");
    let extra = [peer.to_str().unwrap()];
    let compile = |padding, second| {
        t.cc(
            "entry.s",
            &format!(
                ".text\n.globl entry\nentry:\n .fill {padding},1,0x90\n leaq value(%rip),%rcx\n movl (%rcx),%eax\n retq\n.data\nvalue: .long 42\n .quad entry\n {second}\n"
            ),
        )
    };
    let object = compile(2, ".quad 0");
    link(&t, &object, &extra);
    for (padding, second) in [(5, ".quad value"), (2, ".quad entry"), (2, ".quad 0")] {
        compile(padding, second);
        assert_full(&link(&t, &object, &extra), second);
        equal_to_scratch(&t, &object, &extra);
    }
    assert_exit(&t, 42);
}

fn check_pdb_resize(t: &P, extra: &[&str], initial: usize, grown: usize, compile: impl Fn(usize) -> PathBuf) {
    let object = compile(initial);
    link(t, &object, extra);
    let small = pdb_len(t);
    compile(grown);
    assert_patched(&link(t, &object, extra), "grow");
    assert!(pdb_len(t) > small);
    equal_to_scratch(t, &object, extra);
    compile(initial);
    assert_patched(&link(t, &object, extra), "shrink");
    assert_eq!(pdb_len(t), small);
    equal_to_scratch(t, &object, extra);
}

#[test]
fn pdb_stream_growth_and_shrink_leave_no_stale_pages() {
    let Some(t) = P::with_tools() else { return };
    let peer = t.cc("peer.c", "int peer(void){return 1;}");
    let extra = [peer.to_str().unwrap()];
    let compile = |fields: usize| {
        let members = (0..fields).map(|i| format!("int field{i};")).collect::<String>();
        cv(
            &t,
            "entry.c",
            &format!("struct Big {{{members}}}; int entry(void){{struct Big *value=0;return value==0?42:43;}}"),
        )
    };
    check_pdb_resize(&t, &extra, 1, 1000, compile);
}

#[test]
fn unwind_code_growth_updates_sorted_exception_records() {
    let Some(t) = P::with_tools() else { return };
    let peer = t.cc("peer.c", "int peer(void){return 1;}");
    let extra = [peer.to_str().unwrap()];
    let compile = |grow| {
        let names = if grow { &["rbx", "rsi", "rdi", "r12", "r13"][..] } else { &["rbx", "rsi", "rdi"][..] };
        let push = names.iter().map(|r| format!("pushq %{r}\n.seh_pushreg %{r}\n")).collect::<String>();
        let pop = names.iter().rev().map(|r| format!("popq %{r}\n")).collect::<String>();
        t.cc(
            "entry.s",
            &format!(
                ".text\n.globl entry\n.seh_proc entry\nentry:\n{push}subq $32,%rsp\n.seh_stackalloc 32\n.seh_endprologue\nmovl $42,%eax\naddq $32,%rsp\n{pop}retq\n.seh_endproc\n"
            ),
        )
    };
    let object = compile(false);
    link(&t, &object, &extra);
    for grow in [true, false] {
        compile(grow);
        assert_patched(&link(&t, &object, &extra), &format!("grow={grow}"));
        equal_to_scratch(&t, &object, &extra);
        assert_exit(&t, 42);
    }
}

#[test]
fn merged_data_uses_destination_code_padding_after_incremental_edits() {
    bald_test_support_host_tools::skip_unless!(tools());
    for target in [X64, ARM64] {
        for debug in [false, true] {
            let t = P::new();
            let peer = t.cc_target(target, "peer.c", "int peer(void){return 1;}");
            let extra = [peer.to_str().unwrap(), "/merge:.rdata=.text"];
            let compile = |n| {
                t.cc_flags(
                    target,
                    "entry.c",
                    &format!("const int value={n};int entry(void){{return value;}}"),
                    if debug { &["-g", "-gcodeview"] } else { &[] },
                )
            };
            let object = compile(42);
            link(&t, &object, &extra);
            compile(43);
            assert_patched(&link(&t, &object, &extra), &format!("{target} debug={debug}"));
            equal_to_scratch(&t, &object, &extra);
        }
    }
}

#[test]
fn fixed_codeview_lines_and_checksums_patch_without_rebuilding_pdb() {
    bald_test_support_host_tools::skip_unless!(tools());
    for target in [X64, ARM64] {
        let t = P::new();
        let compile = |n, lines| {
            t.cc_flags(
                target,
                "entry.c",
                &format!("{}int entry(void){{return {n};}}\n", "\n".repeat(lines)),
                &["-g", "-gcodeview"],
            )
        };
        let object = compile(42, 0);
        link(&t, &object, &[]);
        for (n, lines) in [(43, 3), (42, 0), (42, 7)] {
            compile(n, lines);
            assert_patched(&link(&t, &object, &[]), target);
            equal_to_scratch(&t, &object, &[]);
        }
    }
}

#[test]
fn large_line_patch_crosses_pdb_pages_and_rejects_corrupt_predecessor() {
    let Some(t) = P::with_tools() else { return };
    let body = (0..700).map(|n| format!("v += {};\n", n % 7)).collect::<String>();
    let compile = |lines| {
        cv(&t, "entry.c", &format!("{}int entry(void){{volatile int v=0;\n{body}return v;}}\n", "\n".repeat(lines)))
    };
    let object = compile(0);
    link(&t, &object, &[]);
    let before = read(&t, "app.pdb");
    compile(5);
    assert_patched(&link(&t, &object, &[]), "");
    let after = read(&t, "app.pdb");
    assert!(before.iter().zip(&after).filter(|(a, b)| a != b).count() > 700);
    equal_to_scratch(&t, &object, &[]);
    // Preserve identity and mtime so the range proof itself must catch damage.
    let at = before.iter().zip(&after).rposition(|(a, b)| a != b).unwrap();
    let path = t.path("app.pdb");
    let modified = fs::metadata(&path).unwrap().modified().unwrap();
    let mut corrupted = after;
    corrupted[at] ^= 0x80;
    fs::write(&path, corrupted).unwrap();
    set_mtime(&path, modified);
    compile(0);
    assert_full(&link(&t, &object, &[]), "corrupt predecessor");
    equal_to_scratch(&t, &object, &[]);
}

#[test]
fn archive_member_edits_patch_while_selection_is_unchanged() {
    let Some(t) = P::with_tools() else { return };
    let peer = |value: u32| t.cc("peer.c", &format!("int peer(void){{return {value};}}"));
    let unused = |value: u32| t.cc("unused.c", &format!("int unused(void){{return {value};}}"));
    let archive = t.llvm_ar("peer.lib", &[&peer(39), &unused(1)]);
    let compile = |src: &str| t.cc_flags(X64, "entry(member).c", src, &["-g", "-gcodeview"]);
    let object = compile("int peer(void);int entry(void){return peer()+3;}");
    let extra = [archive.to_str().unwrap()];
    link(&t, &object, &extra);
    assert_exit(&t, 42);
    // Keep code and all resolution metadata identical; only source checksum changes.
    compile("int peer(void);int entry(void){return peer()+3;} /* edit */");
    assert_patched(&link(&t, &object, &extra), "checksum edit");
    equal_to_scratch(&t, &object, &extra);
    // A linked member's first edit links in full and records it in detail;
    // its next edit patches.
    t.llvm_ar("peer.lib", &[&peer(40)]);
    assert_fallback(&link(&t, &object, &extra), "first member edit", "peer.lib(peer.obj) has no patch record yet");
    assert_exit(&t, 43);
    equal_to_scratch(&t, &object, &extra);
    t.llvm_ar("peer.lib", &[&peer(41)]);
    assert_patched(&link(&t, &object, &extra), "linked member edit");
    assert_exit(&t, 44);
    equal_to_scratch(&t, &object, &extra);
    // A member the link left out changes without changing the index.
    t.llvm_ar("peer.lib", &[&unused(2)]);
    assert_patched(&link(&t, &object, &extra), "unlinked member edit");
    equal_to_scratch(&t, &object, &extra);
    // A new member could now be selected.
    let extra_member = t.cc("extra.c", "int extra(void){return 5;}");
    t.llvm_ar("peer.lib", &[&extra_member]);
    assert_fallback(&link(&t, &object, &extra), "new archive member", "may now select different members");
    equal_to_scratch(&t, &object, &extra);
}

#[test]
fn a_selection_change_replays_unchanged_members_recorded_facts() {
    let Some(t) = P::with_tools() else { return };
    // A replayed member's directives come from where its record says its
    // directive section is; check mode compares them with a full parse.
    let peer = t.cc(
        "peer.c",
        "#pragma comment(linker, \"/alternatename:peer_fallback=peer\")
int other(void);int peer(void){return 39;}int peer2(void){return 0;}",
    );
    let other = t.cc("other.c", "__declspec(selectany) int shared = 1;int other(void){return shared;}");
    let unused = t.cc("unused.c", "int unused(void){return 1;}");
    let archive = t.llvm_ar("peer.lib", &[&peer, &other, &unused]);
    // The directive pulls `peer.obj` in after the entry object: a new
    // reference to `peer2`, which it defines, would load it sooner, so the
    // patch works out the selection again.
    let compile = |body: &str| {
        let src = format!(
            "#pragma comment(linker, \"/include:peer\")\nint peer(void);int peer2(void);int other(void);{body}"
        );
        t.cc_flags(X64, "entry(member).c", &src, &["-g", "-gcodeview"])
    };
    let object = compile("int entry(void){return peer()+3;}");
    let extra = [archive.to_str().unwrap()];
    // Check mode compares each replayed member's facts with its own.
    let checked =
        |object: &Path| run_link(app_command(&t, object, &extra).env("BALD_INTERNAL_TEST_PE_REPLAY_CHECK", "1"));
    checked(&object);
    assert_exit(&t, 42);
    let replay = |body: &str, expected: &str| {
        let object = compile(body);
        let out = checked(&object);
        assert!(stderr(&out).contains(expected), "{}", stderr(&out));
        assert_exit(&t, 42);
        equal_to_scratch(&t, &object, &extra);
    };
    // `other` is now referenced: the archives' selection is worked out
    // again, from `peer.obj`'s recorded facts.
    let with_other = "int entry(void){return peer()+other()+peer2()+2;}";
    replay(with_other, "pe-selection-replayed:");
    // And back: `other` leaves the selection.
    replay("int entry(void){return peer()+3;}", "pe-selection-replayed:");
    // With the library rebuilt too, the retry takes the inputs the declined
    // first attempt read, and the linked members it showed unchanged.
    let unused = t.cc("unused.c", "int unused(void){return 2;}");
    t.llvm_ar("peer.lib", &[&peer, &other, &unused]);
    replay(with_other, "pe-relink-carried:");
}

/// An edit that adds only references to names the archives' first definer
/// of is an import member, and definitions of names nothing else knows (a
/// new string literal), leaves selection as it was: it patches without
/// working the selection out again, as a full link would lay it out.
#[test]
fn new_import_references_and_literals_keep_the_recorded_selection() {
    let Some(t) = P::with_tools() else { return };
    let Some(kernel32) = t.import_lib("kernel32", &["GetTickCount", "GetCurrentProcessId"]) else {
        return;
    };
    let peer = t.cc("peer.c", "int peer(void){return 39;}");
    let archive = t.llvm_ar("peer.lib", &[&peer]);
    // The directive makes the object's selection order-dependent.
    let compile = |body: &str| {
        let src = format!(
            "#pragma comment(linker, \"/include:peer\")\nint peer(void);\
             unsigned __stdcall GetTickCount(void);unsigned __stdcall GetCurrentProcessId(void);\
             const char *volatile text;{body}"
        );
        t.cc_flags(X64, "entry(member).c", &src, &["-g", "-gcodeview"])
    };
    let object = compile("int entry(void){return peer()+3+(int)(GetCurrentProcessId()&0);}");
    let extra = [archive.to_str().unwrap(), kernel32.to_str().unwrap()];
    let relink = |object: &Path| link_replacing(&t, object, &extra);
    relink(&object);
    assert_exit(&t, 42);
    let object = compile(
        "int entry(void){text=\"new literal\";return peer()+3+(int)(GetCurrentProcessId()&0)+(int)(GetTickCount()&0);}",
    );
    let out = relink(&object);
    assert_patched(&out, "new import reference");
    assert!(!stderr(&out).contains("pe-selection-replayed:"), "{}", stderr(&out));
    assert!(!stderr(&out).contains("selection dependencies changed"), "{}", stderr(&out));
    assert_exit(&t, 42);
    // A re-placing patch keeps its reserves, so compare behaviour with a
    // full link of the same inputs, not bytes.
    drop_cache(&t);
    assert_full(&relink(&object), "scratch");
    assert_exit(&t, 42);
}

#[test]
fn exact_match_debug_comdats_remain_protected() {
    let Some(t) = P::with_tools() else { return };
    let compile = |checksum| {
        t.cc(
            "entry.s",
            &format!(
                ".text\n.globl entry\nentry: movl $42,%eax\nretq\n.section .debug$S,\"dr\",same_contents,debug_key\n.globl debug_key\ndebug_key:\n.long 4,0xf4,8,0\n.byte 1,1,{checksum},0\n"
            ),
        )
    };
    let object = compile(42);
    link(&t, &object, &[]);
    compile(43);
    assert_full(&link(&t, &object, &[]), "");
    equal_to_scratch(&t, &object, &[]);
}

fn growth_entry(t: &P, target: &str, n: usize) -> PathBuf {
    t.cc_flags(
        target,
        "entry.c",
        &format!("int entry(void){{volatile int value=42;\n{}return value;}}\n", "value+=1;\n".repeat(n)),
        CODEVIEW_O0,
    )
}

#[test]
fn function_growth_repairs_pdb_sizes_and_reuses_slots() {
    bald_test_support_host_tools::skip_unless!(tools());
    for target in [X64, ARM64] {
        let t = P::new();
        let compile = |n| growth_entry(&t, target, n);
        let object = compile(14);
        link(&t, &object, &[]);
        for n in [15, 14, 15] {
            compile(n);
            assert_patched(&link(&t, &object, &[]), target);
            if target == X64 {
                assert_exit(&t, 42 + n as i32);
            }
        }
        equal_to_scratch(&t, &object, &[]);
    }
}

#[test]
fn unique_type_payload_edits_keep_indices_and_rebuild_hash_streams() {
    let Some(t) = P::with_tools() else { return };
    let compile = |kind, name| {
        cv(
            &t,
            "entry.c",
            &format!("struct Box {{{kind} {name};}};int entry(void){{struct Box volatile box={{42}};return 42;}}"),
        )
    };
    let object = compile("int", "value");
    link(&t, &object, &[]);
    for (kind, name) in [("unsigned", "value"), ("unsigned", "value_with_a_much_longer_name"), ("int", "value")] {
        compile(kind, name);
        assert_patched(&link(&t, &object, &[]), &format!("{kind}/{name}"));
    }
    equal_to_scratch(&t, &object, &[]);
}

#[test]
fn growing_module_streams_repack_msf_pages() {
    let Some(t) = P::with_tools() else { return };
    let compile = |n| growth_entry(&t, X64, n);
    let extra = ["/pdbpagesize:512"];
    check_pdb_resize(&t, &extra, 1100, 1400, compile);
}

#[test]
fn shared_type_payload_changes_fall_back() {
    let Some(t) = P::with_tools() else { return };
    let compile = |kind| {
        cv(
            &t,
            "entry.c",
            &format!(
                "struct Box {{{kind} value;}};int peer(void);int entry(void){{struct Box volatile box={{42}};return peer();}}"
            ),
        )
    };
    let peer =
        cv(&t, "peer.c", "struct Box {int value;};int peer(void){struct Box volatile box={42};return box.value;}");
    let extra = [peer.to_str().unwrap()];
    let object = compile("int");
    link(&t, &object, &extra);
    compile("unsigned");
    assert_full(&link(&t, &object, &extra), "");
    equal_to_scratch(&t, &object, &extra);
}

#[test]
fn moved_calls_and_procedure_references_match_scratch() {
    let Some(t) = P::with_tools() else { return };
    let peer = t.cc("peer.c", "int peer(void){return 42;}");
    let extra = [peer.to_str().unwrap()];
    let compile = |n| {
        t.cc_flags(
            X64,
            "entry.c",
            &format!(
                "int peer(void);int entry(void){{volatile int value=0;\n{}return value+peer();}}\nint last(void){{return peer();}}",
                "value+=1;\n".repeat(n)
            ),
            &["-g", "-gcodeview", "-O0", "-ffunction-sections"],
        )
    };
    let object = compile(8);
    link(&t, &object, &extra);
    for n in [9, 8] {
        compile(n);
        assert_patched(&link(&t, &object, &extra), &n.to_string());
        assert_exit(&t, 42 + n as i32);
    }
    equal_to_scratch(&t, &object, &extra);
}

#[test]
fn module_rebuild_and_direct_c13_edits_share_one_transaction() {
    let Some(t) = P::with_tools() else { return };
    let entry = |name| {
        cv(
            &t,
            "entry.c",
            &format!(
                "struct Box {{int {name};}};int peer(void);int entry(void){{struct Box volatile box={{42}};return peer();}}"
            ),
        )
    };
    let peer = |prefix| cv(&t, "peer.c", &format!("{prefix}int peer(void){{return 42;}}"));
    let object = entry("value");
    let helper = peer("");
    let extra = [helper.to_str().unwrap()];
    link(&t, &object, &extra);
    for (name, prefix) in [("other", "/* checksum */"), ("longer_member_name", ""), ("value", "/* again */")] {
        entry(name);
        peer(prefix);
        assert_patched(&link(&t, &object, &extra), name);
    }
    equal_to_scratch(&t, &object, &extra);
}

#[test]
fn additional_calls_reuse_retained_bindings_and_preserve_gc_edges() {
    bald_test_support_host_tools::skip_unless!(tools());
    for target in [X64, ARM64] {
        let t = P::new();
        let peer = t.cc_target(target, "peer.c", "int peer(void){return 42;}int other(void){return 3;}");
        let extra = [peer.to_str().unwrap(), "/include:keeper", "/pdbaltpath:app.pdb"];
        let compile = |first: &str, more: &str| {
            t.cc_flags(
                target,
                "entry.c",
                &format!(
                    "int peer(void);int other(void);int keeper(void){{return other();}}int entry(void){{volatile int value={first};{} {more} return value;}}",
                    "value+=1;".repeat(14)
                ),
                &["-g", "-gcodeview", "-O0", "-ffunction-sections"],
            )
        };
        let object = compile("peer()", "");
        link(&t, &object, &extra);
        for (more, expected) in [("value+=peer();", 98), ("value+=other();", 59), ("", 56)] {
            compile("peer()", more);
            assert_patched(&link(&t, &object, &extra), &format!("{target}/{more}"));
            equal_to_scratch_retained(&t, &object, &extra);
            if target == X64 {
                assert_exit(&t, expected);
            }
        }
        compile("42", "value+=other();");
        assert_full(&link(&t, &object, &extra), "removing an original GC edge must fall back");
        equal_to_scratch_retained(&t, &object, &extra);
    }
}

#[test]
fn new_local_type_graphs_grow_and_shrink_without_renumbering_other_modules() {
    let Some(t) = P::with_tools() else { return };
    let compile = |fields: usize| {
        let source = if fields == 0 {
            "int entry(void){volatile int value=42;return value;}".to_owned()
        } else {
            format!(
                "int entry(void){{struct Local {{int first;{} }}; volatile struct Local value;value.first=42;return value.first;}}",
                if fields == 1 { "" } else { "int second;" }
            )
        };
        cv(&t, "entry.c", &source)
    };
    let extra = ["/pdbaltpath:app.pdb"];
    let object = compile(0);
    link(&t, &object, &extra);
    for fields in [1, 2, 1, 0] {
        compile(fields);
        assert_patched(&link(&t, &object, &extra), &fields.to_string());
        equal_to_scratch_retained(&t, &object, &extra);
        assert_exit(&t, 42);
    }
}

/// Edits that add or remove an export, export a new function, or make a
/// function static change the export table: whether the relink patches or
/// links in full, the image and PDB are a cacheless link's.
#[test]
fn export_and_visibility_edits_relink_to_a_full_links_outputs() {
    let Some(t) = P::with_tools() else { return };
    let exports = |image: &str| -> Vec<String> {
        readobj(&["--coff-exports"], &t.path(image))
            .lines()
            .filter_map(|line| line.trim().strip_prefix("Name: ").map(str::to_owned))
            .collect()
    };
    let extra = ["/pdbaltpath:app.pdb"];
    // The export directory names the image, so the cacheless link writes an
    // `app.exe` too, in a directory of its own.
    fs::create_dir(t.path("scratch")).unwrap();
    let scratch = |object: &Path| {
        run_link(incremental(&t, "scratch/app").arg(object).args(extra).env("BALD_CACHE", "0"));
        read(&t, "scratch/app.exe")
    };
    const A: &str = "__declspec(dllexport) int a(void){return 1;}\n";
    const B: &str = "int b(void){return 2;}\n";
    let variants: [(String, &[&str]); 6] = [
        (format!("{A}{B}"), &["a"]),
        (format!("{A}__declspec(dllexport) {B}"), &["a", "b"]),
        (format!("{A}static {B}int c(void){{return b();}}\n"), &["a"]),
        (format!("{A}{B}__declspec(dllexport) int z(void){{return 9;}}\n"), &["a", "z"]),
        (format!("__declspec(dllexport) int a(void){{return 11;}}\n{B}"), &["a"]),
        (format!("{A}{B}"), &["a"]),
    ];
    let program = |body: &str| format!("{body}int entry(void){{volatile int value=42;return value;}}\n");
    let object = cv(&t, "entry.c", &program(&variants[0].0));
    link(&t, &object, &extra);
    for (body, names) in &variants[1..] {
        cv(&t, "entry.c", &program(body));
        link(&t, &object, &extra);
        assert!(read(&t, "app.exe") == scratch(&object), "{body}: the relinked image differs from a cacheless link's");
        assert_eq!(exports("app.exe"), *names, "{body}");
        assert_exit(&t, 42);
    }
}

/// /brepro hashes the image into its timestamp, which a patch would leave
/// stale: edits link in full, and say why.
#[test]
fn reproducible_links_say_why_they_link_in_full() {
    let Some(t) = P::with_tools() else { return };
    let object = t.cc("entry.c", "int entry(void){return 42;}");
    link(&t, &object, &["/brepro"]);
    t.cc("entry.c", "int entry(void){return 7;}");
    let relinked = link(&t, &object, &["/brepro"]);
    assert_full(&relinked, "a /brepro edit");
    assert!(stderr(&relinked).contains("/brepro, /release and /order links are always full"), "{}", stderr(&relinked));
    assert_exit(&t, 7);
}

#[test]
fn new_types_reuse_prefixes_and_reindex_later_modules() {
    bald_test_support_host_tools::skip_unless!(tools());
    for early in [false, true] {
        let t = P::new();
        let peer = cv(&t, "peer.c", "int peer(void){struct Peer {double d;};struct Peer *p=0;return p==0;}");
        let compile = |ty: &str| cv(&t, "entry.c", &format!("int entry(void){{{ty}return 42;}}"));
        let entry = compile("int *value=0;");
        let (object, other) = if early { (&entry, &peer) } else { (&peer, &entry) };
        let extra = [other.to_str().unwrap(), "/pdbaltpath:app.pdb", "/include:peer"];
        link(&t, object, &extra);
        for ty in ["struct Local {int field;};struct Local *value=0;", "int *value=0;"] {
            compile(ty);
            assert_patched(&link(&t, object, &extra), &format!("early={early}"));
            equal_to_scratch_retained(&t, object, &extra);
        }
    }
}

#[test]
fn large_type_baselines_survive_repeated_reindexed_patches() {
    let Some(t) = P::with_tools() else { return };
    let fields: String = (0..512).map(|i| format!("int field_{i};")).collect();
    let compile = |extra: &str| {
        cv(
            &t,
            "entry.c",
            &format!(
                "struct Baseline {{{fields}}};int entry(void){{\
                 struct Baseline *baseline=0;int *stable=0;{extra}return 42;}}"
            ),
        )
    };
    let entry = compile("int *added=0;");
    let data = fs::read(&entry).unwrap();
    let object = bald_coff::CoffObject::parse("entry.obj", &data).unwrap();
    let types = object.sections.iter().find(|section| object.section_name(section) == b".debug$T").unwrap();
    // The recorded baseline includes these raw types, so replay's history
    // exceeds the direct serializer's 4 KiB base threshold.
    assert!(object.section_data(types).len() >= 4096);
    let peer = cv(&t, "peer.c", "int peer(void){struct Peer {double field;};struct Peer *p=0;return p==0;}");
    let args = [peer.to_str().unwrap(), "/include:peer", "/pdbaltpath:app.pdb"];
    link(&t, &entry, &args);
    for extra in [
        "struct Added {int first;};struct Added *added=0;",
        "struct Added {int first;int second;};struct Added *added=0;",
        "int *added=0;",
        "struct Added {int first;};struct Added *added=0;",
    ] {
        compile(extra);
        assert_patched(&link(&t, &entry, &args), "large baseline type replay");
        equal_to_scratch_retained(&t, &entry, &args);
    }
}

#[test]
fn acquiring_prefix_types_retires_other_modules_private_type_proofs() {
    let Some(t) = P::with_tools() else { return };
    let peer = |kind: &str, result: usize| {
        cv(
            &t,
            "peer.c",
            &format!("struct Box {{{kind} value;}};int peer(void){{struct Box volatile box={{42}};return {result};}}"),
        )
    };
    let entry = |ty: &str| cv(&t, "entry.c", &format!("int entry(void){{{ty} *value=0;return 42;}}"));
    let first = peer("int", 42);
    let last = entry("int");
    let extra = [last.to_str().unwrap(), "/include:peer", "/pdbaltpath:app.pdb"];
    link(&t, &first, &extra);
    entry("struct Box {int value;}");
    assert_patched(&link(&t, &first, &extra), "entry acquires Box");
    equal_to_scratch_retained(&t, &first, &extra);
    // Code-only changes still reuse the now-conservative type map.
    peer("int", 43);
    assert_patched(&link(&t, &first, &extra), "code-only peer edit");
    equal_to_scratch_retained(&t, &first, &extra);
    // peer's formerly private type is now shared with entry, so changing it must fall back.
    peer("unsigned", 43);
    assert_full(&link(&t, &first, &extra), "shared type edit");
    equal_to_scratch_retained(&t, &first, &extra);
}

#[test]
fn added_types_reindex_later_modules_and_restore_the_original_order() {
    bald_test_support_host_tools::skip_unless!(tools());
    for reuse_later in [false, true] {
        let t = P::new();
        let compile_entry =
            |extra: &str| cv(&t, "entry.c", &format!("int entry(void){{int *stable=0;{extra}return 42;}}"));
        let compile_peer = |ty: &str, result: usize| {
            cv(
                &t,
                "peer.c",
                &format!(
                    "struct Peer {{{ty} field;}};struct Peer retained={{42}};int peer(void){{volatile unsigned int *p=0;return {result};}}"
                ),
            )
        };
        let entry = compile_entry("");
        let peer = compile_peer("double", 42);
        let args =
            [peer.to_str().unwrap(), "/include:peer", "/include:retained", "/pdbaltpath:app.pdb", "/pdbpagesize:512"];
        link(&t, &entry, &args);
        let additions = if reuse_later {
            ["volatile unsigned int *added=0;", "volatile unsigned long long *added=0;"]
        } else {
            [
                "struct Local {int first;};struct Local *added=0;",
                "struct Local {int first;int second;};struct Local *added=0;",
            ]
        };
        for (step, extra) in [additions[0], additions[1], additions[0], "", additions[0]].into_iter().enumerate() {
            compile_entry(extra);
            if step == 0 {
                compile_peer("double", 43);
            }
            assert_patched(&link(&t, &entry, &args), &format!("reuse={reuse_later}, edit={extra}"));
            equal_to_scratch_retained(&t, &entry, &args);
            assert_exit(&t, 42);
        }
        if !reuse_later {
            // Push the global type/hash streams across MSF pages, then shrink back.
            let before = pdb_len(&t);
            let fields = (0..512).map(|i| format!("int field_{i};")).collect::<String>();
            compile_entry(&format!("struct Large {{{fields}}};struct Large *added=0;"));
            assert_patched(&link(&t, &entry, &args), "large type");
            assert!(pdb_len(&t) > before);
            equal_to_scratch_retained(&t, &entry, &args);
            compile_entry(additions[0]);
            assert_patched(&link(&t, &entry, &args), "large type removed");
            assert_eq!(pdb_len(&t), before);
            equal_to_scratch_retained(&t, &entry, &args);
        }
        compile_peer("double", 44);
        assert_patched(&link(&t, &entry, &args), "peer code edit");
        equal_to_scratch_retained(&t, &entry, &args);
        // The peer's type allocation/ownership proof was retired.
        compile_peer("long long", 44);
        assert_full(&link(&t, &entry, &args), "peer type edit");
        equal_to_scratch_retained(&t, &entry, &args);
    }
}

#[test]
fn new_inlinee_ids_repair_later_module_symbols_and_inlinee_lines() {
    let Some(t) = P::with_tools() else { return };
    let debug_o2 = ["-g", "-gcodeview", "-O2"];
    let compile = |call: bool| {
        t.cc_flags(
            X64,
            "entry.c",
            &format!(
                "static __forceinline int added(int v){{return v+3;}} int entry(void){{volatile int value=42;{}return value;}}",
                if call { "value=added(value);" } else { "" }
            ),
            &debug_o2,
        )
    };
    let entry = compile(false);
    let peer = t.cc_flags(
        X64,
        "peer.c",
        "static __forceinline int twice(int v){return v*2;} int peer(int v){return twice(v)+1;}",
        &debug_o2,
    );
    let args = [peer.to_str().unwrap(), "/include:peer", "/pdbaltpath:app.pdb"];
    link(&t, &entry, &args);
    for call in [true, false, true, false] {
        compile(call);
        assert_patched(&link(&t, &entry, &args), &format!("call={call}"));
        equal_to_scratch_retained(&t, &entry, &args);
        assert_exit(&t, if call { 45 } else { 42 });
    }
}

/// The `/MANIFESTINPUT` merger's result is kept beside the cache, so an
/// unchanged relink stays a null link, and a changed manifest reaches the image.
#[test]
fn merged_manifests_keep_null_links() {
    let Some(t) = P::with_tools() else { return };
    let object = t.cc("entry.c", "int entry(void){return 42;}");
    let manifest = t.path("app.manifest");
    let write = |name: &str| {
        std::fs::write(
            &manifest,
            format!(r#"<assembly xmlns="urn:schemas-microsoft-com:asm.v1" manifestVersion="1.0"><dependency><dependentAssembly><assemblyIdentity type="win32" name="{name}" version="6.0.0.0" processorArchitecture="*" publicKeyToken="6595b64144ccf1df" language="*"/></dependentAssembly></dependency></assembly>"#),
        )
        .unwrap();
    };
    write("Microsoft.Windows.Common-Controls");
    let extra = ["/MANIFEST:EMBED".to_owned(), format!("/MANIFESTINPUT:{}", manifest.display())];
    let extra: Vec<_> = extra.iter().map(String::as_str).collect();
    assert_full(&link(&t, &object, &extra), "first link");
    assert!(null(&link(&t, &object, &extra)));
    write("Example.Replacement");
    assert_full(&link(&t, &object, &extra), "edited manifest");
    let resource = pe_section_bytes(&t.path("app.exe"), b".rsrc");
    let xml = String::from_utf8_lossy(&resource);
    assert!(xml.contains("Example.Replacement"), "{xml}");
    assert!(!xml.contains("Common-Controls"), "{xml}");
    assert!(null(&link(&t, &object, &extra)));
}

/// rustc deletes the image and its PDB before every link. On Windows the
/// copies kept beside the cache take their place, so the relink still
/// null-links or patches; elsewhere it links in full.
#[test]
fn deleted_outputs_are_restored_from_the_kept_copies() {
    let Some(t) = P::with_tools() else { return };
    keep_cache_beside(&t);
    let source = |value: u32| format!("int entry(void){{return {value};}}");
    let object = cv(&t, "entry.c", &source(42));
    link(&t, &object, &[]);
    let remove = || {
        fs::remove_file(t.path("app.exe")).unwrap();
        fs::remove_file(t.path("app.pdb")).unwrap();
    };
    remove();
    let out = link(&t, &object, &[]);
    assert_eq!(null(&out), cfg!(windows), "{}", stderr(&out));
    assert_exit(&t, 42);
    cv(&t, "entry.c", &source(43));
    remove();
    let out = link(&t, &object, &[]);
    assert_eq!(patched(&out), cfg!(windows), "{}", stderr(&out));
    assert_exit(&t, 43);
    equal_to_scratch(&t, &object, &[]);
}

/// rustc passes `symbols.o` from a fresh `rustcXXXXXX` directory on every
/// link. It keeps one stable name, so relinks still null-link and patch.
#[test]
fn rustc_temporary_symbols_object_keeps_relinks_incremental() {
    let Some(t) = P::with_tools() else { return };
    let entry = |value: u32| cv(&t, "entry.c", &format!("int peer(void);int entry(void){{return peer()+{value};}}"));
    let object = entry(3);
    let symbols = |dir: &str| {
        fs::create_dir_all(t.path(dir)).unwrap();
        let built = t.cc("symbols.c", "int peer(void){return 39;}");
        let moved = t.path(&format!("{dir}/symbols.o"));
        fs::rename(&built, &moved).unwrap();
        moved
    };
    let first = symbols("rustcAb12Cd");
    link(&t, &object, &[first.to_str().unwrap()]);
    fs::remove_dir_all(t.path("rustcAb12Cd")).unwrap();
    let second = symbols("rustcZz98Yx");
    let out = link(&t, &object, &[second.to_str().unwrap()]);
    // A rebuilt symbols.o may differ in its timestamp only; it then patches.
    assert!(null(&out) || patched(&out), "{}", stderr(&out));
    assert_exit(&t, 42);
    fs::remove_dir_all(t.path("rustcZz98Yx")).unwrap();
    let third = symbols("rustcQq11Ww");
    entry(4);
    let out = link(&t, &object, &[third.to_str().unwrap()]);
    assert_patched(&out, "edit beside a moved symbols object");
    assert_exit(&t, 43);
    equal_to_scratch(&t, &object, &[third.to_str().unwrap()]);
}

/// An incremental link without a PDB, so the re-placing patch may apply.
fn link_nopdb(t: &P, objects: &[&Path]) -> Output {
    run_link(&mut nopdb_command(t, objects))
}

fn stats_command(t: &P, flags: &[&str]) -> Command {
    let mut command = Command::new(bald_executable());
    command
        .args(["--no-fork", "--stats", "/incremental", "/entry:entry", "/subsystem:console", "/nodefaultlib"])
        .args(flags)
        .path_arg("/out", &t.path("app.exe"))
        .env_remove("BALD_CACHE");
    command
}

fn nopdb_command(t: &P, objects: &[&Path]) -> Command {
    let mut command = stats_command(t, &[]);
    command.args(objects);
    command
}

fn scratch_nopdb(t: &P, objects: &[&Path], cache: impl AsRef<std::ffi::OsStr>) {
    run_link(
        Command::new(bald_executable())
            .args(["--no-fork", "/incremental", "/entry:entry", "/subsystem:console", "/nodefaultlib"])
            .path_arg("/out", &t.path("scratch.exe"))
            .args(objects)
            .env("BALD_CACHE", cache),
    );
}

/// A function that outgrows its slot moves to the reserve, and its old
/// address becomes a jump, so callers in unchanged objects still reach it.
#[test]
fn re_placed_functions_keep_their_old_address_through_a_jump() {
    let Some(t) = P::with_tools() else { return };
    // The unchanged object takes helper's address: the pointer must still
    // reach it after it moves.
    let entry = t.cc_flags(
        X64,
        "entry.c",
        "int helper(void);static int (*volatile const p)(void)=helper;int entry(void){return p()+1;}",
        &["-O0"],
    );
    let helper = |body: &str| t.cc_flags(X64, "helper.c", body, &["-O0"]);
    // Read-only data from the start, so the image has an .rdata to grow.
    let small = helper("static const char*const s0=\"x\";int helper(void){return 41+(s0[0]-'x');}");
    link_nopdb(&t, &[&entry, &small]);
    assert_exit(&t, 42);
    let grown = helper("int helper(void){volatile int x=0;for(int i=0;i<10;i++){x+=i;x^=i*3;x-=i/2;}return 41+(x&0);}");
    let out = link_nopdb(&t, &[&entry, &grown]);
    assert_patched(&out, "grown function");
    assert!(stderr(&out).contains("re-placing") || patched(&out), "{}", stderr(&out));
    assert_exit(&t, 42);
    // New code, new string data and a new function: all only the changed
    // object references.
    let more = helper(
        "static const char*const s=\"a string literal the old object lacked\";\
         static int extra(int v){return v+(s[0]=='a');}\
         static int (*volatile const table[])(int)={extra};\
         int helper(void){return table[0](40)+1;}",
    );
    check_nopdb_patch(&t, &[&entry, &more], 43, "new sections");
    // The new pointer table is relocated at load time, and every function
    // keeps an unwind record in the sorted exception table.
    let relocs = readobj(&["--coff-basereloc"], &t.path("app.exe"));
    assert!(relocs.contains("DIR64"), "{relocs}");
    let unwind = readobj(&["--unwind"], &t.path("app.exe"));
    let starts: Vec<u64> = unwind
        .lines()
        .filter_map(|line| line.trim().strip_prefix("StartAddress: "))
        .filter_map(|v| {
            u64::from_str_radix(
                v.split_whitespace().last()?.trim_start_matches('(').trim_start_matches("0x").trim_end_matches(')'),
                16,
            )
            .ok()
        })
        .collect();
    // The exception directory, not the section, bounds the table: its
    // reserve follows the records.
    let headers = readobj(&["--file-headers"], &t.path("app.exe"));
    let size = headers
        .lines()
        .find_map(|line| line.trim().strip_prefix("ExceptionTableSize: 0x"))
        .and_then(|v| usize::from_str_radix(v, 16).ok())
        .unwrap();
    let starts = &starts[..size / 12];
    assert!(starts.len() >= 2 && starts.is_sorted(), "{starts:x?}");
    // Shrinking back fits the old slot again.
    let small = helper("static const char*const s0=\"x\";int helper(void){return 41+(s0[0]-'x');}");
    check_nopdb_patch(&t, &[&entry, &small], 42, "shrunk");
}

/// A patch raised the alignment in `_tls_used` only to that of the changed
/// objects' `.tls` sections, though others needed more, when the patch itself
/// brought the directory. The loader then misaligns each thread's copy. GNU
/// ld leaves the field at zero, with the same effect, and Bald did too under
/// that name until 2026-12.
#[test]
fn patches_keep_the_tls_alignment_of_a_full_link() {
    let Some(t) = P::with_tools() else { return };
    for (target, gnu) in [(X64, false), ("x86_64-w64-mingw32", true)] {
        let object = |name: &str, body: &str| {
            t.cc_flags(target, &format!("{name}{}.c", u8::from(gnu)), body, &["-O1", "-fno-emulated-tls"])
        };
        let aligned =
            object("aligned", "_Thread_local _Alignas(64) int variable = 41;int other(void){return variable;}");
        let main = |directory: bool, value: u32| {
            let used = "struct{void*start,*end,*index,*callbacks;unsigned zero,flags;}_tls_used={&_tls_start,&_tls_end,&_tls_index};";
            let source = format!(
                "unsigned _tls_index;__attribute__((section(\".tls\"))) char _tls_start;\
                 __attribute__((section(\".tls$ZZZ\"))) char _tls_end;{}\
                 int other(void);int entry(void){{return (&_tls_start!=&_tls_end)*0+{value}+0*other();}}",
                if directory { used } else { "" }
            );
            object("main", &source)
        };
        let link = |name: &str, objects: &[&Path], cached: bool| {
            let mut command = Command::new(bald_executable());
            command.args(["--no-fork", "--stats"]);
            if gnu {
                command.args(["-m", "i386pep", "--incremental", "-e", "entry", "-o"]).arg(t.path(name));
            } else {
                command.args(["/incremental", "/entry:entry", "/subsystem:console", "/nodefaultlib"]);
                command.path_arg("/out", &t.path(name));
            }
            command.args(objects);
            if cached {
                command.env_remove("BALD_CACHE")
            } else {
                command.env("BALD_CACHE", "0")
            };
            run_link(&mut command)
        };
        let flags = |name: &str| {
            let dump = readobj(&["--coff-tls-directory"], &t.path(name));
            dump[dump.find("Characteristics").expect("a TLS directory")..].to_owned()
        };
        for first in [true, false] {
            fs::remove_file(t.path("app.exe")).ok();
            link("app.exe", &[&aligned, &main(first, 1)], true);
            let edited = main(true, 2);
            let out = link("app.exe", &[&aligned, &edited], true);
            if first {
                assert_patched(&out, "an edit beside aligned thread-locals");
            }
            link("scratch.exe", &[&aligned, &edited], false);
            assert_eq!(
                flags("app.exe"),
                flags("scratch.exe"),
                "GNU: {gnu}, had a directory: {first}\n{}",
                stderr(&out)
            );
            assert!(flags("app.exe").contains("ALIGN_64BYTES"), "GNU: {gnu}");
        }
    }
}

fn pdbutil(args: &[&str], pdb: &Path) -> String {
    let out = Command::new("llvm-pdbutil").args(args).arg(pdb).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The image's and PDB's GUIDs agree, and the whole PDB reads back.
fn assert_pdb_matches(t: &P) {
    let pdb = t.path("app.pdb");
    pdbutil(&["dump", "-all"], &pdb);
    let summary = pdbutil(&["dump", "-summary"], &pdb);
    let guid = summary
        .lines()
        .find_map(|line| line.trim().strip_prefix("GUID: "))
        .unwrap()
        .trim_matches(['{', '}'])
        .to_ascii_lowercase()
        .replace('-', "");
    let directory = readobj(&["--coff-debug-directory"], &t.path("app.exe"));
    let image_guid = directory
        .lines()
        .find_map(|line| line.trim().strip_prefix("PDBGUID: "))
        .unwrap()
        .trim_matches(['(', ')', '{', '}'])
        .to_ascii_lowercase();
    // Older readobj prints the bytes, where a GUID's first three fields are
    // little-endian; newer readobj prints the GUID itself.
    let b: Vec<&str> = image_guid.split_whitespace().collect();
    let image_guid = if b.len() == 16 {
        let order = [3, 2, 1, 0, 5, 4, 7, 6, 8, 9, 10, 11, 12, 13, 14, 15];
        order.iter().map(|&i| b[i]).collect::<String>()
    } else {
        image_guid.replace('-', "")
    };
    assert_eq!(guid, image_guid, "{summary}\n{directory}");
}

fn indirect_helper_entry(t: &P) -> PathBuf {
    cv(t, "entry.c", "int helper(void);static int (*volatile const p)(void)=helper;int entry(void){return p()+1;}")
}

/// Re-placed objects bring their PDB modules, contributions and procedure
/// references along, and the image and PDB stay paired.
#[test]
fn re_placed_objects_update_the_pdb() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let entry = indirect_helper_entry(&t);
    let helper = |body: &str| cv(&t, "helper.c", body);
    let small = helper("static const char*const s0=\"x\";int helper(void){return 41+(s0[0]-'x');}");
    let extra = [entry.to_str().unwrap()];
    link_replacing(&t, &small, &extra);
    assert_exit(&t, 42);
    let grown = helper(
        "static const char*const s0=\"x\";\
         int helper(void){volatile int x=0;for(int i=0;i<10;i++){x+=i;x^=i*3;x-=i/2;}return 41+(x&0)+(s0[0]-'x');}",
    );
    check_replacing_patch(&t, &grown, &extra, 42, "grown function");
    assert_pdb_matches(&t);
    let more = helper(
        "static const char*const s0=\"x\";\
         static int extra_value(int v){return v+(s0[0]=='x');}\
         int helper(void){return extra_value(41);}",
    );
    check_replacing_patch(&t, &more, &extra, 43, "new function");
    assert_pdb_matches(&t);
    let globals = pdbutil(&["dump", "-globals"], &t.path("app.pdb"));
    assert!(globals.contains("extra_value") && globals.contains("helper"), "{globals}");
}

/// A struct whose layout an edit changes resolves to its new layout after
/// the re-placing patch, as in a fresh PDB: the superseded definition is
/// left a forward reference, and its global S_UDT leaves the globals hash.
#[test]
fn re_placed_types_retire_their_superseded_definitions() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let entry = indirect_helper_entry(&t);
    let helper = |fields: &str| {
        cv(
            &t,
            "helper.c",
            &format!(
                "typedef struct Shape {{ {fields} }} Shape;\nShape shape;\n\
                 int helper(void){{ return 41 + (int)sizeof(shape) * 0 + shape.a; }}\n"
            ),
        )
    };
    let extra = [entry.to_str().unwrap()];
    link_replacing(&t, &helper("int a;"), &extra);
    // Each edit supersedes the definition the previous patch appended.
    for (fields, size) in [("int a; double b; long long c;", 24), ("int a; char d;", 8)] {
        check_replacing_patch(&t, &helper(fields), &extra, 42, "changed struct layout");
        assert_pdb_matches(&t);
        let (definitions, udts) = shape_layouts(&t, size);
        assert_eq!((definitions, udts), (1, 1));
    }
}

/// One edit takes a type from one object to another. The object it leaves was
/// its last user, until the other, whose types are merged later (or earlier,
/// on the way back), takes it up: its definition stays.
#[test]
fn a_type_that_moves_between_re_placed_objects_keeps_its_definition() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let entry = cv(
        &t,
        "entry.c",
        "int helper(void), other(void);static int (*volatile const p[])(void)={helper,other};\
         int entry(void){return p[0]()+p[1]()+2;}",
    );
    let object = |name: &str, shaped: bool, step: usize| {
        let body = if shaped {
            format!(
                "typedef struct Shape {{ int a; double b; }} Shape;\nstatic volatile Shape shape;\n\
                 int {name}(void){{ shape.a = {step}; return 20 + shape.a - {step}; }}\n"
            )
        } else {
            format!("int {name}(void){{ return 20 + {step} - {step}; }}\n")
        };
        cv(&t, &format!("{name}.c"), &body)
    };
    for step in 0..5usize {
        let helper = object("helper", step.is_multiple_of(2), step);
        let other = object("other", step % 2 == 1, step);
        let extra = [other.to_str().unwrap(), entry.to_str().unwrap()];
        if step == 0 {
            link_replacing(&t, &helper, &extra);
        } else {
            check_replacing_patch(&t, &helper, &extra, 42, "a type in another object");
        }
        assert_pdb_matches(&t);
        assert_eq!(shape_layouts(&t, 16), (1, 1), "step {step}");
    }
}

/// The PDB's `Shape` definitions all have `size` bytes, as do those its
/// forward references and global S_UDTs name, and its type hashes match
/// its records: the counts of definitions and S_UDTs.
fn shape_layouts(t: &P, size: u32) -> (usize, usize) {
    let pdb = t.path("app.pdb");
    let types = pdbutil(&["dump", "-types"], &pdb);
    // Each LF_STRUCTURE `Shape`: its index, and the line naming its options.
    let lines: Vec<&str> = types.lines().collect();
    let shapes: Vec<(&str, &str)> = lines
        .iter()
        .enumerate()
        .filter(|(_, line)| line.contains("LF_STRUCTURE") && line.ends_with("`Shape`"))
        .map(|(i, line)| {
            let options = lines[i..].iter().find(|l| l.contains("options:")).unwrap();
            (line.trim().split(' ').next().unwrap(), options.trim())
        })
        .collect();
    let definitions: Vec<&str> = shapes
        .iter()
        .filter(|(_, options)| !options.contains("forward ref"))
        .map(|(index, options)| {
            assert!(options.ends_with(&format!("sizeof {size}")), "{types}");
            *index
        })
        .collect();
    // Every forward reference resolves to a current definition.
    for (_, options) in shapes.iter().filter(|(_, o)| o.contains("forward ref (")) {
        let target = options.split(['>', ')']).nth(1).unwrap().trim();
        assert!(definitions.contains(&target), "{options}\n{types}");
    }
    let globals = pdbutil(&["dump", "-globals"], &pdb);
    let udts: Vec<&str> = globals
        .split("S_UDT [size = 16] `Shape`")
        .skip(1)
        .map(|udt| udt.trim_start().strip_prefix("original type = ").unwrap())
        .map(|udt| udt.split_whitespace().next().unwrap())
        .collect();
    assert!(udts.iter().all(|udt| definitions.contains(udt)), "{globals}\n{types}");
    // The PDB's hashes stay consistent with its records.
    let extras = pdbutil(&["dump", "-types", "-type-extras"], &pdb);
    assert!(!extras.contains("our hash"), "{extras}");
    (definitions.len(), udts.len())
}

/// A link with precompiled types (LF_PRECOMP and LF_ENDPRECOMP, as MSVC's
/// /Yc and /Yu write them) records no module's type map, but keeps use
/// counts, so it still takes re-placing patches. The first edit of an
/// object keeps its old graph counted; from then on what it stops using
/// retires, and its old S_UDTs always leave the globals.
#[test]
fn precompiled_type_links_take_re_placing_patches() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let pch = t.cc(
        "pch.s",
        ".text\n.globl pch_anchor\npch_anchor:\nret\n.section .debug$P,\"dr\"\n.long 4\n\
         .short 10, 0x1001\n.long 0x74\n.short 1\n.byte 0xf2, 0xf1\n.short 6, 0x0014\n\
         .long 42\n.short 10, 0x1002\n.long 0x1000, 0x1000c\n",
    );
    let consumer = t.cc(
        "consumer.s",
        ".text\n.globl entry\nentry:\ncall helper\nret\n.section .debug$T,\"dr\"\n.long 4\n\
         .short 2f-1f\n1:\n.short 0x1509\n.long 0x1000, 1, 42\n.asciz \"C:\\\\old\\\\pch.obj\"\n\
         .p2align 2, 0xf1\n2:\n.short 10, 0x1002\n.long 0x1000, 0x1000c\n",
    );
    let helper = |fields: &str, value: u32| {
        cv(
            &t,
            "helper.c",
            &format!(
                "typedef struct Shape {{ {fields} }} Shape;\nShape s;\n\
                 int helper(void){{ return {value} + s.a; }}\n"
            ),
        )
    };
    let extra = [consumer.to_str().unwrap(), pch.to_str().unwrap(), "/pdbaltpath:app.pdb"];
    link_replacing(&t, &helper("int a;", 42), &extra);
    // Each Shape definition's size, and the S_UDTs naming Shape.
    let shapes = || {
        let pdb = t.path("app.pdb");
        let types = pdbutil(&["dump", "-types"], &pdb);
        let lines: Vec<&str> = types.lines().collect();
        let sizes: Vec<String> = (lines.iter().enumerate())
            .filter(|(_, line)| line.contains("LF_STRUCTURE") && line.ends_with("`Shape`"))
            .map(|(i, _)| lines[i..].iter().find(|l| l.contains("options:")).unwrap())
            .filter(|options| !options.contains("forward ref"))
            .map(|options| options.rsplit("sizeof ").next().unwrap().to_owned())
            .collect();
        let globals = pdbutil(&["dump", "-globals"], &pdb);
        (sizes, globals.matches("S_UDT [size = 16] `Shape`").count())
    };
    for (fields, size, value) in [("int a; double b;", "16", 42), ("int a; char c;", "8", 43)] {
        check_replacing_patch(
            &t,
            &helper(fields, value),
            &extra,
            value as i32,
            "changed struct layout beside precompiled types",
        );
        assert_pdb_matches(&t);
        let extras = pdbutil(&["dump", "-types", "-type-extras"], &t.path("app.pdb"));
        assert!(!extras.contains("our hash"), "{extras}");
        let (sizes, udts) = shapes();
        assert!(sizes.contains(&size.to_owned()), "{sizes:?}");
        assert_eq!(udts, 1);
    }
    // The second edit retired the definition the first appended.
    assert!(!shapes().0.contains(&"16".to_owned()));
}

/// A struct in a header several objects include changes layout and they
/// all rebuild: the definition they shared retires when the last of them
/// stops using it, and its S_UDT leaves the globals hash.
#[test]
fn re_placed_shared_header_types_retire_once_no_module_uses_them() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let entry = cv(
        &t,
        "entry.c",
        "int fa(void);int fb(void);static int (*volatile const p)(void)=fa;\
         int entry(void){return p()+fb();}",
    );
    let user = |name: &str, fields: &str| {
        fs::write(t.path("shape.h"), format!("typedef struct Shape {{ {fields} }} Shape;\n")).unwrap();
        cv(
            &t,
            &format!("{name}.c"),
            &format!(
                "#include \"shape.h\"\nShape s{name};\n\
                 int f{name}(void){{ return 21 + s{name}.a; }}\n"
            ),
        )
    };
    let objects = |fields: &str| [user("a", fields), user("b", fields)];
    let [a, b] = objects("int a;");
    let extra = [b.to_str().unwrap(), entry.to_str().unwrap()];
    link_replacing(&t, &a, &extra);
    for (fields, size) in [("int a; double b; long long c;", 24), ("int a; char d;", 8)] {
        let [a, b] = objects(fields);
        let extra = [b.to_str().unwrap(), entry.to_str().unwrap()];
        check_replacing_patch(&t, &a, &extra, 42, "changed header struct layout");
        assert_pdb_matches(&t);
        let (definitions, udts) = shape_layouts(&t, size);
        assert!(definitions >= 1 && udts >= 1, "{definitions} {udts}");
    }
}

/// A re-placing patch that removes the image's last base relocation drops
/// `.reloc` and its directory, as a full link of the same inputs writes no
/// `.reloc`; the next patch can recreate it in the spare section header.
#[test]
fn re_placing_away_the_last_base_relocation_drops_reloc() {
    let Some(t) = P::with_tools() else { return };
    let entry = cv(&t, "entry.c", "int helper(void);int entry(void){return helper();}");
    let helper = |body: &str| cv(&t, "helper.c", body);
    let pointer = "int d=41;int*volatile p=&d;int helper(void){return *p+1;}";
    let plain = "int d=41;long long volatile p=5;int helper(void){return d+(int)p-4;}";
    let extra = [entry.to_str().unwrap()];
    let headers = |name: &str| {
        let dump = readobj(&["--file-headers"], &t.path(name));
        dump.lines().skip_while(|line| !line.contains("ImageFileHeader")).collect::<Vec<_>>().join("\n")
    };
    let object = helper(pointer);
    assert_full(&link_replacing(&t, &object, &extra), "first link");
    assert!(headers("app.exe").contains("BaseRelocationTableSize: 0xC"));
    helper(plain);
    check_replacing_patch(&t, &object, &extra, 42, "relocation removed");
    link_scratch(&t, &object, &extra);
    assert_eq!(headers("app.exe"), headers("scratch.exe"));
    assert!(headers("app.exe").contains("BaseRelocationTableSize: 0x0"));
    let sections = readobj(&["--sections"], &t.path("app.exe"));
    assert!(!sections.contains(".reloc"), "{sections}");
    helper(pointer);
    check_replacing_patch(&t, &object, &extra, 42, "relocation needed again");
    assert!(headers("app.exe").contains("BaseRelocationTableSize: 0xC"));
}

#[test]
fn re_placing_refreshes_load_config_size_in_headers() {
    let Some(t) = P::with_tools() else { return };
    let config = |size: u32, value: u32| {
        format!(
            "struct Config {{ unsigned size; unsigned bytes[7]; }}; struct Config _load_config_used = {{ {size}, {{0}} }};\
             int entry(void){{return {value};}} int pad{value}(void){{return {value};}}"
        )
    };
    let o = t.cc("entry.c", &config(16, 1));
    link_replacing(&t, &o, &[]);
    for (size, value) in [(24, 2), (16, 3)] {
        t.cc("entry.c", &config(size, value));
        assert_patched(&link_replacing(&t, &o, &[]), "load config");
        let image = t.path("app.exe");
        let (rva, actual_size) = pe_data_directory(&image, 10);
        assert_eq!(actual_size, size);
        let config_bytes = read_at_rva(&image, u64::from(rva), size as usize);
        assert_eq!(Le::get_at::<u32>(&config_bytes, 0), size);
        assert_pdb_matches(&t);
        assert!(null(&link_replacing(&t, &o, &[])));
        assert_ok(&incremental(&t, "fresh").arg(&o).env("BALD_CACHE", "0").output().unwrap());
        let fresh = t.path("fresh.exe");
        let (fresh_rva, fresh_size) = pe_data_directory(&fresh, 10);
        assert_eq!(actual_size, fresh_size);
        assert_eq!(config_bytes, read_at_rva(&fresh, u64::from(fresh_rva), fresh_size as usize));
        assert_exit(&t, value as i32);
    }
}

/// An edit that newly calls an archive member the image lacks pulls it in,
/// when the member asks only for libraries the link has (MSVC objects'
/// `/DEFAULTLIB:libcmt.lib`) and its place in load order has no effect;
/// one asking for a library the link lacks links in full.
#[test]
fn a_member_newly_called_is_pulled_in() {
    let Some(t) = P::with_tools() else { return };
    let helper = t.cc("helper.s", ".text\n.globl helper\nhelper: movl $2,%eax\nretq\n");
    let helper = t.llvm_ar("helper.lib", &[&helper]);
    let spare = t.cc("spare.s", ".text\n.globl spare\nspare: retq\n");
    t.llvm_ar("spare.lib", &[&spare]);
    let member = |name: &str, library: &str| {
        t.cc(
            &format!("{name}.s"),
            &format!(
                ".text\n.globl {name}\n{name}: movl $42,%eax\nretq\n\
                 .section .drectve,\"yn\"\n.ascii \" /DEFAULTLIB:{library}\"\n"
            ),
        )
    };
    let (linked, other) = (member("linked", "helper.lib"), member("other", "spare.lib"));
    // A member already linked (`user`, as mbedtls's) starts to call another.
    let user = |call: &str| {
        let user = t.cc(
            "user.s",
            &format!(
                ".text\n.globl user\nuser: subq $40,%rsp\n{call}addq $40,%rsp\nretq\n\
                 .section .drectve,\"yn\"\n.ascii \" /DEFAULTLIB:helper.lib\"\n"
            ),
        );
        t.llvm_ar("members.lib", &[&user, &linked, &other])
    };
    let archive = user("movl $2,%eax\n");
    let o = t.cc("entry.s", ".text\n.globl entry\nentry: subq $40,%rsp\ncall helper\ncall user\naddq $40,%rsp\nretq\n");
    let libpath = format!("/libpath:{}", t.path("").display());
    let args = [archive.to_str().unwrap(), helper.to_str().unwrap(), libpath.as_str()];
    link_replacing(&t, &o, &args);
    assert_exit(&t, 2);
    user("call linked\n");
    check_replacing_patch(&t, &o, &args, 42, "a newly called member asking for a linked library");
    user("call linked\ncall other\n");
    assert_full(&link_replacing(&t, &o, &args), "a newly called member asking for a library the link lacks");
    assert_exit(&t, 42);
}

fn comdat(name: &str, kind: &str, body: &str) -> String {
    format!(".section {kind},discard,\"{name}\"\n.globl \"{name}\"\n\"{name}\":\n{body}\n")
}

fn string_literal(text: &str) -> String {
    comdat(&format!("??_C@_05{text}@"), ".rdata,\"dr\"", &format!(".asciz \"{text}\""))
}

/// A version bump renames a string literal (`??_C@`) in the object whose
/// copy the image kept; another object still uses its own copy of the old
/// one. The old copy stays, standing for that object's: CodeView describes
/// no literal, so no debug record changes hands. A function's copy would.
#[test]
fn a_string_literal_another_object_keeps_using_patches() {
    let Some(t) = P::with_tools() else { return };
    let function = |name: &str| comdat(name, ".text,\"xr\"", "movl $7,%eax\nretq");
    let first = |text: &str, f: &str| {
        t.cc("first.s", &format!(".text\n.globl first\nfirst: retq\n{}{}", string_literal(text), function(f)))
    };
    let o = first("hello", "shared_fn");
    let user = t.cc(
        "user.s",
        &format!(
            ".text\n.globl entry\nentry: subq $40,%rsp\ncall first\ncall shared_fn\nleaq \"??_C@_05hello@\"(%rip),%rax\n\
             movzbl (%rax),%eax\naddq $40,%rsp\nretq\n{}{}",
            string_literal("hello"),
            function("shared_fn")
        ),
    );
    let extra = [user.to_str().unwrap()];
    link_replacing(&t, &o, &extra);
    assert_exit(&t, 104);
    first("world", "shared_fn");
    check_replacing_patch(&t, &o, &extra, 104, "a renamed literal another object uses");
    first("world", "other_fn");
    assert_full(&link_replacing(&t, &o, &extra), "a function another object uses");
    assert_exit(&t, 104);
}

/// As above, then the object the kept literal stands for changes, still
/// with its copy: a literal's name spells its contents, so its copy is the
/// image's, which stays.
#[test]
fn a_kept_string_literal_survives_its_providers_edit() {
    let Some(t) = P::with_tools() else { return };
    let first = |text: &str| t.cc("first.s", &format!(".text\n.globl first\nfirst: retq\n{}", string_literal(text)));
    let user = |pad: u32| {
        t.cc(
            "user.s",
            &format!(
                ".text\n.globl entry\nentry: {}leaq \"??_C@_05hello@\"(%rip),%rax\nmovzbl (%rax),%eax\nretq\n{}",
                "nop\n".repeat(pad as usize),
                string_literal("hello")
            ),
        )
    };
    let o = first("hello");
    let u = user(0);
    let extra = [u.to_str().unwrap()];
    link_replacing(&t, &o, &extra);
    assert_exit(&t, 104);
    first("world");
    check_replacing_patch(&t, &o, &extra, 104, "a renamed literal another object uses");
    user(3);
    check_replacing_patch(&t, &o, &extra, 104, "the kept literal's provider changed");
}

/// Godot's version bump: archive members' first edits. One renames the
/// literal whose copy the image has; another, which still has its own copy,
/// changes in the same link, and an unchanged object uses the literal too.
/// The changed member's copy takes the name over, as a full link's would.
#[test]
fn a_literal_a_changed_member_still_uses_patches() {
    let Some(t) = P::with_tools() else { return };
    let first = |text: &str| {
        let body =
            format!(".text\n.globl first\nfirst: leaq \"??_C@_05{text}@\"(%rip),%rax\nretq\n{}", string_literal(text));
        t.llvm_ar("first.lib", &[&t.cc("first.s", &body)])
    };
    let user = |pad: usize| {
        let body = format!(
            ".text\n.globl user\nuser: {}leaq \"??_C@_05hello@\"(%rip),%rax\nretq\n{}",
            "nop\n".repeat(pad),
            string_literal("hello")
        );
        t.llvm_ar("user.lib", &[&t.cc("user.s", &body)])
    };
    let main = t.cc(
        "main.s",
        ".text\n.globl entry\nentry: subq $40,%rsp\ncall first\ncall user\n\
         leaq \"??_C@_05hello@\"(%rip),%rax\nmovzbl (%rax),%eax\naddq $40,%rsp\nretq\n",
    );
    let (a, b) = (first("hello"), user(0));
    let extra = [a.to_str().unwrap(), b.to_str().unwrap()];
    link_replacing(&t, &main, &extra);
    assert_exit(&t, 104);
    first("world");
    user(1);
    check_replacing_patch(&t, &main, &extra, 104, "a renamed literal a changed member has");
}

/// A large table no external name pins (a `static` array: Godot's
/// translations) grows into the room the full link left past it, in place:
/// no reserve holds it.
#[test]
fn a_large_static_table_grows_in_place() {
    let Some(t) = P::with_tools() else { return };
    let table = |len: u32, value: u32| {
        t.cc(
            "entry.s",
            &format!(
                ".text\n.globl entry\nentry: leaq table(%rip),%rax\nmovzbl {}(%rax),%eax\nretq\n\
                 .section .rdata,\"dr\"\ntable: .fill {len},1,{value}\n",
                len - 1
            ),
        )
    };
    let o = table(2 << 20, 3);
    link_replacing(&t, &o, &[]);
    table((2 << 20) + (200 << 10), 42);
    check_replacing_patch(&t, &o, &[], 42, "a grown static table");
}

/// A name in an empty section, which nothing refers to (the CRT's
/// `memcpy_$fo$`), keeps no boundary: an object after it may grow.
#[test]
fn an_unreferenced_name_in_an_empty_section_keeps_no_boundary() {
    let Some(t) = P::with_tools() else { return };
    let marker = |t: &P| t.cc("marker.s", ".section .bss,\"bw\"\n.globl marker\nmarker:\n");
    let code = |t: &P, body: &str, bss: u32| {
        let source = format!(
            ".text\n.globl entry\nentry: {body}\nretq\n\
             .section .bss,\"bw\"\n.globl buffer\nbuffer: .zero {bss}\n"
        );
        t.cc("entry.s", &source)
    };
    let unreferenced = marker(&t);
    let entry = code(&t, "movl $1,%eax", 4);
    let extra = [entry.to_str().unwrap()];
    link_replacing(&t, &unreferenced, &extra);
    code(&t, "movl $42,%eax", 12);
    check_replacing_patch(&t, &unreferenced, &extra, 42, "a grown .bss after an unreferenced marker");

    // A referenced marker belongs at the start of the buffer. The code
    // returns the supplied value only if the addresses match.
    let t = P::new();
    let referenced = marker(&t);
    let probe =
        |value: u32| format!("leaq buffer(%rip),%rax\nleaq marker(%rip),%rcx\nsubq %rcx,%rax\naddl ${value},%eax");
    let entry = code(&t, &probe(1), 4);
    let extra = [entry.to_str().unwrap()];
    link_replacing(&t, &referenced, &extra);
    assert_exit(&t, 1);
    code(&t, &probe(42), 12);
    link_replacing(&t, &referenced, &extra);
    assert_exit(&t, 42);
}

/// A one-resource `.res` file: RCDATA 1, US English, holding `data`.
fn resource_file(data: &[u8]) -> Vec<u8> {
    resource_with_id(1, data)
}

fn resource_with_id(id: u16, data: &[u8]) -> Vec<u8> {
    let mut out = vec![0, 0, 0, 0, 32, 0, 0, 0, 255, 255, 0, 0, 255, 255, 0, 0];
    out.resize(32, 0);
    out.extend_from_slice(&(data.len() as u32).to_le_bytes());
    out.extend_from_slice(&32u32.to_le_bytes());
    for value in [0xffff, 10, 0xffff, id] {
        out.extend_from_slice(&u16::to_le_bytes(value));
    }
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&0x30u16.to_le_bytes());
    out.extend_from_slice(&0x409u16.to_le_bytes());
    out.extend_from_slice(&[0; 8]);
    out.extend_from_slice(data);
    out.resize(out.len().next_multiple_of(4), 0);
    out
}

/// The bytes of an image's first resource, found through its resource
/// directory as the loader does: type, name, language, data entry.
fn first_resource(image: &Path) -> Vec<u8> {
    let (root, size) = pe_data_directory(image, 2);
    let tree = read_at_rva(image, u64::from(root), size as usize);
    let mut at = 0usize;
    for _ in 0..3 {
        let entry = at + 16;
        at = (Le::get_at::<u32>(&tree, entry + 4) & 0x7fff_ffff) as usize;
    }
    let (rva, len) = (Le::get_at::<u32>(&tree, at), Le::get_at::<u32>(&tree, at + 4));
    read_at_rva(image, u64::from(rva), len as usize)
}

/// A version bump rewrites a `.res` input: the patch builds the resources
/// again and lays them out as a changed object's.
#[test]
fn a_changed_res_input_patches() {
    let Some(t) = P::with_tools() else { return };
    let o = t.cc("entry.s", ".text\n.globl entry\nentry: movl $42,%eax\nretq\n");
    let res = t.path("app.res");
    fs::write(&res, resource_file(b"version 4.5.3")).unwrap();
    let extra = [res.to_str().unwrap()];
    link_replacing(&t, &o, &extra);
    assert_eq!(first_resource(&t.path("app.exe")), b"version 4.5.3");
    fs::write(&res, resource_file(b"version 4.5.4 candidate")).unwrap();
    assert_patched(&link_replacing(&t, &o, &extra), "a changed .res input");
    assert_eq!(first_resource(&t.path("app.exe")), b"version 4.5.4 candidate");
    assert_exit(&t, 42);
}

/// Rebuilding a resource section reads the untouched files again.
#[test]
fn a_changed_resource_keeps_the_other_resource_under_chroot() {
    let Some(t) = P::with_tools() else { return };
    let root = t.path("root");
    fs::create_dir(&root).unwrap();
    let entry = t.cc("entry.s", ".text\n.globl entry\nentry: ret\n");
    fs::copy(entry, root.join("entry.obj")).unwrap();
    fs::write(root.join("other.res"), resource_with_id(2, b"unchanged")).unwrap();
    let link = |output: &str, cache: &Path| {
        run_link(
            Command::new(bald_executable())
                .current_dir(t.path(""))
                .arg(format!("--chroot={}", root.display()))
                .args([
                    "--no-fork",
                    "--stats",
                    "--incremental",
                    "/nodefaultlib",
                    "/entry:entry",
                    "/subsystem:console",
                    "/timestamp:0",
                ])
                .args(["/entry.obj", "/changed.res", "/other.res", "-o", output])
                .env("BALD_CACHE", cache),
        )
    };
    fs::write(root.join("changed.res"), resource_file(b"original")).unwrap();
    let cache = t.path("cache");
    link("/out", &cache);
    fs::write(root.join("changed.res"), resource_file(b"new data")).unwrap();
    assert_patched(&link("/out", &cache), "one rooted resource changed");
    link("/fresh", Path::new("0"));
    assert_eq!(first_resource(&root.join("out")), b"new data");
    assert!(fs::read(root.join("out")).unwrap() == fs::read(root.join("fresh")).unwrap());
    assert!(null(&link("/out", &cache)));
}

/// The image's header names where the resource directory starts. Resources
/// that return after an empty `.res` do not go beside the empty directory.
#[test]
fn resources_that_return_start_where_the_header_points() {
    let Some(t) = P::with_tools() else { return };
    let o = t.cc("entry.s", ".text\n.globl entry\nentry: movl $42,%eax\nretq\n");
    let res = t.path("app.res");
    let extra = [res.to_str().unwrap()];
    fs::write(&res, resource_file(b"version 4.5.3")).unwrap();
    link_replacing(&t, &o, &extra);
    // Only the empty entry every `.res` starts with.
    fs::write(&res, &resource_file(b"")[..32]).unwrap();
    assert_patched(&link_replacing(&t, &o, &extra), "a .res input without resources");
    fs::write(&res, resource_file(b"version 4.5.4")).unwrap();
    link_replacing(&t, &o, &extra);
    assert_eq!(first_resource(&t.path("app.exe")), b"version 4.5.4");
}

/// Re-placing refuses COMDATs selected by contents and a damaged state.
#[test]
fn re_placing_refuses_content_comdats_and_damaged_state() {
    let Some(t) = P::with_tools() else { return };
    let code = |t: &P, value: u32, data: &str| {
        let source = format!(
            ".text\n.globl entry\nentry: movl ${value},%eax\nretq\n.fill {value},1,0x90\n\
             .section .rdata,\"dr\",{data}"
        );
        t.cc("entry.s", &source)
    };
    let exact = |value| code(&t, value, &format!("same_contents,key\n.globl key\nkey: .long {value}\n"));
    let o = exact(1);
    link_replacing(&t, &o, &[]);
    exact(70);
    assert_fallback(&link_replacing(&t, &o, &[]), "exact-match COMDAT", "selected by its contents");

    // An edit that leaves such a COMDAT as it was (a C++ vtable with RTTI,
    // say) leaves its selection as it was: it patches.
    let t = P::new();
    const TABLE: &str = "largest,table\n.globl table\ntable: .long 7\n";
    let o = code(&t, 1, TABLE);
    link_replacing(&t, &o, &[]);
    code(&t, 42, TABLE);
    check_replacing_patch(&t, &o, &[], 42, "unchanged largest COMDAT");

    // Nor does it when the edit also discards a new copy of an ANY COMDAT
    // an earlier object provides (an inline function the edit started to
    // use): only that discard needs a proof.
    let t = P::new();
    const SHARED: &str = ".section .text$shared,\"xr\",discard,shared\n.globl shared\nshared: movl $5,%eax\nretq\n";
    let first = t.cc("first.s", &format!(".text\n.globl first\nfirst: retq\n{SHARED}"));
    let entry = code(&t, 1, TABLE);
    let extra = [entry.to_str().unwrap()];
    link_replacing(&t, &first, &extra);
    code(&t, 42, &format!("{TABLE}{SHARED}"));
    check_replacing_patch(&t, &first, &extra, 42, "largest COMDAT beside a new discard");

    let t = P::new();
    let o = cv(&t, "entry.c", "int entry(void){return 42;}");
    link_replacing(&t, &o, &[]);
    for name in ["app.exe.bald-cache.pe-patch", "app.exe.bald-cache.pe-incr"] {
        fs::write(t.cache_dir("app.exe").join(name), [0xff; 64]).unwrap();
    }
    cv(&t, "entry.c", "int entry(void){static const char s[]=\"new\";return 40+sizeof s;}");
    assert_full(&link_replacing(&t, &o, &[]), "damaged state");
    assert_exit(&t, 44);
}

fn peer_library(t: &P, body: &str, other: &Path) -> PathBuf {
    t.llvm_ar("peer.lib", &[&cv(t, "peer.c", body), other])
}

/// A hot archive member may add and drop symbols of its own (a new string
/// literal's COMDAT) without the library's changed index forcing a full
/// link; an index change naming any other member still does.
#[test]
fn re_placed_archive_members_may_change_their_own_index_entries() {
    let Some(t) = P::with_tools() else { return };
    let unused = t.cc("unused.c", "int unused(void){return 1;}");
    let entry = cv(&t, "entry.c", "int peer(void);int entry(void){return peer()+2;}");
    let archive = peer_library(&t, "int peer(void){return 40;}", &unused);
    let extra = [archive.to_str().unwrap()];
    link_replacing(&t, &entry, &extra);
    assert_exit(&t, 42);
    // The first edit, which also changes the index, patches as well.
    let literal =
        |text: &str, add: u32| format!("int peer(void){{const char*volatile s=\"{text}\";return {add}+(s[0]=='a');}}");
    peer_library(&t, &literal("a first literal", 40), &unused);
    check_replacing_patch(&t, &entry, &extra, 43, "first member edit");
    peer_library(&t, &literal("a new literal", 40), &unused);
    check_replacing_patch(&t, &entry, &extra, 43, "new literal");
    assert_pdb_matches(&t);
    peer_library(&t, "int peer(void){return 42;}", &unused);
    check_replacing_patch(&t, &entry, &extra, 44, "literal dropped");
    // Another member's new symbol nothing uses selects nothing new.
    let other = t.cc("unused.c", "int unused(void){return 1;}int unused2(void){return 2;}");
    peer_library(&t, "int peer(void){return 41;}", &other);
    check_replacing_patch(&t, &entry, &extra, 43, "another member's new symbol");
}

/// An unlinked member that starts defining a name a later archive provides
/// would take it over in a full link: that links in full.
#[test]
fn unlinked_members_taking_over_names_link_in_full() {
    let Some(t) = P::with_tools() else { return };
    let peer = t.cc("peer.c", "int peer(void){return 40;}");
    let later = t.cc("later.c", "int later(void){return 2;}");
    let first = t.llvm_ar("first.lib", &[&peer]);
    let second = t.llvm_ar("second.lib", &[&later]);
    let entry = t.cc("entry.c", "int peer(void);int later(void);int entry(void){return peer()+later();}");
    link_nopdb(&t, &[&entry, &first, &second]);
    assert_exit(&t, 42);
    let taker = t.cc("taker.c", "int later(void){return 3;}");
    t.llvm_ar("first.lib", &[&peer, &taker]);
    assert_fallback(
        &link_nopdb(&t, &[&entry, &first, &second]),
        "an earlier archive taking a name over",
        "may now select different members",
    );
    assert_exit(&t, 43);
}

/// Re-placed modules may change or drop types, shared ones included: the
/// patch appends their new records and no other module's indices move.
#[test]
fn re_placed_modules_append_changed_types() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let shared = "struct Shared{int a;};";
    let entry = cv(
        &t,
        "entry.c",
        &format!("{shared}int helper(struct Shared*);int entry(void){{struct Shared s={{40}};return helper(&s);}}"),
    );
    let helper = |body: &str| cv(&t, "helper.c", &format!("{shared}{body}"));
    let extra = [entry.to_str().unwrap()];
    link_replacing(
        &t,
        &helper("struct Own{int x;};struct Own own_global={2};int helper(struct Shared*s){return s->a+own_global.x;}"),
        &extra,
    );
    assert_exit(&t, 42);
    let grown = helper(
        "struct Own{int x;long long fresh_field;};struct Own own_global={3,0};\
         int helper(struct Shared*s){return s->a+own_global.x+(int)own_global.fresh_field;}",
    );
    check_replacing_patch(&t, &grown, &extra, 43, "changed type");
    assert_pdb_matches(&t);
    let types = pdbutil(&["dump", "-types"], &t.path("app.pdb"));
    assert!(types.contains("fresh_field"), "{types}");
    // The global's data record follows its new type, once.
    let globals = pdbutil(&["dump", "-globals"], &t.path("app.pdb"));
    assert_eq!(globals.matches("`own_global`").count(), 1, "{globals}");
    // Drop the module's own type and its use of the shared one.
    let dropped = helper("int own_global=44;int helper(struct Shared*s){(void)s;return own_global;}");
    check_replacing_patch(&t, &dropped, &extra, 44, "removed types");
    assert_pdb_matches(&t);
}

fn import_inputs(t: &P, exports: &[&str]) -> Option<[PathBuf; 3]> {
    let kernel32 = t.import_lib("kernel32", exports);
    let ntdll = t.import_lib("ntdll", &["RtlGetCurrentProcessorNumber"])?;
    let kernel32 = kernel32?;
    let entry = cv(
        t,
        "entry.c",
        "unsigned long GetTickCount(void);int helper(void);\
         int entry(void){return helper()+(int)(GetTickCount()&0);}",
    );
    Some([entry, kernel32, ntdll])
}

/// New calls into DLLs bind as a full link would bind them: a new import
/// directory adds their address slots, and a code reference goes through
/// a jump.
#[test]
fn re_placed_objects_may_add_imports() {
    let Some(t) = P::with_tools() else { return };
    let exports = ["GetTickCount", "GetCurrentProcessId", "GetCurrentThreadId"];
    let Some(inputs) = import_inputs(&t, &exports) else { return };
    let extra = inputs.each_ref().map(|path| path.to_str().unwrap());
    let helper = |body: &str| cv(&t, "helper.c", body);
    let object = helper("int helper(void){return 42;}");
    link_replacing(&t, &object, &extra);
    assert_exit(&t, 42);
    helper("unsigned long GetCurrentProcessId(void);int helper(void){return 42+(GetCurrentProcessId()!=0);}");
    check_replacing_patch(&t, &object, &extra, 43, "new code import");
    // Named in the PDB as a full link names them.
    link_scratch(&t, &object, &extra);
    assert_eq!(pdb_publics(&t.path("app.pdb")), pdb_publics(&t.path("scratch.pdb")));
    helper(
        "__declspec(dllimport) unsigned long GetCurrentThreadId(void);\
         __declspec(dllimport) unsigned long RtlGetCurrentProcessorNumber(void);\
         unsigned long GetCurrentProcessId(void);\
         int helper(void){return 42+(GetCurrentThreadId()!=0)+(RtlGetCurrentProcessorNumber()<4096)\
         +(GetCurrentProcessId()==0);}",
    );
    let new_dll = link_replacing(&t, &object, &extra);
    // The cached placement does not authenticate a new DLL's LLD discovery
    // position. Fall back safely while retaining fast edits within a DLL.
    assert!(stderr(&new_dll).contains("a new LLD DLL group has no authenticated discovery order"));
    assert!(!stderr(&new_dll).contains(" pe-replace:"));
    assert_exit(&t, 44);
    assert_pdb_matches(&t);
    let imports = readobj(&["--coff-imports"], &t.path("app.exe"));
    for name in
        ["GetTickCount", "GetCurrentProcessId", "GetCurrentThreadId", "RtlGetCurrentProcessorNumber", "ntdll.dll"]
    {
        assert!(imports.contains(name), "{name}: {imports}");
    }
    // The PDB names the new address slots and jumps.
    let publics = pdb_publics(&t.path("app.pdb"));
    for name in [
        "GetCurrentProcessId",
        "__imp_GetCurrentProcessId",
        "__imp_GetCurrentThreadId",
        "__imp_RtlGetCurrentProcessorNumber",
    ] {
        assert!(publics.is_empty() || publics.iter().any(|p| p == name), "{name}: {publics:?}");
    }
}

/// lld-link gives an imported function its jump, and the jump's public symbol,
/// even when code reaches the function only through its address slot.
#[test]
fn an_import_a_patch_adds_by_its_address_slot_gets_a_jump() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let Some(inputs) = import_inputs(&t, &["GetTickCount", "GetCurrentProcessId"]) else { return };
    let extra = inputs.each_ref().map(|path| path.to_str().unwrap());
    let helper = |body: &str| cv(&t, "helper.c", body);
    let object = helper("int helper(void){return 42;}");
    link_replacing(&t, &object, &extra);
    helper(
        "__declspec(dllimport) unsigned long GetCurrentProcessId(void);\
         int helper(void){return 42+(GetCurrentProcessId()!=0);}",
    );
    check_replacing_patch(&t, &object, &extra, 43, "new import by its slot");
    link_scratch(&t, &object, &extra);
    let publics = pdb_publics(&t.path("app.pdb"));
    assert!(publics.iter().any(|name| name == "GetCurrentProcessId"), "{publics:?}");
    assert_eq!(publics, pdb_publics(&t.path("scratch.pdb")));
    assert_eq!(pdb_thunks(&t.path("app.pdb")), pdb_thunks(&t.path("scratch.pdb")));
}

/// The delay-load helper is called by the thunks that the linker makes, which
/// no patch rewrites: they reach it at its old address when it moves.
#[test]
fn a_moved_delay_load_helper_still_serves_its_thunks() {
    let Some(t) = P::with_tools() else { return };
    let Some(absent) = t.import_lib("absent", &["bound"]) else { return };
    let entry = cv(&t, "entry.c", "int bound(void);int entry(void){return bound();}");
    let extra = [entry.to_str().unwrap(), absent.to_str().unwrap(), "/delayload:absent.dll"];
    // What precedes the helper in its section decides where the helper is.
    let helper = |value: i32, before: &str| {
        let bound = format!("static int found(void){{volatile int x=0;{before}return {value}+(x&0);}}");
        let load = "void *__delayLoadHelper2(const void *from,void **slot){return *slot=(void*)found;}";
        cv(&t, "helper.c", &(bound + load))
    };
    let object = helper(42, "");
    link_replacing(&t, &object, &extra);
    let runs = |code| assert_exit_in_prefix(&t.path("app.exe"), &t.path("wineprefix"), code);
    runs(42);
    helper(43, &"x+=3;".repeat(400));
    check_replacing_patch(&t, &object, &extra, 43, "moved delay-load helper");
    runs(43);
}

/// Each `S_THUNK32` of a PDB, with its module's name and object, and its
/// size: lld-link's import modules.
fn pdb_thunks(pdb: &Path) -> Vec<String> {
    let dump = pdbutil(&["dump", "-modules", "-symbols"], pdb);
    let mut objects = std::collections::BTreeMap::new();
    let (mut module, mut thunks) = (String::new(), Vec::new());
    let mut part = "";
    for line in dump.lines().map(str::trim) {
        if line == "Modules" || line == "Symbols" {
            part = line;
        } else if let Some(name) = line.strip_prefix("Mod ").and_then(|l| l.split('`').nth(1)) {
            module = name.to_owned();
        } else if part == "Modules" && line.starts_with("Obj: ") {
            objects.insert(module.clone(), line.split('`').nth(1).unwrap().to_owned());
        } else if part == "Symbols" && line.contains("S_THUNK32") {
            thunks.push((module.clone(), line.split('`').nth(1).unwrap().to_owned()));
        } else if part == "Symbols" && line.starts_with("kind = thunk") {
            let size = line.split(", ").nth(1).unwrap();
            let (module, name) = thunks.pop().unwrap();
            thunks.push((module, format!("{name} {size}")));
        }
    }
    let mut out: Vec<String> =
        thunks.into_iter().map(|(module, thunk)| format!("{module} ({}): {thunk}", objects[&module])).collect();
    out.sort();
    out
}

/// A re-placing patch that binds new imports gives their jumps lld-link's
/// thunk records, in the `Import:<dll>` module of a DLL the PDB has or in a
/// new pair of modules, and the linker module contributions for the jumps
/// and the new import directory, as a fresh link describes them.
#[test]
fn re_placed_imports_get_the_thunk_records_of_a_fresh_link() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let Some(inputs) = import_inputs(&t, &["GetTickCount", "GetCurrentProcessId"]) else { return };
    let extra = inputs.each_ref().map(|path| path.to_str().unwrap());
    let helper = |body: &str| cv(&t, "helper.c", body);
    let object = helper("int helper(void){return 42;}");
    link_replacing(&t, &object, &extra);
    for (body, what) in [
        (
            "unsigned long GetCurrentProcessId(void);\
             int helper(void){return 42+(GetCurrentProcessId()!=0);}",
            "a DLL's second thunk",
        ),
        (
            "unsigned long GetCurrentProcessId(void);unsigned long RtlGetCurrentProcessorNumber(void);\
             int helper(void){return 42+(GetCurrentProcessId()!=0)+(RtlGetCurrentProcessorNumber()<9);}",
            "a new DLL's thunk",
        ),
    ] {
        helper(body);
        let out = link_replacing(&t, &object, &extra);
        if what.contains("new DLL") {
            assert!(
                stderr(&out).contains("a new LLD DLL group has no authenticated discovery order"),
                "{what}: {}",
                stderr(&out)
            );
            assert!(!stderr(&out).contains(" pe-replace:"), "{what}: {}", stderr(&out));
        } else {
            assert!(stderr(&out).contains(" pe-replace:"), "{what}: {}", stderr(&out));
        }
        link_scratch(&t, &object, &extra);
        let thunks = pdb_thunks(&t.path("app.pdb"));
        assert_eq!(thunks, pdb_thunks(&t.path("scratch.pdb")), "{what}");
        assert!(thunks.iter().any(|t| t.contains("Import:ntdll.dll")) == what.contains("new DLL"));
        // The linker module describes the import directory the patch wrote.
        let (rva, _) = pe_data_directory(&t.path("app.exe"), 1);
        let sections = readobj(&["--sections"], &t.path("app.exe"));
        let contributions = pdbutil(&["dump", "-section-contribs"], &t.path("app.pdb"));
        let (mut size, mut number, mut place) = (0, 0, None);
        for line in sections.lines().map(str::trim) {
            if let Some(value) = line.strip_prefix("VirtualSize: 0x") {
                size = u32::from_str_radix(value, 16).unwrap();
            }
            if let Some(value) = line.strip_prefix("VirtualAddress: 0x") {
                let base = u32::from_str_radix(value, 16).unwrap();
                number += 1;
                if (base..base + size).contains(&rva) {
                    place = Some(format!("{number:04}:{:04}, size = 20,", rva - base));
                }
            }
        }
        let place = place.unwrap();
        assert!(
            contributions.lines().any(|l| l.contains(&place)),
            "{what}: no contribution at {place}:\n{contributions}"
        );
    }
}

/// The PDB's public symbol names, sorted; empty without `llvm-pdbutil`.
fn pdb_publics(pdb: &Path) -> Vec<String> {
    if !has("llvm-pdbutil") {
        return Vec::new();
    }
    let dump = pdbutil(&["dump", "-publics"], pdb);
    let mut names: Vec<String> = (dump.lines()).filter_map(|line| Some(line.split('`').nth(1)?.to_owned())).collect();
    names.sort();
    names
}

/// A cold archive member's zero-filled global gains an initializer: its
/// old place, freed, lies in the zero-filled tail of `.data`, so the new
/// initialized section goes to the reserve, which has file bytes.
#[test]
fn a_cold_member_initializing_a_zero_filled_global_patches() {
    let Some(t) = P::with_tools() else { return };
    let other = t.cc("other.c", "int other(void){return 1;}");
    let lib = |body: &str| peer_library(&t, body, &other);
    let main = cv(
        &t,
        "entry.c",
        "int peer(void);extern unsigned peer_data[7];int entry(void){return peer()+(int)peer_data[1];}",
    );
    let archive = lib("unsigned peer_data[7];int peer(void){return 40+(int)peer_data[0];}");
    let extra = [archive.to_str().unwrap()];
    link_replacing(&t, &main, &extra);
    assert_exit(&t, 40);
    lib("unsigned peer_data[7]={1u,2u,3u,4u,5u,6u,7u};int peer(void){return 40+(int)peer_data[0];}");
    check_replacing_patch(&t, &main, &extra, 43, "a zero-filled global gains an initializer");
}

/// A cold archive member's zero-filled global turns read-only, its user
/// edited too: its new section belongs in `.rdata`, not in the `.bss` run
/// the global's old address lies in, which has no file bytes.
#[test]
fn cold_members_moving_data_between_sections_keep_the_headers() {
    let Some(t) = P::with_tools() else { return };
    let other = t.cc("other.c", "int other(void){return 1;}");
    let lib = |body: &str| peer_library(&t, body, &other);
    let entry = |decl: &str| {
        cv(
            &t,
            "entry.c",
            &format!(
                "int peer(void);extern {decl}unsigned peer_data[7];\
                 int entry(void){{return peer()+(int)peer_data[1];}}"
            ),
        )
    };
    let main = entry("");
    let archive = lib("unsigned peer_data[7];int peer(void){return 40+(int)peer_data[0];}");
    let extra = [archive.to_str().unwrap()];
    link_replacing(&t, &main, &extra);
    assert_exit(&t, 40);
    let main = entry("const ");
    lib("const unsigned peer_data[7]={1u,2u,3u,4u,5u,6u,7u};\
         int peer(void){return 40+(int)peer_data[0];}");
    link_replacing(&t, &main, &extra);
    assert_exit(&t, 43);
    link_scratch(&t, &main, &extra);
    assert_eq!(read(&t, "app.exe")[..0x40], read(&t, "scratch.exe")[..0x40], "the DOS header changed");
    readobj(&["--file-headers", "--sections"], &t.path("app.exe"));
}

/// An archive member's first edit patches too: the full link recorded only
/// where it lies, and the image's name table says where its definitions are.
#[test]
fn first_edits_of_cold_members_re_place() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let other = t.cc("other.c", "int other(void){return 1;}");
    let lib = |body: &str| peer_library(&t, body, &other);
    let entry = cv(
        &t,
        "entry.c",
        "int peer(void);extern int peer_data;static int (*volatile const p)(void)=peer;\
         int entry(void){return p()+peer_data;}",
    );
    let archive = lib("int peer_data=2;int peer(void){return 40;}");
    let extra = [archive.to_str().unwrap()];
    link_replacing(&t, &entry, &extra);
    assert_exit(&t, 42);
    // The function grows past its place: it moves, and its old address jumps.
    lib("int peer_data=2;int peer(void){volatile int x=0;for(int i=0;i<10;i++){x+=i;x^=i*3;}return 41+(x&0);}");
    check_replacing_patch(&t, &entry, &extra, 43, "cold member's first edit");
    assert_pdb_matches(&t);
    let globals = pdbutil(&["dump", "-globals"], &t.path("app.pdb"));
    assert!(globals.contains("`peer`"), "{globals}");
    // It is hot now, and edits again.
    lib("int peer_data=2;int peer(void){return 42;}");
    check_replacing_patch(&t, &entry, &extra, 44, "second edit");
}

/// What nothing else uses need not keep its address or exist: a dropped
/// function and a grown array re-place. An unchanged user follows moving
/// data when the linker replays its recorded relocations.
#[test]
fn unused_definitions_move_and_unchanged_users_follow_data() {
    let Some(t) = P::with_tools() else { return };
    let entry = cv(&t, "entry.c", "int helper(void);int entry(void){return helper();}");
    let helper = |body: &str| cv(&t, "helper.c", body);
    let extra = [entry.to_str().unwrap()];
    let object = helper(
        "int table[4]={1,2,3,4};int spare(void){return 7;}\
         int helper(void){return 32+table[3]+spare()-1;}",
    );
    link_replacing(&t, &object, &extra);
    assert_exit(&t, 42);
    // `table` grows past its place and `spare` goes: only helper.c used them.
    helper(
        "int table[64]={1,2,3,5};\
         int helper(void){return 32+table[3]+5;}",
    );
    check_replacing_patch(&t, &object, &extra, 42, "grown unused data, dropped unused function");
    // Now entry.c uses `table`; a later move must replay this unchanged user.
    let entry2 = cv(&t, "entry.c", "int helper(void);extern int table[];int entry(void){return helper()+table[0]-1;}");
    assert_eq!(entry, entry2);
    check_replacing_patch(&t, &object, &extra, 42, "new user of table");
    // Grow past its slot and change the first element so a stale reference
    // would read the old value and return 42 instead of 48.
    helper("int table[8192]={7,2,3,5};int helper(void){return 32+table[3]+5;}");
    let out = link_replacing(&t, &object, &extra);
    assert_patched(&out, "grown data with a replayed unchanged user");
    assert!(stderr(&out).contains("pe-replay-users:"), "{}", stderr(&out));
    assert_pdb_matches(&t);
    assert_exit(&t, 48);
    assert!(null(&link_replacing(&t, &object, &extra)));
}

/// A cold member's first edit may drop a definition nothing else uses.
#[test]
fn cold_members_may_drop_unused_definitions() {
    let Some(t) = P::with_tools() else { return };
    let peer = |body: &str| t.cc("peer.c", body);
    let entry = cv(&t, "entry.c", "int peer(void);int entry(void){return peer();}");
    let archive = t.llvm_ar("peer.lib", &[&peer("int spare(void){return 1;}int peer(void){return 41+spare();}")]);
    link_nopdb(&t, &[&entry, &archive]);
    assert_exit(&t, 42);
    t.llvm_ar("peer.lib", &[&peer("int peer(void){return 43;}")]);
    check_nopdb_patch(&t, &[&entry, &archive], 43, "dropped unused definition");
}

/// A cold member's initializer-table entries stay in the table: they are
/// laid out again in their old place.
#[test]
fn cold_members_keep_initializer_entries_in_place() {
    let Some(t) = P::with_tools() else { return };
    let peer = |value: u32| {
        t.cc(
            "peer.c",
            &format!(
                "static int ready;static void init(void){{ready={value};}}\n\
                 #pragma section(\".CRT$XCU\",read)\n\
                 __declspec(allocate(\".CRT$XCU\")) __attribute__((used)) static void (*peer_init)(void)=init;\n\
                 int peer(void){{init();return 40+ready;}}"
            ),
        )
    };
    let entry = cv(&t, "entry.c", "int peer(void);int entry(void){return peer();}");
    let archive = t.llvm_ar("peer.lib", &[&peer(2)]);
    // As MSVC's libraries ask, .CRT is merged into .rdata, which has a
    // reserve the entry must still not move to.
    let link = || run_link(nopdb_command(&t, &[&entry, &archive]).arg("/merge:.CRT=.rdata"));
    link();
    assert_exit(&t, 42);
    t.llvm_ar("peer.lib", &[&peer(3)]);
    assert_patched(&link(), "cold member with an initializer");
    assert_exit(&t, 43);
}

/// A new static initializer takes one of the spare null entries a full
/// link leaves at the end of the initializer table, and runs.
#[test]
fn new_static_initializers_take_spare_entries() {
    let Some(t) = P::with_tools() else { return };
    // A stand-in for the CRT: the table between .CRT$XCA and .CRT$XCZ,
    // walked as _initterm walks it, null entries skipped.
    let entry = t.cc(
        "entry.c",
        "typedef void (*init)(void);int total;\n\
         #pragma section(\".CRT$XCA\",read)\n\
         #pragma section(\".CRT$XCZ\",read)\n\
         __declspec(allocate(\".CRT$XCA\")) init first_init=0;\n\
         __declspec(allocate(\".CRT$XCZ\")) init last_init=0;\n\
         int entry(void){for(init*i=&first_init+1;i<&last_init;i++)if(*i)(*i)();return total;}",
    );
    let peer = |inits: &[u32]| {
        let mut body = String::from("extern int total;\n#pragma section(\".CRT$XCU\",read)\n");
        for (n, value) in inits.iter().enumerate() {
            body.push_str(&format!(
                "static void init{n}(void){{total+={value};}}\n\
                 __declspec(allocate(\".CRT$XCU\")) __attribute__((used)) static void (*entry{n})(void)=init{n};\n"
            ));
        }
        body.push_str("int peer(void){return 0;}");
        t.cc("peer.c", &body)
    };
    let user = t.cc("user.c", "int peer(void);int use_peer(void){return peer();}");
    let link = || run_link(stats_command(&t, &["/include:use_peer"]).arg(&entry).arg(&user).arg(t.path("peer.obj")));
    peer(&[40]);
    link();
    assert_exit(&t, 40);
    peer(&[40, 2]);
    assert_patched(&link(), "a second initializer");
    assert_exit(&t, 42);
}

/// /GUARD:CF images re-place too: the valid call targets follow the
/// changed object, and a table that grows moves to the reserve.
#[test]
fn guard_cf_tables_follow_re_placed_objects() {
    let Some(t) = P::with_tools() else { return };
    let config = t.cc(
        "cfg-config.s",
        r#"
.text
check: retq
dispatch: jmpq *%rax
.def @feat.00; .scl 3; .type 0; .endef
.set @feat.00, 0x800
.data
.p2align 3
.globl __guard_check_icall_fptr
__guard_check_icall_fptr: .quad check
.globl __guard_dispatch_icall_fptr
__guard_dispatch_icall_fptr: .quad dispatch
.section .rdata,"dr"
.p2align 3
.globl _load_config_used
_load_config_used:
.long 192
.zero 108
.quad __guard_check_icall_fptr
.quad __guard_dispatch_icall_fptr
.quad __guard_fids_table
.quad __guard_fids_count
.long __guard_flags
.zero 12
.quad __guard_iat_table
.quad __guard_iat_count
.quad __guard_longjmp_table
.quad __guard_longjmp_count
"#,
    );
    let code = |body: &str| t.cc_flags(X64, "code.c", body, &["-Xclang", "-cfguard", "-O0"]);
    let link = |object: &Path| run_link(stats_command(&t, &["/guard:cf"]).arg(object).arg(&config));
    let fids = || {
        let directory = pe_data_directory(&t.path("app.exe"), 10);
        let config = read_at_rva(&t.path("app.exe"), u64::from(directory.0), 192);
        let u64_at =
            |at: usize| u64::from(Le::get_at::<u32>(&config, at)) | u64::from(Le::get_at::<u32>(&config, at + 4)) << 32;
        let count = u64_at(136) as usize;
        let table = u64_at(128) - 0x140000000;
        let bytes = read_at_rva(&t.path("app.exe"), table, count * 4);
        (0..count).map(|i| Le::get_at::<u32>(&bytes, i * 4)).collect::<Vec<_>>()
    };
    let object = code(
        "static int a(void){return 40;}int (*volatile fp)(void);\
         int entry(void){fp=a;return fp()+2;}",
    );
    link(&object);
    assert_exit(&t, 42);
    let before = fids();
    code(
        "static int a(void){return 40;}static int b(void){return 41;}int (*volatile fp)(void);\
         int (*volatile gp)(void);int entry(void){fp=a;gp=b;return fp()+gp()-39;}",
    );
    assert_patched(&link(&object), "new address-taken function");
    assert_exit(&t, 42);
    let after = fids();
    assert_eq!(after.len(), before.len() + 1, "{before:x?} {after:x?}");
    assert!(after.windows(2).all(|w| w[0] < w[1]) && after.iter().all(|rva| rva % 16 == 0), "{after:x?}");
}

/// ARM64 images re-place too: a moved function's old address becomes a
/// `b`, and the patched image runs.
#[test]
fn arm64_functions_re_place_through_a_branch() {
    let Some(t) = P::with_tools() else { return };
    let entry =
        t.cc_arm64("entry.c", "int helper(void);int (*volatile const p)(void)=helper;int entry(void){return p()+1;}");
    let helper = |body: &str| t.cc_arm64("helper.c", body);
    let small = helper("int helper(void){return 41;}");
    link_nopdb(&t, &[&entry, &small]);
    let Some(code) = run_arm64_pe_payload(&t, &t.path("app.exe"), false) else {
        eprintln!("skipping: qemu-aarch64-static or cross-binutils unavailable");
        return;
    };
    assert_eq!(code, 42);
    let grown = helper(
        "static const char*const s=\"a new literal\";\
         int helper(void){volatile int x=0;for(int i=0;i<10;i++){x+=i;x^=i*3;}return 42+(x&0)+(s[0]!='a');}",
    );
    assert_patched(&link_nopdb(&t, &[&entry, &grown]), "grown ARM64 function");
    assert_eq!(run_arm64_pe_payload(&t, &t.path("app.exe"), false), Some(43));
}

/// A C++ member's dynamic initializer keeps its table entry on a first edit.
#[test]
fn cold_cpp_members_keep_dynamic_initializers() {
    let Some(t) = P::with_tools() else { return };
    let peer = |value: u32| {
        t.cc_flags(
            X64,
            "peer.cpp",
            &format!(
                "static int seed(){{return {value};}}static int ready=seed();\n\
                 extern \"C\" int peer(void){{return 40+ready;}}"
            ),
            &["-O0"],
        )
    };
    let entry = cv(&t, "entry.c", "int peer(void);int entry(void){return peer();}");
    let archive = t.llvm_ar("peer.lib", &[&peer(2)]);
    link_nopdb(&t, &[&entry, &archive]);
    // Another object's patch first: the state is rewritten before the
    // member's first edit.
    cv(&t, "entry.c", "int peer(void);int entry(void){return peer()+0;}/* edit */");
    assert_patched(&link_nopdb(&t, &[&entry, &archive]), "other object");
    t.llvm_ar("peer.lib", &[&peer(3)]);
    let out = link_nopdb(&t, &[&entry, &archive]);
    assert_patched(&out, "cold C++ member with a dynamic initializer");
}

fn reserve_entry(t: &P) -> PathBuf {
    t.cc_flags(
        X64,
        "entry.c",
        "int helper(void);static int (*volatile const p)(void)=helper;int entry(void){return p();}",
        &["-O0"],
    )
}

fn reserve_helper(t: &P, statements: usize) -> PathBuf {
    let mut body = String::from("int helper(void){volatile int x=0;");
    for i in 0..statements {
        body.push_str(&format!("x+={};", i % 7));
    }
    body.push_str("return 42+(x&0);}");
    t.cc_flags(X64, "helper.c", &body, &["-O0"])
}

/// The jump a patch leaves where a function was has the record link.exe
/// writes for its incremental links' jumps, by which a debugger steps
/// through it: one for each jump the image has, however often it is patched.
#[test]
fn a_jump_to_a_moved_function_has_a_trampoline_record() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    for (target, len) in [(X64, 5u8), (ARM64, 4)] {
        let compile = |name: &str, source: &str| t.cc_flags(target, name, source, CODEVIEW_O0);
        let entry =
            |value: u32| compile("entry.c", &format!("int helper(int);int entry(void){{return helper({value});}}"));
        let helper = |n: usize| {
            compile("helper.c", &format!("int helper(int x){{volatile int v=x;{}return v;}}", "v+=1;v-=1;".repeat(n)))
        };
        let (entry_o, helper_o) = (entry(42), helper(0));
        let extra = [helper_o.to_str().unwrap()];
        assert!(!stderr(&link_replacing(&t, &entry_o, &extra)).contains(" pe-replace:"));
        // Each one's kind, size, places and sections, from its bytes:
        // llvm-pdbutil prints the source's offset for the target's too.
        let trampolines = || -> Vec<Vec<u8>> {
            let dump = pdbutil(&["dump", "-symbols", "-sym-data"], &t.path("app.pdb"));
            let lines: Vec<&str> = dump.lines().map(str::trim).collect();
            let records = lines.windows(4).filter(|lines| lines[0].contains("S_TRAMPOLINE"));
            let digits = |line: &str| -> String {
                let bytes = line.strip_prefix("0000: ").unwrap().split('|').next().unwrap();
                bytes.split_whitespace().collect()
            };
            records
                .map(|lines| {
                    let digits = digits(lines[3]);
                    (0..digits.len() / 2).map(|at| u8::from_str_radix(&digits[at * 2..][..2], 16).unwrap()).collect()
                })
                .collect()
        };
        assert!(trampolines().is_empty(), "{target}");
        let mut seen = std::collections::BTreeSet::new();
        for (edit, moved) in [(100, true), (1000, true), (1001, true), (0, false)] {
            if moved {
                helper(edit)
            } else {
                entry(41)
            };
            let out = link_replacing(&t, &entry_o, &extra);
            assert!(stderr(&out).contains("patch-link"), "{target} {edit}: {}", stderr(&out));
            let records = trampolines();
            let [record] = &records[..] else { panic!("{target} {edit}: {records:?}") };
            assert_eq!((&record[..4], &record[12..]), (&[0, 0, len, 0][..], &[1, 0, 1, 0][..]), "{target} {edit}");
            let place = |at: usize| u64::from(u32::from_le_bytes(record[at..at + 4].try_into().unwrap()));
            let (from, to) = (place(4), place(8));
            // The image jumps from the one to the other.
            let image = read(&t, "app.exe");
            let raw = readobj(&["--sections"], &t.path("app.exe"));
            let raw = raw.lines().find_map(|line| line.trim().strip_prefix("PointerToRawData: 0x")).unwrap();
            let at = (u64::from_str_radix(raw, 16).unwrap() + from) as usize;
            let word = |at: usize| i32::from_le_bytes(image[at..at + 4].try_into().unwrap());
            let goes = if target == X64 {
                assert_eq!(image[at], 0xe9, "{target} {edit}");
                i64::from(word(at + 1)) + 5
            } else {
                assert_eq!(word(at) as u32 >> 26, 5, "{target} {edit}");
                i64::from(word(at) << 6 >> 4)
            };
            assert_eq!(from as i64 + goes, to as i64, "{target} {edit}");
            let contributions = pdbutil(&["dump", "-section-contribs"], &t.path("app.pdb"));
            let linker = format!("0001:{from:04}, size = {len},");
            assert_eq!(contributions.matches(&linker).count(), 1, "{linker} in\n{contributions}");
            seen.insert(to);
        }
        assert!(seen.len() > 1, "{target}: the function moved once only");
    }
}

/// A moved function stays in its new slot while it fits: its jump follows
/// it, and later edits do not use up the reserve.
#[test]
fn moved_sections_keep_their_new_slot() {
    let Some(t) = P::with_tools() else { return };
    let entry = reserve_entry(&t);
    // About 100 KiB of code: past the reserve's minimum share several times
    // over if every edit moved it again.
    let helper = |extra: usize| reserve_helper(&t, 6000 + extra);
    link_nopdb(&t, &[&entry, &helper(0)]);
    assert_exit(&t, 42);
    // The first edit outgrows the slot and moves it; small ones follow.
    for extra in [6000, 6020, 6040, 6060, 6080, 6100, 6120, 6140, 6160, 6180] {
        check_nopdb_patch(&t, &[&entry, &helper(extra)], 42, &format!("edit +{extra}"));
    }
}

/// A reserve that runs out is twice as large at the next full link.
#[test]
fn reserves_that_run_out_grow() {
    let Some(t) = P::with_tools() else { return };
    let entry = reserve_entry(&t);
    link_nopdb(&t, &[&entry, &reserve_helper(&t, 100)]);
    // Far past its slot and the reserve.
    assert_fallback(
        &link_nopdb(&t, &[&entry, &reserve_helper(&t, 60000)]),
        "reserve run out",
        "the reserve of .text is full",
    );
    let scales = fs::read_to_string(t.cache_dir("app.exe").join("app.exe.bald-cache.pe-reserve")).unwrap();
    assert!(scales.contains(".text 2"), "{scales}");
    let text_size = |exe: &Path| {
        let sections = readobj(&["--sections"], exe);
        let at = sections.find("Name: .text").unwrap();
        let line = sections[at..].lines().find(|l| l.trim().starts_with("VirtualSize:")).unwrap();
        u64::from_str_radix(line.trim().trim_start_matches("VirtualSize: 0x"), 16).unwrap()
    };
    let grown = text_size(&t.path("app.exe"));
    // The same inputs linked afresh have the default reserve.
    scratch_nopdb(&t, &[&entry, &t.path("helper.obj")], t.path("scratch-cache"));
    assert!(grown >= text_size(&t.path("scratch.exe")) + (256 << 10), "{grown:#x}");
}

/// A patch pulls in archive members a full link would now add: a new
/// call's definer, and what that member needs in turn.
#[test]
fn patches_pull_in_new_members() {
    let Some(t) = P::with_tools() else { return };
    let linked = t.cc("linked.c", "int linked(void){return 40;}");
    let far = t.cc("far.c", "int far_helper(void){return 1;}");
    let near = t.cc("near.c", "int far_helper(void);int near(void){return 1+far_helper();}");
    let archive = t.llvm_ar("lib.lib", &[&linked, &near, &far]);
    let entry = |body: &str| t.cc("entry.c", body);
    let object = entry("int linked(void);int entry(void){return linked()+2;}");
    link_nopdb(&t, &[&object, &archive]);
    assert_exit(&t, 42);
    entry("int linked(void);int near(void);int entry(void){return linked()+near()+1;}");
    check_nopdb_patch(&t, &[&object, &archive], 43, "new member and its dependency");
}

/// A name moving from one member to a new one (as rustc's codegen units
/// do) keeps its old address, as a jump to its new place.
#[test]
fn names_moving_to_new_members_keep_their_address() {
    let Some(t) = P::with_tools() else { return };
    let first = |body: &str| t.cc("first.c", body);
    let second = t.cc("second.c", "int moved(void){return 41;}");
    let entry = t.cc(
        "entry.c",
        "int moved(void);int stays(void);static int (*volatile const p)(void)=moved;\
         int entry(void){return p()+stays();}",
    );
    let archive = t.llvm_ar("lib.lib", &[&first("int moved(void){return 40;}int stays(void){return 2;}")]);
    link_nopdb(&t, &[&entry, &archive]);
    assert_exit(&t, 42);
    // `moved` leaves first.c for a new member.
    std::fs::remove_file(&archive).unwrap();
    t.llvm_ar("lib.lib", &[&first("int stays(void){return 2;}"), &second]);
    check_nopdb_patch(&t, &[&entry, &archive], 43, "a name moving to a new member");
}

/// rustc repartitioning a crate can turn an object's plain definition into
/// a COMDAT of the same name; the object keeps it.
#[test]
fn definitions_becoming_comdats_patch() {
    let Some(t) = P::with_tools() else { return };
    let unit = |body: &str| t.cc_flags(X64, "unit.cpp", body, &["-O1"]);
    let object = unit(r#"extern "C" int f(){return 40;} extern "C" int g(){return 2;}"#);
    let entry = t.cc(
        "entry.c",
        "int f(void);int g(void);static int (*volatile const p)(void)=f;\
         int entry(void){return p()+g();}",
    );
    link_nopdb(&t, &[&entry, &object]);
    assert_exit(&t, 42);
    unit(
        r#"extern "C" inline int f(){return 41;}
           extern "C" int g(){int (*volatile q)()=f;return q()-39;}"#,
    );
    check_nopdb_patch(&t, &[&entry, &object], 43, "a definition becoming a COMDAT");
}

/// A shared COMDAT an object stops providing keeps its old copy in place
/// only as a stand-in for another object's. With no other copy, the patch
/// links in full, and the full link finds the name undefined.
#[test]
fn comdats_no_other_object_provides_link_in_full() {
    let Some(t) = P::with_tools() else { return };
    let unit = |body: &str| t.cc("unit.c", body);
    let object = unit("__declspec(selectany) int v=40;__declspec(selectany) int w=1;int f(void){return 2;}");
    let member = t.cc("member.c", "__declspec(selectany) int w=1;int p(void){return 0;}");
    let archive = t.llvm_ar("lib.lib", &[&member]);
    let entry = t.cc("entry.c", "extern int v,w;int f(void);int p(void);int entry(void){return v+w+f()+p();}");
    let inputs = [entry.as_path(), object.as_path(), archive.as_path()];
    link_nopdb(&t, &inputs);
    unit("__declspec(selectany) int v=40;int f(void){return 2;}");
    // The member still provides `w`: the old copy stands for its own.
    assert_patched(&link_nopdb(&t, &inputs), "a COMDAT a member provides");
    unit("int f(void){return 2;}");
    let out = nopdb_command(&t, &inputs).output().unwrap();
    assert!(!out.status.success(), "{}", stderr(&out));
    assert!(stderr(&out).contains("undefined symbol `v`"), "{}", stderr(&out));
}

fn linked_units(t: &P, entry: &str, a: &str, b: &str) -> [PathBuf; 3] {
    let units = [t.cc("entry.c", entry), t.cc("a.c", a), t.cc("b.c", b)];
    link_nopdb(t, &units.each_ref().map(PathBuf::as_path));
    units
}

fn comdat_pair(t: &P, provider: &str) -> [PathBuf; 3] {
    linked_units(
        t,
        "extern int v;int fa(void);int fb(void);int entry(void){return v+fa()+fb();}",
        "__declspec(selectany) int v=40;int fa(void){return 1;}",
        provider,
    )
}

/// The old copy a patch keeps stands for the copy of the object that still
/// provides the COMDAT. Once that object changes, its copy may differ (a
/// header's inline variable changed, and only the objects defining it were
/// rebuilt), so the next patch links in full.
#[test]
fn comdat_stand_ins_follow_their_providers() {
    let Some(t) = P::with_tools() else { return };
    let objects = comdat_pair(&t, "__declspec(selectany) int v=40;int fb(void){return 1;}");
    let refs = objects.each_ref().map(PathBuf::as_path);
    t.cc("a.c", "int fa(void){return 1;}");
    assert_patched(&link_nopdb(&t, &refs), "a's copy standing for b's");
    t.cc("b.c", "__declspec(selectany) int v=41;int fb(void){return 1;}");
    assert_full(&link_nopdb(&t, &refs), "b's copy changing");
    assert_exit(&t, 43);
}

/// An archive member a patch leaves cold may give up a COMDAT another
/// member's identical copy stands for at its old address: the patch keeps
/// that copy where it is rather than freeing its gap for new contents.
#[test]
fn cold_members_given_up_comdats_keep_their_stand_ins() {
    let Some(t) = P::with_tools() else { return };
    let entry = t.cc(
        "entry.c",
        "const char*fa(void);const char*fb(void);\
         int entry(void){const char*s=fb();return fa()[0]==s[0]&&s[4]=='o'&&!s[5]?42:1;}",
    );
    let a = t.cc("a.c", "const char*fa(void){return \"hello\";}");
    let b = t.cc("b.c", "const char*fb(void){return \"hello\";}");
    let archive = t.llvm_ar("s.lib", &[&a, &b]);
    link_nopdb(&t, &[&entry, &archive]);
    assert_runs_42(&t.path("app.exe"));
    t.cc("a.c", "const char*fa(void){return \"held over, a much longer string than before\";}");
    let archive = t.llvm_ar("s.lib", &[&a, &b]);
    assert_patched(&link_nopdb(&t, &[&entry, &archive]), "a cold member giving up a stood-in COMDAT");
    assert_runs_42(&t.path("app.exe"));
    let rdata = pe_section_bytes(&t.path("app.exe"), b".rdata");
    assert!(rdata.windows(6).any(|w| w == b"hello\0"), "the stood-in string went");
}

/// A COMDAT's copies can differ: when the object whose copy the image has
/// gives it up, a full link lays out the copy of the object that still
/// provides it, so a patch may keep the old copy only when it is that one.
#[test]
fn a_given_up_comdat_keeps_its_old_copy_only_when_the_provider_s_is_the_same() {
    let Some(t) = P::with_tools() else { return };
    let objects = comdat_pair(&t, "__declspec(selectany) int v=50;int fb(void){return 1;}");
    let refs = objects.each_ref().map(PathBuf::as_path);
    assert_exit(&t, 42);
    t.cc("a.c", "int fa(void){return 1;}");
    assert_full(&link_nopdb(&t, &refs), "a's copy differing from b's");
    assert_exit(&t, 52);
}

/// With function sections, an object's empty `.text` shares its address
/// with the first function's COMDAT; one that never has duplicates moves
/// like a plain definition when an archive member takes the name over.
#[test]
fn function_section_comdats_move_to_new_members() {
    let Some(t) = P::with_tools() else { return };
    let unit = |body: &str| t.cc_flags(X64, "unit.c", body, &["-O1", "-ffunction-sections"]);
    let object = unit("int g(void){return 2;}int k(void){return 1;}");
    let member = t.cc("member.c", "int g(void){return 5;}");
    let archive = t.llvm_ar("lib.lib", &[&member]);
    let entry = t.cc(
        "entry.c",
        "int g(void);int k(void);static int (*volatile const p)(void)=g;\
         int entry(void){return p()+k();}",
    );
    link_nopdb(&t, &[&entry, &object, &archive]);
    assert_exit(&t, 3);
    unit("int k(void){return 1;}");
    check_nopdb_patch(&t, &[&entry, &object, &archive], 6, "a function-section COMDAT moving to a member");
}

/// Data moving between objects, as rustc's codegen units trade statics,
/// keeps its address in the slot the object that gave it up left, so
/// unchanged objects using it need no change.
#[test]
fn used_data_moving_between_objects_keeps_its_address() {
    let Some(t) = P::with_tools() else { return };
    let objects = linked_units(
        &t,
        "extern int value;int fa(void);int fb(void);\
             int entry(void){return value+fa()+fb();}",
        "int value=40;int fa(void){return 1;}",
        "int fb(void){return 1;}",
    );
    let refs = objects.each_ref().map(PathBuf::as_path);
    assert_exit(&t, 42);
    t.cc("a.c", "int fa(void){return 1;}");
    t.cc("b.c", "int value=41;int fb(void){return 1;}");
    check_nopdb_patch(&t, &refs, 43, "used data moving between objects");
}

/// A name a patch added may go again when every object using it, all laid
/// out by patches, changes with it.
#[test]
fn names_patches_added_can_go() {
    let Some(t) = P::with_tools() else { return };
    let objects = linked_units(
        &t,
        "int fa(void);int fb(void);int entry(void){return fa()+fb();}",
        "int fa(void){return 1;}",
        "int fb(void){return 1;}",
    );
    let refs = objects.each_ref().map(PathBuf::as_path);
    assert_exit(&t, 2);
    t.cc("a.c", "int fresh(void){return 40;}int fa(void){return 1;}");
    t.cc("b.c", "int fresh(void);int fb(void){return fresh()+1;}");
    check_nopdb_patch(&t, &refs, 42, "a new name");
    t.cc("a.c", "int fa(void){return 2;}");
    t.cc("b.c", "int fb(void){return 1;}");
    check_nopdb_patch(&t, &refs, 3, "a new name going again");
}

/// A definition nothing uses that a patch moved may go in a later one.
#[test]
fn moved_unused_definitions_can_go_later() {
    let Some(t) = P::with_tools() else { return };
    let objects = [
        t.cc("entry.c", "int g(void);int entry(void){return g();}"),
        t.cc("a.c", "int f(int x){return x+1;}int g(void){return 2;}"),
    ];
    let refs = objects.each_ref().map(PathBuf::as_path);
    link_nopdb(&t, &refs);
    assert_exit(&t, 2);
    // `f` outgrows its slot and moves.
    let grown: String = (0..40).map(|i| format!("x=x*{}+{};", i + 3, i)).collect();
    t.cc("a.c", &format!("int f(int x){{{grown}return x;}}int g(void){{return 3;}}"));
    check_nopdb_patch(&t, &refs, 3, "an unused definition moving");
    t.cc("a.c", "int g(void){return 4;}");
    check_nopdb_patch(&t, &refs, 4, "a moved unused definition going");
}

/// Asking for --stats (or running without fork) does not count as a new
/// command line: the next link still patches.
#[test]
fn stats_and_no_fork_leave_the_link_patchable() {
    let Some(t) = P::with_tools() else { return };
    let entry = |body: &str| t.cc("entry.c", body);
    let object = entry("int entry(void){return 1;}");
    let plain = Command::new(bald_executable())
        .args(["/incremental", "/entry:entry", "/subsystem:console", "/nodefaultlib"])
        .path_arg("/out", &t.path("app.exe"))
        .arg(&object)
        .env_remove("BALD_CACHE")
        .output()
        .unwrap();
    assert_ok(&plain);
    // The plain link forked: its teardown must have written the cache.
    wait_for_teardown(&t.path("app.exe"));
    entry("int entry(void){return 2;}");
    check_nopdb_patch(&t, &[&object], 2, "--stats after a plain link");
}

/// With a PDB, a member pulled in gets a module of its own: its symbols,
/// lines and source files.
#[test]
fn pulled_members_keep_the_pdb_valid() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let linked = cv(&t, "linked.c", "int linked(void){return 40;}");
    let near = cv(&t, "near.c", "int near(void){return 1;}");
    let archive = t.llvm_ar("lib.lib", &[&linked, &near]);
    let extra = [archive.to_str().unwrap()];
    let entry = |body: &str| cv(&t, "entry.c", body);
    let object = entry("int linked(void);int entry(void){return linked()+2;}");
    link_replacing(&t, &object, &extra);
    assert_exit(&t, 42);
    entry("int linked(void);int near(void);int entry(void){return linked()+near()+1;}");
    check_replacing_patch(&t, &object, &extra, 42, "pulled member with a PDB");
    assert_pdb_matches(&t);
    let modules = pdbutil(&["dump", "-modules", "-files"], &t.path("app.pdb"));
    assert!(modules.contains("near.obj") && modules.contains("near.c"), "{modules}");
    // Named as the full link names the member already linked: the member,
    // and the archive's absolute path for its object.
    let object_of = |member: &str| {
        let mut lines = modules.lines().map(str::trim);
        lines.find(|line| line.ends_with(&format!("| `{member}`:")));
        lines.next().map(str::to_owned)
    };
    let archive = std::path::absolute(&archive).unwrap();
    assert_eq!(object_of("near.obj"), Some(format!("Obj: `{}`:", archive.display())), "{modules}");
    assert_eq!(object_of("near.obj"), object_of("linked.obj"), "{modules}");
    let symbols = pdbutil(&["dump", "-symbols", "-globals"], &t.path("app.pdb"));
    assert!(symbols.contains("`near`"), "{symbols}");
    let publics = pdbutil(&["dump", "-publics"], &t.path("app.pdb"));
    assert_eq!(publics.matches("`near`").count(), 1, "{publics}");
}

/// Objects built with relative source names (`-fdebug-compilation-dir=.`,
/// as reproducible builds do) get absolute ones in the PDB, and patches
/// name them as a full link does: an in-place patch byte for byte, a
/// re-placing one in the module's checksums and file list alike.
#[test]
fn patches_make_relative_source_names_absolute() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let compile = |body: &str| {
        fs::write(t.path("rel.c"), body).unwrap();
        assert_ok(
            &Command::new("clang")
                .current_dir(t.dir.path())
                .args(["--target=x86_64-pc-windows-msvc", "-c", "rel.c", "-o", "rel.obj"])
                .args(CODEVIEW_O0)
                .arg("-fdebug-compilation-dir=.")
                .output()
                .unwrap(),
        );
        t.path("rel.obj")
    };
    let base = "static int one(void){volatile int v=1;return v;}";
    let object = compile(&format!("{base}int entry(void){{return one()+40;}}"));
    let lines = |t: &P| pdbutil(&["dump", "-l", "-files"], &t.path("app.pdb"));
    link(&t, &object, &[]);
    assert!(!lines(&t).contains(".\\rel.c"), "{}", lines(&t));
    compile(&format!("{base}int entry(void){{return one()+41;}}"));
    assert_patched(&link(&t, &object, &[]), "in place");
    equal_to_scratch(&t, &object, &[]);
    compile(&format!("{base}static int more(int v){{return v+one();}}int entry(void){{return more(41);}}"));
    assert_patched(&link_replacing(&t, &object, &[]), "re-placing");
    let text = lines(&t);
    assert!(!text.contains(".\\rel.c") && !text.contains("no checksum"), "{text}");
    assert_eq!(text.matches("rel.c (MD5: ").count(), 1, "{text}");
}

/// Incremental defaults retain unused functions; an explicit /OPT:REF disables patching.
#[test]
fn incremental_defaults_keep_unreferenced_sections_and_explicit_ref_rebuilds() {
    bald_test_support_host_tools::skip_unless!(tools());
    for reference in [false, true] {
        let t = P::new();
        let peer = t.cc_flags(
            X64,
            "peer.c",
            "int used(void){return 40;}int unused(void){return 3;}",
            &["-ffunction-sections"],
        );
        let archive = t.llvm_ar("peer.lib", &[&peer]);
        let entry = |body: &str| t.cc("entry.c", body);
        let object = entry("int used(void);int entry(void){return used()+2;}");
        let link = || {
            let mut command = nopdb_command(&t, &[&object, &archive]);
            if reference {
                command.arg("/opt:ref");
            }
            run_link(&mut command)
        };
        link();
        assert_exit(&t, 42);
        entry("int used(void);int unused(void);int entry(void){return used()+unused();}");
        let out = link();
        if reference {
            assert_fallback(
                &out,
                "explicit REF disables incremental linking",
                "ignoring '/incremental' because REF is enabled",
            );
        } else {
            assert_patched(&out, "a call to a previously unused retained function");
        }
        assert_exit(&t, 43);
    }
}

fn gnu_gc_command(emulation: &str, mode: &str, image: &Path, input: &Path) -> Command {
    let mut command = Command::new(bald_executable());
    command
        .args(["--no-fork", "-m", emulation, "-e", "_start", "--gc-sections", mode, "--stats", "-o"])
        .arg(image)
        .arg(input);
    command
}

#[test]
fn gnu_gc_patches_edits_that_change_what_is_reached() {
    bald_test_support_host_tools::skip_unless!(tools());
    for (emulation, triple, mov, call, expected) in [
        ("i386pe", "i686-w64-windows-gnu", "mov $VALUE, %eax", "call gc_unused", &[0xb8, 43, 0, 0, 0][..]),
        ("i386pep", "x86_64-w64-windows-gnu", "mov $VALUE, %eax", "call gc_unused", &[0xb8, 43, 0, 0, 0][..]),
        ("arm64pe", "aarch64-w64-windows-gnu", "mov w0, #VALUE", "bl gc_unused", &[0x60, 0x05, 0x80, 0x52][..]),
    ] {
        let t = P::new();
        // Keep a large live contribution and an absolute relocation next to
        // the edited instruction in the x64 case.
        let live = if emulation == "i386pep" { ".quad gc_live\n.data\ngc_live: .fill 262144, 1, 0x69\n" } else { "" };
        let object = |value: u32, reach_unused: bool| {
            let body = mov.replace("VALUE", &value.to_string());
            let call = if reach_unused { call } else { "" };
            t.assemble(
                "gc",
                triple,
                &format!(
                    ".text\n.globl _start\n_start: {call}\n{body}\nret\n{live}\
                     .section .text$unused,\"xr\"\n.globl gc_unused\ngc_unused: ret\n",
                ),
            )
        };
        let input = object(42, false);
        let image = t.path("gc.exe");
        let link = || run_link(gnu_gc_command(emulation, "--incremental", &image, &input).env_remove("BALD_CACHE"));
        let has_unused = || readobj(&["--symbols"], &image).contains("Name: gc_unused");
        assert_full(&link(), emulation);
        let before = pe_section_bytes(&image, b".text");
        assert!(!has_unused(), "{emulation} retained unused code");
        assert!(null(&link()), "{emulation} missed exact replay");

        object(43, false);
        assert_patched(&link(), emulation);
        let after = pe_section_bytes(&image, b".text");
        assert!(after.starts_with(expected), "{emulation} patched the wrong bytes");
        assert_eq!(&after[expected.len()..], &before[expected.len()..], "{emulation} changed unrelated code or data");
        assert!(!has_unused(), "{emulation} restored dead code");
        assert!(null(&link()), "{emulation} missed exact replay after patch");

        // Code that becomes used comes in, and goes with its last use.
        object(43, true);
        assert_patched(&link(), emulation);
        assert!(has_unused(), "{emulation} lost a newly live section");
        object(43, false);
        assert_patched(&link(), emulation);
        assert!(!has_unused(), "{emulation} retained a newly dead section");
    }
}

/// `--gc-sections` by GNU ld's rules and by LLD's, over two objects and an
/// archive: an edit that needs code of an unchanged object lays that object
/// out again, new and removed objects patch, and DWARF and constructors stay.
#[test]
fn gnu_gc_patches_edits_across_objects() {
    bald_test_support_host_tools::skip_unless!(tools());
    for ld_lld in [false, true] {
        let t = P::new();
        let object = |name: &str, source: &str| {
            t.cc_flags(
                "x86_64-w64-windows-gnu",
                &format!("{name}.c"),
                source,
                &["-ffunction-sections", "-fdata-sections"],
            )
        };
        let entry =
            |body: &str| object("entry", &format!("int used(void);int unused(void);int _start(void){{{body}}}"));
        let library = |more: &str| {
            object(
                "library",
                &format!(
                    "int deep(void){{return 100;}}int used(void){{return 40;}}int unused(void){{return deep()+3;}}{more}"
                ),
            )
        };
        let mut objects = vec![entry("return used()+2;"), library("")];
        let image = t.path("app.exe");
        let program = bald_test_support_base::bald_as(t.dir.path(), if ld_lld { "ld.lld" } else { "ld" });
        let link = |objects: &[PathBuf]| {
            run_link(
                Command::new(&program)
                    .args([
                        "--no-fork",
                        "-m",
                        "i386pep",
                        "-e",
                        "_start",
                        "--gc-sections",
                        "--incremental",
                        "--stats",
                        "-o",
                    ])
                    .arg(&image)
                    .args(objects)
                    .env_remove("BALD_CACHE"),
            )
        };
        let holds = |name: &str| readobj(&["--symbols"], &image).contains(&format!("Name: {name}\n"));
        assert_full(&link(&objects), "the first link");
        assert_exit(&t, 42);
        for (body, more, code) in [
            ("return used()+3;", "", 43),
            ("return used()+unused();", "", 143),
            ("return used()+unused()+1;", "int other(void){return deep();}", 144),
            ("return used()+4;", "", 44),
            ("int other(void);return used()+other();", "int other(void){return deep()+unused();}", 243),
            ("return used()-1;", "", 39),
        ] {
            entry(body);
            library(more);
            assert_patched(&link(&objects), body);
            assert_exit(&t, code);
            assert!(!body.contains("unused()") || holds("unused"), "{body}");
        }
        // A command with another object is a different one.
        objects.push(object("more", "int more(void){return 5;}"));
        entry("int more(void);return used()+more();");
        assert_full(&link(&objects), "another object");
        assert_exit(&t, 45);
    }
}

/// rustc for windows-gnu writes `-exclude-symbols` for each hidden symbol, and
/// Cargo deletes the image before a link whose codegen units changed. Both
/// still patch, but for a DLL that exports whatever is not excluded.
#[test]
fn gnu_gc_patches_rust_units_with_new_excluded_symbols() {
    bald_test_support_host_tools::skip_unless!(tools());
    for ld_lld in [false, true] {
        let t = P::new();
        keep_cache_beside(&t);
        let unit = |name: &str, code: &str, hidden: &str| {
            let directives: String = hidden.split_whitespace().map(|h| format!(" -exclude-symbols:{h}")).collect();
            let object = t.cc_flags(
                "x86_64-w64-windows-gnu",
                &format!("{name}.rcgu.c"),
                &format!("{code}\n__asm__(\".section .drectve,\\\"yni\\\"\\n.ascii \\\"{directives}\\\"\\n.text\");\n"),
                &[],
            );
            // Named as rustc names it, by which Bald knows whose link this is.
            let unit = object.with_extension("o");
            fs::rename(object, &unit).unwrap();
            unit
        };
        let program = bald_test_support_base::bald_as(t.dir.path(), if ld_lld { "ld.lld" } else { "ld" });
        let link = |output: &str, objects: &[&PathBuf], flags: &[&str]| {
            let _ = fs::remove_file(t.path(output));
            run_link(
                Command::new(&program)
                    .args(["--no-fork", "-m", "i386pep", "-e", "_start", "--gc-sections", "--incremental", "--stats"])
                    .args(["-o", output])
                    .args(flags)
                    .args(objects)
                    .current_dir(t.dir.path())
                    .env_remove("BALD_CACHE"),
            )
        };
        let entry = unit("app.1entry.1234567", "int used(void);int _start(void){return used()+2;}", "_start");
        let used = unit("app.2used.1234567", "int used(void){return 40;}", "used");
        let shared: &[&str] = &["-shared", "--export-all-symbols"];
        for (output, flags) in [("app.exe", &[][..]), ("all.dll", shared)] {
            assert_full(&link(output, &[&entry, &used], flags), "the first link");
            // Windows keeps a hard link of every output. Elsewhere a copy is
            // kept once a link has seen its output deleted.
            let second = link(output, &[&entry, &used], flags);
            assert_eq!(null(&second), cfg!(windows), "{}", stderr(&second));
        }

        unit("app.2used.1234567", "int more(void){return 3;}int used(void){return 40+more();}", "used more");
        assert_patched(&link("app.exe", &[&entry, &used], &[]), "another excluded symbol");
        assert_exit(&t, 45);
        link("all.dll", &[&entry, &used], shared);
        assert!(!readobj(&["--coff-exports"], &t.path("all.dll")).contains("Name: more"));

        // `more` is exported once nothing excludes it.
        unit("app.2used.1234567", "int more(void){return 3;}int used(void){return 40+more();}", "used");
        assert_full(&link("all.dll", &[&entry, &used], shared), "a symbol no longer excluded");
        assert!(readobj(&["--coff-exports"], &t.path("all.dll")).contains("Name: more"));

        let third = unit("app.3third.1234567", "int third(void){return 7;}", "third");
        unit("app.2used.1234567", "int third(void);int used(void){return 40+third();}", "used");
        assert_patched(&link("app.exe", &[&entry, &used, &third], &[]), "another unit");
        assert_exit(&t, 49);
        unit("app.2used.1234567", "int used(void){return 41;}", "used");
        assert_patched(&link("app.exe", &[&entry, &used], &[]), "a unit fewer");
        assert_exit(&t, 43);
    }
}

/// Bald run as MinGW's `ld.lld` keeps `--gc-sections` with `--incremental`:
/// a COMDAT section nothing references is discarded, as with
/// `--no-incremental`.
#[test]
fn ld_lld_gc_sections_discards_unreferenced_sections_with_incremental() {
    let Some(t) = P::with_tools() else { return };
    // Bald run as MinGW's ld.lld: a symlink, or a copy where there are none.
    let ld_lld = t.path(&format!("ld.lld{}", std::env::consts::EXE_SUFFIX));
    #[cfg(unix)]
    std::os::unix::fs::symlink(bald_executable(), &ld_lld).unwrap();
    #[cfg(not(unix))]
    fs::copy(bald_executable(), &ld_lld).unwrap();
    let input = t.assemble(
        "gc",
        "x86_64-w64-windows-gnu",
        ".text\n.globl _start\n_start: mov $42, %eax\nret\n\
         .section .text$gc_unused,\"xr\",discard,gc_unused\n.globl gc_unused\ngc_unused: ret\n",
    );
    for mode in ["--no-incremental", "--incremental"] {
        let image = t.path(&format!("gc{mode}.exe"));
        run_link(
            Command::new(&ld_lld)
                .args(["--no-fork", "-m", "i386pep", "-e", "_start", "--gc-sections", mode, "-o"])
                .arg(&image)
                .arg(&input)
                .env_remove("BALD_CACHE"),
        );
        assert!(!readobj(&["--symbols"], &image).contains("Name: gc_unused"), "{mode} retained unused code");
    }
}

/// Data that only objects of the same patch use may move: they are all
/// relocated against its new place.
#[test]
fn data_moves_when_all_its_users_are_re_placed() {
    let Some(t) = P::with_tools() else { return };
    let entry = |n: usize| {
        cv(
            &t,
            "entry.c",
            &format!("extern int table[{n}];int helper(void);int entry(void){{return helper()+table[0];}}"),
        )
    };
    let helper =
        |n: usize| cv(&t, "helper.c", &format!("int table[{n}]={{2,3}};int helper(void){{return 40+table[{n}-1];}}"));
    let e = entry(4);
    let h = helper(4);
    link_replacing(&t, &e, &[h.to_str().unwrap()]);
    assert_exit(&t, 42);
    // Both users change together with the array, which outgrows its place.
    entry(8192);
    helper(8192);
    check_replacing_patch(&t, &e, &[h.to_str().unwrap()], 42, "data whose users all re-place");
    assert_pdb_matches(&t);
    // Only its definer changes now: the other user keeps its address.
    helper(65536);
    let out = link_replacing(&t, &e, &[h.to_str().unwrap()]);
    assert_full(&out, "data an unchanged object uses");
}

/// Each change of a crate's dependencies gives its binary another hash and
/// so another cache. Those of the old hashes stayed for good: only ELF links
/// removed them, and not those of names that end in `.exe`.
#[test]
fn caches_of_old_cargo_hashes_go() {
    let Some(t) = P::with_tools() else { return };
    keep_cache_beside(&t);
    let object = t.cc("app.c", "int entry(void){return 42;}");
    let unit = t.path("app.aaaa.1234567.rcgu.o");
    fs::rename(object, &unit).unwrap();
    // Cargo's older layout, and its newer one.
    for old in [true, false] {
        let output = |n: u64| {
            let name = if old { format!("tool-{n:016x}.exe") } else { format!("build/tool/{n:016x}/out/tool.exe") };
            t.path(&name)
        };
        let cache = |n: u64| {
            let output = output(n);
            let name = output.file_name().unwrap().to_str().unwrap();
            let directory = output.parent().unwrap();
            let beside = if old { directory } else { directory.parent().unwrap() };
            beside.join(format!(".{name}.bald-cache.d")).join(format!("{name}.bald-cache"))
        };
        for n in 1..=6 {
            fs::create_dir_all(output(n).parent().unwrap()).unwrap();
            // The first link of an output leaves no cache.
            for _ in 0..2 {
                let mut link = Command::new(bald_executable());
                link.args(["--no-fork", "/incremental", "/entry:entry", "/subsystem:console", "/nodefaultlib"]);
                run_link(link.arg(format!("/out:{}", output(n).display())).arg(&unit));
                if cache(n).exists() {
                    break;
                }
                fs::remove_file(output(n)).unwrap();
            }
            assert!(cache(n).exists(), "{n}: {old}");
            let hours = std::time::Duration::from_secs(3600 * (20 - n));
            fs::File::options().write(true).open(cache(n)).unwrap().set_modified(SystemTime::now() - hours).unwrap();
        }
        for n in 1..=6 {
            assert!(output(n).exists(), "the binaries are Cargo's");
            assert_eq!(cache(n).exists(), n > 2, "{n}: {old}");
        }
    }
}

/// rustc repartitioning a crate replaces codegen-unit objects with others
/// of new names: the patch removes the old ones and adds the new, and a
/// function that moved between them keeps its old address.
#[test]
fn codegen_units_coming_and_going_patch() {
    let Some(t) = P::with_tools() else { return };
    keep_cache_beside(&t);
    let unit = |name: &str, body: &str| {
        let object = t.cc(&format!("{name}.c"), body);
        let path = t.path(&format!("{name}.rcgu.o"));
        fs::copy(&object, &path).unwrap();
        path
    };
    let entry = t.cc(
        "entry.c",
        "int f(void);int g(void);static int (*volatile const p)(void)=g;int entry(void){return f()+p();}",
    );
    let first = unit("app.aaaa.1234567", "int f(void){return 40;}");
    let second = unit("app.bbbb.1234567", "int g(void){return 2;}");
    let link = |units: &[&Path]| {
        run_link(stats_command(&t, &["/debug:full"]).path_arg("/pdb", &t.path("app.pdb")).arg(&entry).args(units))
    };
    link(&[&first, &second]);
    assert_exit(&t, 42);
    fs::remove_file(&second).unwrap();
    // rustc deletes the image before each link; Windows keeps a hard link
    // of it beside the cache to put back.
    if cfg!(windows) {
        fs::remove_file(t.path("app.exe")).unwrap();
    }
    let third = unit("app.cccc.7654321", "int h(void){return 1;}int g(void){return 2+h();}");
    let out = link(&[&first, &third]);
    assert_patched(&out, "codegen units replaced");
    assert_exit(&t, 43);
    if has("llvm-pdbutil") {
        assert_pdb_matches(&t);
    }
    // Later edits patch too, with the cache still naming the old units.
    unit("app.cccc.7654321", "int h(void){return 2;}int g(void){return 2+h();}");
    assert_patched(&link(&[&first, &third]), "the new unit edited");
    assert_exit(&t, 44);
    t.cc(
        "entry.c",
        "int f(void);int g(void);static int (*volatile const p)(void)=g;int entry(void){return f()+p()+1;}",
    );
    assert_patched(&link(&[&first, &third]), "another object edited");
    assert_exit(&t, 45);
    if has("llvm-pdbutil") {
        assert_pdb_matches(&t);
    }
}

/// `.tls` has no reserve: a patch lays it out again, and with it what a
/// replaced unit leaves. The check that new objects fit the reserves made
/// each edit that renames a unit with a thread-local link in full.
#[test]
fn replaced_units_with_thread_locals_patch() {
    let Some(t) = P::with_tools() else { return };
    let object = |name: &str, body: &str| t.cc_flags(X64, name, body, &["-O1"]);
    let entry = object(
        "entry.c",
        "unsigned _tls_index;__attribute__((section(\".tls\"))) char _tls_start;\
         __attribute__((section(\".tls$ZZZ\"))) char _tls_end;\
         struct{void*start,*end,*index,*callbacks;unsigned zero,flags;}_tls_used={&_tls_start,&_tls_end,&_tls_index};\
         int f(void);int g(void);int entry(void){return f()+g();}",
    );
    let kept = object("kept.c", "_Thread_local int kept=30;int f(void){return kept;}");
    // As rustc names its codegen units.
    let unit = |name: &str, body: &str| {
        let path = t.path(&format!("app.{name}.1234567.rcgu.o"));
        fs::copy(object(&format!("{name}.c"), body), &path).unwrap();
        path
    };
    link_nopdb(&t, &[&entry, &kept, &unit("aaaa", "_Thread_local int a=5;int g(void){return a;}")]);
    assert_exit(&t, 35);
    fs::remove_file(t.path("app.aaaa.1234567.rcgu.o")).unwrap();
    let second = unit("bbbb", "_Thread_local int b=6,c=7;int g(void){return b+c;}");
    check_nopdb_patch(&t, &[&entry, &kept, &second], 43, "a unit with thread-locals was replaced");
    fs::remove_file(&second).unwrap();
    let third = unit("cccc", "int g(void){return 1;}");
    check_nopdb_patch(&t, &[&entry, &kept, &third], 31, "a unit without any replaced it");
}

/// A patch lays out the thread-locals again when some change, those of
/// unchanged objects too. It left the latter where they were, their
/// initializers cleared, where the object also has one that nothing uses.
#[test]
fn a_patch_moves_thread_locals_beside_ones_that_nothing_uses() {
    let Some(t) = P::with_tools() else { return };
    keep_cache_beside(&t);
    fs::create_dir_all(t.path("rustcAbC123")).unwrap();
    let object = |name: &str, body: &str| {
        let flags = ["-O1", "-ffunction-sections", "-fdata-sections", "-g", "-gcodeview"];
        let object = t.path(&format!("rustcAbC123/{name}.o"));
        fs::copy(t.cc_flags(X64, &format!("{name}.c"), body, &flags), &object).unwrap();
        object
    };
    let entry = object(
        "entry",
        "unsigned _tls_index;__attribute__((section(\".tls\"))) char _tls_start;\
         __attribute__((section(\".tls$ZZZ\"))) char _tls_end;\
         struct{void*start,*end,*index,*callbacks;unsigned zero,flags;}_tls_used={&_tls_start,&_tls_end,&_tls_index};\
         int f(void);int g(void);int entry(void){return f()+g();}",
    );
    let own = |body: &str| object("own", body);
    let kept = object(
        "kept",
        "_Thread_local int unused=9;int dead(void){return unused++;}\
         static _Thread_local volatile int kept=30;int f(void){return kept++;}",
    );
    let link = |own: &Path| {
        let mut command = Command::new(bald_executable());
        command
            .args(["--no-fork", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/debug", "/opt:ref,noicf"])
            .arg("--stats")
            .path_arg("/out", &t.path("app.exe"))
            .path_arg("/pdb", &t.path("app.pdb"))
            .args([&entry, own, &kept])
            .env_remove("BALD_CACHE")
            .env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL");
        run_link(&mut command)
    };
    let one = "static _Thread_local volatile int a=5;int g(void){return a++;}";
    let three = "static _Thread_local volatile int a=5,b[8]={1,2,3},c=7;int g(void){return a+++b[2]+++c++;}";
    let first = own(three);
    link(&first);
    let delete = || ["app.exe", "app.pdb"].map(|name| fs::remove_file(t.path(name)).unwrap());
    delete();
    assert_full(&link(&first), "the second link");
    for (body, kept_at, code) in [(one, 8, 35), (three, 0x34, 45), (one, 8, 35)] {
        delete();
        assert_patched(&link(&own(body)), body);
        let template = pe_section_bytes(&t.path("app.exe"), b".tls");
        assert_eq!(template.get(kept_at..kept_at + 4), Some(&30u32.to_le_bytes()[..]), "{body}: {template:x?}");
        assert_exit(&t, code);
    }
}

/// A library member that leaves its rebuilt archive (rustc dropping one
/// of a crate's codegen units) is removed, and what it defined moves to
/// the members that define it now.
#[test]
fn members_leaving_their_archive_are_removed() {
    let Some(t) = P::with_tools() else { return };
    let first = |body: &str| t.cc("first.c", body);
    let second = t.cc("second.c", "int g(void){return 2;}");
    let entry = t.cc(
        "entry.c",
        "int f(void);int g(void);static int (*volatile const p)(void)=g;int entry(void){return f()+p();}",
    );
    let archive = t.llvm_ar("lib.lib", &[&first("int f(void){return 40;}"), &second]);
    link_nopdb(&t, &[&entry, &archive]);
    assert_exit(&t, 42);
    fs::remove_file(&archive).unwrap();
    t.llvm_ar("lib.lib", &[&first("int f(void){return 41;}int g(void){return 2;}")]);
    check_nopdb_patch(&t, &[&entry, &archive], 43, "a member left its archive");
}

/// Maps can survive proven content edits, while every reported contribution
/// and symbol keeps its geometry. Re-placement is forbidden even when enabled.
#[test]
fn link_maps_patch_only_with_fixed_contribution_and_symbol_geometry() {
    bald_test_support_host_tools::skip_unless!(tools());
    for styles in [vec!["lldmap"], vec!["map"], vec!["lldmap", "map"]] {
        let t = P::new();
        let object = t.cc("entry.c", "int entry(void){return 42;}");
        let flags: Vec<_> =
            styles.iter().map(|style| format!("/{style}:{}", t.path(&format!("{style}.map")).display())).collect();
        let flags: Vec<_> = flags.iter().map(String::as_str).collect();
        assert_full(&link_replacing(&t, &object, &flags), "cold map");
        let maps = || styles.iter().map(|style| read(&t, &format!("{style}.map"))).collect::<Vec<_>>();
        let initial = maps();
        assert!(null(&link_replacing(&t, &object, &flags)));
        fs::remove_file(t.path(&format!("{}.map", styles[0]))).unwrap();
        assert!(null(&link_replacing(&t, &object, &flags)));
        assert_eq!(maps(), initial);
        for value in [43, 44, 42, 43] {
            // Recreate maps on the changed-input path too, including both
            // map styles simultaneously and external edits of existing maps.
            for (index, style) in styles.iter().enumerate() {
                let path = t.path(&format!("{style}.map"));
                if (value + index as i32) % 2 == 0 {
                    fs::remove_file(path).unwrap();
                } else {
                    fs::write(path, b"externally edited map").unwrap();
                }
            }
            t.cc("entry.c", &format!("int entry(void){{return {value};}}"));
            let edited = link_replacing(&t, &object, &flags);
            assert_patched(&edited, "map content edit with re-placement enabled");
            assert_eq!(maps(), initial);
            assert!(null(&link_replacing(&t, &object, &flags)));
            assert_exit(&t, value);
        }
        // A scratch link uses identical output/PDB paths. It invalidates the
        // old side-output proof; the next full link records the new generation.
        let scratch = || {
            let cached_image = read(&t, "app.exe");
            let cached_maps = maps();
            let out = incremental(&t, "app").arg(&object).args(&flags).env("BALD_CACHE", "0").output().unwrap();
            assert_ok(&out);
            assert_eq!(maps(), cached_maps);
            assert_eq!(read(&t, "app.exe"), cached_image);
        };
        scratch();
        assert_full(&link_replacing(&t, &object, &flags), "scratch replaced the side outputs");
        let body = format!("int entry(void){{volatile int x=43; {} return x;}}", "x += 1;".repeat(80));
        t.cc("entry.c", &body);
        let grown = link_replacing(&t, &object, &flags);
        assert_full(&grown, "reported contribution size changed");
        assert!(stderr(&grown).contains("geometry"), "{}", stderr(&grown));
        assert_ne!(maps(), initial);
        assert!(null(&link_replacing(&t, &object, &flags)));
        scratch();
        assert_full(&link_replacing(&t, &object, &flags), "scratch replaced PDB");
        let cache = t.cache_dir("app.exe").join("app.exe.bald-cache");
        let retained = PathBuf::from(format!("{}.relink-map", cache.display()));
        let original = fs::read(&retained).unwrap();
        let mut broken = original.clone();
        *broken.last_mut().unwrap() ^= 1;
        fs::write(&retained, broken).unwrap();
        fs::remove_file(t.path(&format!("{}.map", styles[0]))).unwrap();
        assert_full(&link_replacing(&t, &object, &flags), "corrupt retained map");
        assert!(null(&link_replacing(&t, &object, &flags)));
        // A well-sealed payload from the earlier image cannot be replayed.
        t.cc("entry.c", "int entry(void){return 44;}");
        assert_full(&link_replacing(&t, &object, &flags), "geometry shrank");
        fs::write(&retained, original).unwrap();
        fs::remove_file(t.path(&format!("{}.map", styles[0]))).unwrap();
        assert_full(&link_replacing(&t, &object, &flags), "old image generation");
        assert_eq!(maps(), initial);
    }
}

/// Map recovery must not hide a PDB edit or accept bytes recorded for another
/// map destination, even when the image itself has identical bytes.
#[test]
fn map_recovery_preserves_other_side_guards_and_binds_destination_paths() {
    let Some(t) = P::with_tools() else { return };
    let object = t.cc("entry.c", "int entry(void){return 42;}");
    let first = format!("/map:{}", t.path("first.map").display());
    let second = format!("/map:{}", t.path("second.map").display());
    assert_full(&link_replacing(&t, &object, &[&first, "/export:entry"]), "cold map");
    let mut pdb = read(&t, "app.pdb");
    *pdb.last_mut().unwrap() ^= 1;
    fs::write(t.path("app.pdb"), pdb).unwrap();
    fs::remove_file(t.path("first.map")).unwrap();
    assert_full(&link_replacing(&t, &object, &[&first, "/export:entry"]), "PDB edit alongside missing map");
    let artifact = t.cache_dir("app.exe").join("app.exe.bald-cache.relink-map");
    let old_destination = fs::read(&artifact).unwrap();
    let image = read(&t, "app.exe");
    assert_full(&link_replacing(&t, &object, &[&second, "/export:entry"]), "new map destination");
    assert_eq!(read(&t, "app.exe"), image);
    fs::write(&artifact, old_destination).unwrap();
    fs::remove_file(t.path("second.map")).unwrap();
    assert_full(&link_replacing(&t, &object, &[&second, "/export:entry"]), "record names another map path");
    let without_exports = fs::read(&artifact).unwrap();
    let previous_map = read(&t, "second.map");
    let image = read(&t, "app.exe");
    let options = [&*second, "/export:entry", "/mapinfo:exports"];
    assert_full(&link_replacing(&t, &object, &options), "changed map options");
    assert_eq!(read(&t, "app.exe"), image);
    assert_ne!(read(&t, "second.map"), previous_map);
    fs::write(&artifact, without_exports).unwrap();
    fs::remove_file(t.path("second.map")).unwrap();
    assert_full(&link_replacing(&t, &object, &options), "record belongs to old map options");
    let expected = read(&t, "second.map");
    fs::write(t.path("second.map"), b"external edit").unwrap();
    assert!(null(&link_replacing(&t, &object, &options)));
    assert_eq!(read(&t, "second.map"), expected);
}

#[test]
fn image_base_aliases_survive_replacing_patches() {
    let Some(t) = P::with_tools() else { return };
    // A chain lld-link 23 applies: `base_alias` is referenced and sorts first.
    let aliases = t.cc("aliases.s", ".weak optional\n.set optional, __ImageBase\n.section .drectve,\"yn\"\n.ascii \" /alternatename:chosen=base_alias /alternatename:base_alias=optional /include:base_alias\"\n");
    let source = |offset: u32| {
        t.cc_flags(X64, "entry.c", &format!(
        "extern unsigned char chosen, __ImageBase; unsigned char *probe = &chosen + {offset};\nint entry(void){{return probe == &__ImageBase + {offset} ? 42 : 1;}}\n"
    ), &["-O0"])
    };
    let entry = source(0);
    assert_full(&link_nopdb(&t, &[&entry, &aliases]), "initial link");
    source(7);
    assert_patched(&link_nopdb(&t, &[&entry, &aliases]), "header alias relocation edit");
    let base = u64::from_str_radix(header_field(&t.path("app.exe"), "ImageBase").trim_start_matches("0x"), 16).unwrap();
    assert!(file_has_u64(&t.path("app.exe"), base + 7));
    assert_exit_in_prefix(&t.path("app.exe"), &t.path("wineprefix-base"), 42);
    assert!(null(&link_nopdb(&t, &[&entry, &aliases])));
    drop_cache(&t);
    assert_full(&link_nopdb(&t, &[&entry, &aliases]), "scratch link");
    assert!(file_has_u64(&t.path("app.exe"), base + 7));
    assert_exit_in_prefix(&t.path("app.exe"), &t.path("wineprefix-base"), 42);
}

fn check_alias_edit(t: &P, inputs: &[&Path], prefix: &str, edit: impl FnOnce() -> PathBuf) {
    let check = || assert_exit_in_prefix(&t.path("app.exe"), &t.path(prefix), 42);
    assert_full(&link_nopdb(t, inputs), "initial link");
    check();
    edit();
    link_nopdb(t, inputs);
    check();
    drop_cache(t);
    assert_full(&link_nopdb(t, inputs), "scratch link");
    check();
}

/// lld-link applies `/alternatename:chosen=base_alias` only while
/// `base_alias` is referenced (LLD #159669); Bald follows the chain either
/// way, so an edit dropping the reference still links, in a relink as in a
/// scratch link, and restoring it links again.
#[test]
fn an_alternatename_chain_links_with_or_without_its_reference_across_relinks() {
    let Some(t) = P::with_tools() else { return };
    let aliases = t.cc(
        "aliases.s",
        ".section .drectve,\"yn\"\n.ascii \" /alternatename:chosen=base_alias /alternatename:base_alias=target\"\n",
    );
    let target = t.cc_flags(X64, "target.c", "int target(void){return 42;}", &["-O0"]);
    let source = |extra: &str| {
        t.cc_flags(X64, "entry.c", &format!("int chosen(void);{extra}int entry(void){{return chosen();}}"), &["-O0"])
    };
    let reference = "int base_alias(void);int (*keep)(void)=base_alias;";
    let entry = source(reference);
    let inputs: [&Path; 3] = [&entry, &aliases, &target];
    check_alias_edit(&t, &inputs, "wineprefix-chain", || source(""));
    source(reference);
    link_nopdb(&t, &inputs);
    assert_exit_in_prefix(&t.path("app.exe"), &t.path("wineprefix-chain"), 42);
}

/// lld-link repeats its `/ALTERNATENAME` pass, and so applies
/// `chosen=middle` after `middle=target`, only when applying a pair loads
/// `target`'s member (LLD #159669). Bald follows the chain either way, so an
/// edit adding the first reference to another name of that member, which
/// loads it beforehand, still links `chosen`, in a relink as in a scratch link.
#[test]
fn a_reference_loading_an_alias_targets_member_keeps_the_chain() {
    let Some(t) = P::with_extra_tools(&["llvm-lib"]) else { return };
    let aliases = t.cc(
        "aliases.s",
        ".section .drectve,\"yn\"\n.ascii \" /alternatename:chosen=middle /alternatename:middle=target\"\n",
    );
    let member = t.cc_flags(X64, "member.c", "int target(void){return 42;}int other(void){return 1;}", &["-O0"]);
    let library = t.llvm_lib("member.lib", &[&member]);
    let entry = t.cc_flags(
        X64,
        "entry.c",
        "int chosen(void);int middle(void);int (*keep)(void)=middle;\
         int entry(void){return chosen();}",
        &["-O0"],
    );
    let helper = |body: &str| t.cc_flags(X64, "helper.c", body, &["-O0"]);
    let object = helper("int helper(void){return 0;}");
    check_alias_edit(&t, &[&entry, &aliases, &object, &library], "wineprefix-member", || {
        helper("int other(void);int helper(void){return other();}")
    });
}

/// A full link pulls no archive member for a name a loose object gives a
/// weak alias, so an edit adding such an alias for a name a linked member
/// defines must link in full rather than keep the member's definition.
#[test]
fn a_new_weak_alias_over_an_archive_member_links_in_full() {
    let Some(t) = P::with_tools() else { return };
    let entry = cv(&t, "entry.c", "int chosen(void);int other(void);int entry(void){return chosen()+other();}");
    let member = cv(
        &t,
        "member.c",
        "volatile unsigned long long marker = 0x5a17e0c3d2b1f48eULL;\
         int chosen(void){return (int)marker;}",
    );
    let archive = t.llvm_ar("chosen.lib", &[&member]);
    let helper = |body: &str| cv(&t, "helper.c", body);
    let plain = "int other(void){return 1;}";
    let weak = "int other(void){return 1;}__attribute__((weak)) int chosen(void){return 41;}";
    let edited = "int other(void){return 2;}__attribute__((weak)) int chosen(void){return 41;}";
    let extra = [entry.to_str().unwrap(), archive.to_str().unwrap()];
    let object = helper(plain);
    assert_full(&link_replacing(&t, &object, &extra), "first link");
    assert!(file_has_u64(&t.path("app.exe"), 0x5a17_e0c3_d2b1_f48e));
    helper(weak);
    assert_fallback(&link_replacing(&t, &object, &extra), "weak alias added", "a weak alias");
    assert!(!file_has_u64(&t.path("app.exe"), 0x5a17_e0c3_d2b1_f48e));
    assert_exit(&t, 42);
    // The alias, once linked, no longer stands in a patch's way.
    helper(edited);
    check_replacing_patch(&t, &object, &extra, 43, "body edit");
}

fn weak_alias_helper(t: &P, other: u32) -> PathBuf {
    cv(
        t,
        "helper.c",
        &format!(
            "int other(void){{return {other};}}int pad{other}(void){{return 0;}}\
                 __attribute__((weak)) int chosen(void){{return 41;}}"
        ),
    )
}

/// A weak alias the full link saw lose to an archive member (pulled in for
/// another name it defines) is no reason to link in full: an edit beside it
/// re-places, and the member keeps the name, as a fresh link resolves it.
#[test]
fn a_weak_alias_an_archive_member_already_overrides_still_patches() {
    let Some(t) = P::with_tools() else { return };
    let entry = cv(
        &t,
        "entry.c",
        "int chosen(void);int other(void);int needed(void);\
         int entry(void){return chosen()+other()+needed();}",
    );
    let member = cv(
        &t,
        "member.c",
        "volatile unsigned long long marker = 0x5a17e0c3d2b1f48eULL;\
         int chosen(void){return (int)(marker>>60);}int needed(void){return 30;}",
    );
    let archive = t.llvm_ar("chosen.lib", &[&member]);
    let extra = [entry.to_str().unwrap(), archive.to_str().unwrap()];
    let object = weak_alias_helper(&t, 1);
    assert_full(&link_replacing(&t, &object, &extra), "first link");
    assert!(file_has_u64(&t.path("app.exe"), 0x5a17_e0c3_d2b1_f48e));
    for other in [2, 3] {
        weak_alias_helper(&t, other);
        assert_patched(&link_replacing(&t, &object, &extra), "body edit");
        assert!(file_has_u64(&t.path("app.exe"), 0x5a17_e0c3_d2b1_f48e));
        assert_exit_in_prefix(&t.path("app.exe"), &t.path("wineprefix"), 35 + other as i32);
    }
}

/// A hard link made or removed beside the linker moves its ctime and none of
/// its code: the stores a re-placing patch reads stay the linker's. Keyed by
/// the binary's file, they went stale whenever a test beside this one linked
/// it under another name, and those patches linked in full.
#[cfg(target_os = "linux")]
#[test]
fn a_hard_link_to_the_linker_keeps_its_patch_stores() {
    let Some(t) = P::with_tools() else { return };
    let entry = cv(&t, "entry.c", "int chosen(void);int other(void);int entry(void){return chosen()+other();}");
    let member = cv(&t, "member.c", "int chosen(void){return 1;}");
    let archive = t.llvm_ar("chosen.lib", &[&member]);
    let extra = [entry.to_str().unwrap(), archive.to_str().unwrap()];
    let object = weak_alias_helper(&t, 1);
    assert_full(&link_replacing(&t, &object, &extra), "first link");
    let peer = t.path("bald-peer");
    if fs::hard_link(bald_executable(), &peer).is_err() {
        return;
    }
    weak_alias_helper(&t, 2);
    assert_patched(&link_replacing(&t, &object, &extra), "after a hard link was made");
    fs::remove_file(&peer).unwrap();
    weak_alias_helper(&t, 3);
    assert_patched(&link_replacing(&t, &object, &extra), "after a hard link was removed");
}

/// Skipped without FUSE.
#[cfg(unix)]
#[test]
fn coarse_times_prove_the_image_by_the_digest_it_was_written_with() {
    bald_test_support_host_tools::skip_unless!(tools());
    let Some(mount) = CoarseMount::new() else {
        return;
    };
    let t = P { dir: tempfile::tempdir_in(mount.path()).unwrap() };
    let o = t.cc("entry.c", "int entry(void){return 42;}");
    coarse_times_prove_the_output(
        &t.path("app.exe"),
        |length| length - 1,
        || stderr(&link(&t, &o, &[])),
        || {
            t.cc("entry.c", "int entry(void){return 43;}");
        },
    );
}

/// Shared inspection ceilings belong to that proof, not to PE's larger
/// backend. A refusal there must still let the format try its own patch.
#[test]
fn shared_file_inspection_limit_still_tries_the_pe_backend() {
    let Some(t) = P::with_tools() else { return };
    let entry = t.cc("entry.c", "int f000(void); int entry(void){return f000();}");
    let objects: Vec<_> =
        (0..129).map(|i| t.cc(&format!("f{i:03}.c"), &format!("int f{i:03}(void){{return 42;}}"))).collect();
    let inputs: Vec<_> = std::iter::once(entry.as_path()).chain(objects.iter().map(PathBuf::as_path)).collect();
    assert_full(&link_nopdb(&t, &inputs), "cold");
    assert!(null(&link_nopdb(&t, &inputs)));
    for value in [43, 42, 43] {
        for i in 0..129 {
            t.cc(&format!("f{i:03}.c"), &format!("int f{i:03}(void){{return {value};}}"));
        }
        let out = link_nopdb(&t, &inputs);
        assert_patched(&out, "PE must retry after the shared 128-file ceiling");
        assert!(!stderr(&out).contains("fast relink declined"));
        assert!(null(&link_nopdb(&t, &inputs)));
        assert_exit(&t, value);
        scratch_nopdb(&t, &inputs, "0");
        assert_eq!(read(&t, "app.exe"), read(&t, "scratch.exe"));
    }
}

/// lld-link writes `app.lib` beside a program only while the program exports
/// something. A patch that dropped the last export wrote an empty library,
/// and a relink restored a deleted one that the last link had not written.
#[test]
fn a_program_without_exports_gets_no_import_library_back() {
    let Some(t) = P::with_tools() else { return };
    let source = |exported: &str, value: i32| {
        format!(
            "{exported} __attribute__((noinline)) int helper(void){{return {value};}}\n\
             int entry(void){{return helper();}}"
        )
    };
    let object = cv(&t, "entry.c", &source("__declspec(dllexport)", 42));
    assert_full(&link_replacing(&t, &object, &[]), "cold");
    let library = read(&t, "app.lib");
    cv(&t, "entry.c", &source("", 42));
    assert_full(&link_replacing(&t, &object, &[]), "the last export goes");
    assert_eq!(read(&t, "app.lib"), library, "lld-link leaves the old library alone");
    assert!(null(&link_replacing(&t, &object, &[])));
    fs::remove_file(t.path("app.lib")).unwrap();
    assert_ok(&link_replacing(&t, &object, &[]));
    assert!(!t.path("app.lib").exists());
    assert!(null(&link_replacing(&t, &object, &[])));
    cv(&t, "entry.c", &source("", 43));
    assert_ok(&link_replacing(&t, &object, &[]));
    assert!(!t.path("app.lib").exists());
}

#[test]
fn missing_nonmap_artifacts_replay_the_current_generation_after_pdb_patches() {
    let Some(t) = P::with_tools() else { return };
    let source = |value| {
        format!("__attribute__((noinline)) int helper(void){{return {value};}} int entry(void){{return helper();}}")
    };
    let object = cv(&t, "entry.c", &source(42));
    let flags = [
        "/manifest".to_owned(),
        "/export:entry".to_owned(),
        "/pdbaltpath:app.pdb".to_owned(),
        format!("/implib:{}", t.path("out.lib").display()),
        "--output-def".to_owned(),
        t.path("out.def").to_string_lossy().into_owned(),
    ];
    let flags: Vec<_> = flags.iter().map(String::as_str).collect();
    assert_full(&link_replacing(&t, &object, &flags), "cold");
    for (index, value) in [42, 43, 44, 42, 43].into_iter().enumerate() {
        if index != 0 {
            cv(&t, "entry.c", &source(value));
            let linked = link_replacing(&t, &object, &flags);
            assert!(patched(&linked) || stderr(&linked).contains("incremental replan:"), "{}", stderr(&linked));
        }
        for name in ["app.pdb", "app.exe.manifest", "out.lib", "out.def"] {
            let expected = read(&t, name);
            fs::remove_file(t.path(name)).unwrap();
            let restored = link_replacing(&t, &object, &flags);
            assert!(null(&restored), "missing {name}: {}", stderr(&restored));
            assert_eq!(read(&t, name), expected, "{name}");
            assert!(null(&link_replacing(&t, &object, &flags)));
        }
    }
    let expected = read(&t, "out.def");
    fs::write(t.path("out.def"), b"external edit").unwrap();
    assert!(!null(&link_replacing(&t, &object, &flags)));
    assert_eq!(read(&t, "out.def"), expected);
    let image = read(&t, "app.exe");
    let pdb = read(&t, "app.pdb");
    assert_ok(&incremental(&t, "app").arg(&object).args(&flags).env("BALD_CACHE", "0").output().unwrap());
    assert!(read(&t, "app.exe") == image, "recovery differs from scratch image");
    assert!(read(&t, "app.pdb") == pdb, "recovery differs from scratch PDB");
}

#[test]
fn edits_to_unselected_native_thin_members_keep_the_fast_path() {
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
    let entry = t.cc("entry.c", "int provider(void); int entry(void){ return provider(); }");
    let provider = t.cc("provider.c", "int provider(void){ return 42; }");
    let unused = t.cc("unused.c", "int unused(void){ return 7; }");
    let archive = t.path("thin.lib");
    let ar = || {
        let mut cmd = Command::new("llvm-ar");
        cmd.arg("crsT").arg(&archive).arg(&provider).arg(&unused);
        let out = cmd.output().unwrap();
        assert_ok(&out);
    };
    ar();
    let inputs = [entry.as_path(), archive.as_path()];
    link_nopdb(&t, &inputs);
    assert!(null(&link_nopdb(&t, &inputs)));
    let before = read(&t, "app.exe");
    t.cc("unused.c", "int unused(void){ return 9; }");
    // Extraction reads only the members the archive index selects, so an
    // unselected thin member is not an input and its edit relinks as null.
    assert!(null(&link_nopdb(&t, &inputs)), "unselected native thin member");
    assert_eq!(before, read(&t, "app.exe"));
    assert!(null(&link_nopdb(&t, &inputs)));
}

/// A crash after a patch wrote everything but the final output identity
/// (`BALD_INTERNAL_TEST_COMMIT_CRASH`) must leave a cache no relink trusts,
/// for the in-place patch and the re-placing one, and on whole-second
/// timestamps too: the next link is full.
#[cfg(unix)]
#[test]
fn a_crash_before_the_commit_marker_forces_a_full_link() {
    use std::os::unix::process::ExitStatusExt as _;
    let Some(mount) = tools().then(CoarseMount::new) else {
        eprintln!("skipping: needs PE tools");
        return;
    };
    for (coarse, replace) in [(false, false), (false, true), (true, false), (true, true)] {
        let t = match (&mount, coarse) {
            (_, false) => P { dir: tempfile::tempdir().unwrap() },
            (Some(mount), true) => P { dir: tempfile::tempdir_in(mount.path()).unwrap() },
            (None, true) => continue,
        };
        let context = format!("coarse: {coarse}, re-placing: {replace}");
        let relink = |object: &Path| {
            if replace { link_replacing(&t, object, &[]) } else { link(&t, object, &[]) }
        };
        let o = t.cc("entry.c", "int entry(void){return 42;}");
        if coarse {
            CoarseMount::start_of_second();
        }
        assert_full(&relink(&o), &context);
        t.cc("entry.c", "int entry(void){return 43;}");
        let mut crashed = incremental(&t, "app");
        crashed.arg("--stats").arg(&o).env_remove("BALD_CACHE").env("BALD_INTERNAL_TEST_COMMIT_CRASH", "1");
        if !replace {
            crashed.env("BALD_INTERNAL_TEST_PE_REPLACE", "0");
        }
        let crashed = crashed.output().unwrap();
        assert_eq!(
            crashed.status.signal(),
            Some(libc::SIGABRT),
            "{context}: the patch did not reach its commit: {}",
            stderr(&crashed)
        );
        assert_full(&relink(&o), &context);
        assert!(null(&relink(&o)), "{context}");
    }
}

/// Assembly for an object defining `symbol` returning `value`, with these
/// type records (LF_POINTER target and attributes) and an S_UDT naming the
/// first.
fn cyclic_types_object(t: &P, name: &str, symbol: &str, value: u32, pointers: &[(u32, u32)]) -> PathBuf {
    let mut source =
        format!(".text\n.globl {symbol}\n{symbol}:\nmov ${value}, %eax\nret\n.section .debug$T,\"dr\"\n.long 4\n");
    for (target, attributes) in pointers {
        source.push_str(&format!(".short 10, 0x1002\n.long {target:#x}, {attributes:#x}\n"));
    }
    source.push_str(&format!(
        ".section .debug$S,\"dr\"\n.long 4, 0xf1, 2f-1f\n1:\n.short 4f-3f\n3:\n.short 0x1108\n.long 0x1000\n\
         .asciz \"{symbol}_type\"\n.p2align 2, 0\n4:\n2:\n"
    ));
    t.cc(name, &source)
}

/// How one sequence of type edits relinks: per step, whether it patched,
/// whether the PDB is a cacheless full link's, and its LF_POINTER count.
fn type_edit_steps(
    replacing: bool,
    edited_last: bool,
    mine: fn(u32, u32) -> Vec<(u32, u32)>,
    theirs: &[(u32, u32)],
) -> Vec<(bool, bool, usize)> {
    let t = P::new();
    let other = cyclic_types_object(&t, "other.s", "other", 1, theirs);
    let entry = cyclic_types_object(&t, "entry.s", "entry", 42, &mine(0x1000c, 0));
    let (first, rest) = if edited_last { (&other, &entry) } else { (&entry, &other) };
    let extra = [rest.to_str().unwrap(), "/pdbaltpath:app.pdb"];
    let go = || if replacing { link_replacing(&t, first, &extra) } else { link(&t, first, &extra) };
    go();
    // A code edit, two that add types, one that changes a type, and code.
    [(0x1000c, 0), (0x1000c, 1), (0x1000c, 2), (0x1040c, 2), (0x1040c, 2)]
        .into_iter()
        .enumerate()
        .map(|(step, (attributes, added))| {
            cyclic_types_object(&t, "entry.s", "entry", 50 + step as u32, &mine(attributes, added));
            let out = go();
            assert_pdb_matches(&t);
            link_scratch(&t, first, &extra);
            let same = pdb_streams_without_invocation(&read(&t, "app.pdb"))
                == pdb_streams_without_invocation(&read(&t, "scratch.pdb"));
            (patched(&out), same, pdbutil(&["dump", "-types"], &t.path("app.pdb")).matches("LF_POINTER").count())
        })
        .collect()
}

/// Objects whose type graphs have cycles take the same incremental patches
/// as objects with acyclic graphs of the same size, whether the cycle is
/// the edited object's, another's before or after it, or shared. In-place
/// patches reproduce a full link's PDB; re-placing ones grow no faster.
#[test]
fn cyclic_type_graphs_patch_like_acyclic_ones() {
    bald_test_support_host_tools::skip_unless!(tools() && has("llvm-pdbutil"));
    type Shape = fn(u32, u32) -> Vec<(u32, u32)>;
    // Four pointers (a ring of two, or a chain) with one record's
    // attributes, then `added` more.
    let ring: Shape = |a, added| {
        let more = [(0x75, 0x1000c), (0x76, 0x1000c)].into_iter().take(added as usize);
        [(0x74, 0x1000c), (0x1002, a), (0x1001, 0x1000c), (0x1000, 0x1000c)].into_iter().chain(more).collect()
    };
    let chain: Shape = |a, added| {
        let more = [(0x75, 0x1000c), (0x76, 0x1000c)].into_iter().take(added as usize);
        [(0x74, 0x1000c), (0x1000, a), (0x1001, 0x1000c), (0x1002, 0x1000c)].into_iter().chain(more).collect()
    };
    let unrelated = [(0x76, 0x1000c), (0x1000, 0x1000c)];
    // The ring's other records, with the ring broken.
    let broken = [(0x74, 0x1000c), (0x77, 0x1000c), (0x78, 0x1000c), (0x1000, 0x1000c)];
    // (edited, other) with a cycle, and the same without.
    // A shape and the other records linked beside it.
    type Case = (Shape, Vec<(u32, u32)>);
    let cases: [(Case, Case); 3] = [
        ((ring, ring(0x1000c, 0)), (chain, chain(0x1000c, 0))),
        ((ring, unrelated.to_vec()), (chain, unrelated.to_vec())),
        ((chain, ring(0x1000c, 0)), (chain, broken.to_vec())),
    ];
    for replacing in [false, true] {
        for edited_last in [false, true] {
            for (index, ((cyclic, theirs), (acyclic, control))) in cases.iter().enumerate() {
                let steps = type_edit_steps(replacing, edited_last, *cyclic, theirs);
                let expected = type_edit_steps(replacing, edited_last, *acyclic, control);
                let context = format!("case {index}, replacing {replacing}, edited last {edited_last}");
                let patches = |steps: &[(bool, bool, usize)]| steps.iter().map(|s| s.0).collect::<Vec<_>>();
                assert_eq!(patches(&steps), patches(&expected), "{context}: {steps:?} {expected:?}");
                for (step, &(_, same, count)) in steps.iter().enumerate() {
                    assert!(same || replacing, "{context}, step {step}: not a full link's PDB");
                    assert!(count <= expected[step].2 || !replacing, "{context}, step {step}: {steps:?} {expected:?}");
                }
            }
        }
    }
}

/// Refused MinGW patches are spaced out as ELF's are: after three in a row
/// the next three links rest, writing the image a `--no-incremental` link
/// does, and the link after them keeps the incremental layout for the next
/// attempt.
#[test]
fn refused_gnu_patches_are_spaced_and_resting_links_write_the_plain_layout() {
    let Some(t) = P::with_tools() else { return };
    let object = |step: u32| {
        // A list of start-up functions that changes its length links in full.
        let list = ".quad _start\n".repeat(step as usize % 2 + 1);
        t.assemble(
            "gc",
            "x86_64-w64-windows-gnu",
            &format!(
                ".text\n.globl _start\n_start: mov ${step}, %eax\nret\n.section .ctors,\"dw\"\n.balign 8\n{list}",
            ),
        )
    };
    let input = object(0);
    let link = |mode: &str, cached: bool| {
        let image = t.path(if cached { "gc.exe" } else { "scratch.exe" });
        let output = run_link(
            gnu_gc_command("i386pep", mode, &image, &input)
                .env("BALD_CACHE", if cached { t.path("cache").into_os_string() } else { "0".into() })
                .env("BALD_INTERNAL_REPLACE_SPACING", "eager"),
        );
        stderr(&output)
    };
    let matches_fresh = |mode: &str| {
        link(mode, false);
        read(&t, "gc.exe") == read(&t, "scratch.exe")
    };
    link("--incremental", true);
    for step in 1..4 {
        object(step);
        let log = link("--incremental", true);
        assert!(log.contains("incremental patch declined") && !log.contains("skipped"), "{log}");
        assert!(matches_fresh("--incremental"));
    }
    for (step, left) in (4..7).zip((1..4).rev()) {
        object(step);
        let log = link("--incremental", true);
        let unit = if left == 1 { "link" } else { "links" };
        assert!(log.contains(&format!("incremental link resting: {left} more {unit}")), "{log}");
        assert!(!log.contains("pe-relink-probe"), "{log}");
        assert!(!matches_fresh("--incremental") && matches_fresh("--no-incremental"));
    }
    object(7);
    let log = link("--incremental", true);
    assert!(!log.contains("resting") && !log.contains("incremental patch declined"), "{log}");
    assert!(matches_fresh("--incremental"));
    object(8);
    let log = link("--incremental", true);
    assert!(log.contains("incremental patch declined") && !log.contains("skipped"), "{log}");
    assert!(matches_fresh("--incremental"));
}

/// rustc writes a cdylib's module-definition file to a fresh `rustcXXXXXX`
/// directory each link and deletes it after, so `/DEF:` named a new path on
/// every link and no edit relinked incrementally. The file counts by its
/// contents: an unchanged one keeps relinks incremental, a changed one
/// links in full.
#[test]
fn rustc_definition_files_in_fresh_directories_keep_relinks_incremental() {
    let Some(t) = P::with_tools() else { return };
    let object =
        |value: u32| t.cc("lib.c", &format!("int value(void){{return {value};}}\nint other(void){{return 1;}}"));
    let link = |temporary: &str, definitions: &str, object: &Path| {
        let path = t.path(temporary).join("lib.def");
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, definitions).unwrap();
        let out = run_link(
            Command::new(bald_executable())
                .args(["--no-fork", "--stats", "/incremental", "/dll", "/noentry", "/nodefaultlib"])
                .arg(format!("/out:{}", t.path("lib.dll").display()))
                .arg(format!("/def:{}", path.display()))
                .arg(object)
                .env_remove("BALD_CACHE"),
        );
        fs::remove_dir_all(path.parent().unwrap()).unwrap();
        out
    };
    let definitions = "EXPORTS\n    value\n";
    let first = object(1);
    assert_full(&link("rustcAAAAAA", definitions, &first), "first link");
    let again = link("rustcBBBBBB", definitions, &first);
    assert!(null(&again), "an unchanged relink: {}", stderr(&again));
    let edited = object(2);
    assert_patched(&link("rustcCCCCCC", definitions, &edited), "an edit");
    let exports = || readobj(&["--coff-exports"], &t.path("lib.dll"));
    assert!(exports().contains("value") && !exports().contains("other"), "{}", exports());
    assert_full(&link("rustcDDDDDD", "EXPORTS\n    value\n    other\n", &edited), "a changed definition file");
    assert!(exports().contains("other"), "{}", exports());
}
