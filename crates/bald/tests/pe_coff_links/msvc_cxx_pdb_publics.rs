use crate::support::{link_both, linked_images};
use bald_test_support_pe::pe::{P, PeCommand, run};
use std::process::Command;

/// The names of the PDB's `S_PUB32` records.
fn pdb_publics(pdb: &std::path::Path) -> Vec<String> {
    let dump = run(Command::new("llvm-pdbutil").args(["dump", "--publics"]).arg(pdb));
    let mut names: Vec<String> = dump
        .lines()
        .filter(|line| line.contains("S_PUB32"))
        .filter_map(|line| line.split('`').nth(1).map(str::to_owned))
        .collect();
    names.sort();
    names
}

/// lld-link resolves an undefined symbol through its `/ALTERNATENAME` by
/// turning it into a defined symbol of its own name at the target's address
/// (`Undefined::resolveWeakAlias` copies the `Defined`), so the alias name is a
/// public of the PDB (and an entry of `/DEBUG:SYMTAB`'s symbol table) next to
/// the target's.
#[test]
fn alternatename_alias_is_a_pdb_public() {
    let Some(t) = P::requiring(&["llvm-pdbutil"], "clang, llvm-readobj or llvm-pdbutil missing") else {
        return;
    };
    let object = t.cc_flags(
        "x86_64-pc-windows-msvc",
        "weak.c",
        r#"
int hook_default(void) { return 5; }
#pragma comment(linker, "/alternatename:hook=hook_default")
int hook(void);
__declspec(dllexport) int call_hook(void) { return hook() + 1; }
"#,
        &["-O1"],
    );
    let object = object.to_str().unwrap().to_owned();
    let images = linked_images(link_both(&t, "weak", "dll", &["/dll", "/noentry", "/debug", &object]));
    let [reference, bald] = images.map(|image| pdb_publics(&image.with_extension("pdb")));
    assert!(reference.iter().any(|name| name == "hook"), "reference publics: {reference:?}");
    assert!(
        bald.iter().any(|name| name == "hook"),
        "bald's PDB has no public for the /ALTERNATENAME alias `hook` (lld-link's has): {bald:?}"
    );
}

/// A patch that moves functions leaves a jump at each old address. Their
/// publics have to name the moved bodies, or a debugger gives the code of a
/// function without other debug records the name of whatever precedes it.
#[test]
fn a_patched_functions_public_is_its_moved_body() {
    let Some(t) = P::requiring(&["llvm-pdbutil"], "clang, llvm-readobj or llvm-pdbutil missing") else {
        return;
    };
    let target = "x86_64-pc-windows-msvc";
    let compile = |body: &str| {
        let source = format!(
            "__declspec(noinline) int first(int a){{ {body} return a*3; }}\n\
             __declspec(noinline) int second(int a){{ return a*5; }}\n"
        );
        t.cc_flags(target, "moved.c", &source, &["-O1"])
    };
    let caller = "int first(int),second(int); int entry(void){return first(1)+second(2);}";
    let caller = t.cc_flags(target, "caller.c", caller, &["-O1"]);
    let publics = |edited: &std::path::Path, out: &str, cache: &std::path::Path| {
        let image = t.path(out);
        let mut command = t.as_lld_link();
        command
            .args(["/entry:entry", "/nodefaultlib", "/subsystem:console", "/debug", "/incremental", "--stats"])
            .env("BALD_CACHE", cache)
            .arg(edited)
            .arg(&caller)
            .path_arg("/out", &image);
        let output = command.output().unwrap();
        let log = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(output.status.success(), "{log}");
        let pdb = image.with_extension("pdb");
        let dump = run(Command::new("llvm-pdbutil").args(["dump", "--publics"]).arg(pdb));
        // Each function's first bytes at the address its public gives.
        let image = crate::lld_link_fixture::Image::read(&image);
        let text = image.sections.iter().find(|s| s.name == b".text").unwrap();
        let mut lines = dump.lines();
        let mut found = Vec::new();
        while let Some(line) = lines.next() {
            let Some(name) = line.split('`').nth(1).filter(|name| ["first", "second"].contains(name)) else { continue };
            let (section, offset) = lines.next().unwrap().rsplit_once("= ").unwrap().1.split_once(':').unwrap();
            assert_eq!(section, "0001");
            let at = u64::from(text.rva) + offset.trim().parse::<u64>().unwrap();
            found.push((name.to_owned(), bald_test_support_pe::pe::read_at_rva(&t.path(out), at, 3)));
        }
        found.sort();
        (found, log.contains("patch-link:"))
    };
    let cache = t.path("cache");
    let (before, _) = publics(&compile(""), "out.exe", &cache);
    for steps in [8, 24] {
        let body = format!("volatile int q=a; {}", "q+=1; ".repeat(steps));
        let object = compile(&body);
        let (patched, was_patched) = publics(&object, "out.exe", &cache);
        assert!(was_patched, "the edit is patched in place");
        let (fresh, _) = publics(&object, "fresh.exe", "0".as_ref());
        assert_eq!(patched, fresh);
        assert_ne!(patched, before);
        assert_eq!(patched.len(), 2);
    }
}

/// CodeView holds source names as the bytes the compiler was given. Two that
/// differ only outside UTF-8 stay two names, spelled as they were.
#[cfg(target_os = "linux")]
#[test]
fn source_names_outside_utf8_keep_their_bytes() {
    use std::os::unix::ffi::OsStrExt;
    let Some(t) = P::requiring(&["clang"], "clang or llvm-readobj missing") else {
        return;
    };
    let names = [&b"nonutf8-\xe9.c"[..], b"nonutf8-\xe8.c"];
    let objects = ["one.obj", "two.obj"].map(|name| t.path(name));
    for ((name, text), object) in
        names.iter().zip(["int f(int a){return a+1;}", "int f(int);int entry(void){return f(1);}"]).zip(&objects)
    {
        let source = t.path("x").with_file_name(std::ffi::OsStr::from_bytes(name));
        std::fs::write(&source, text).unwrap();
        run(Command::new("clang")
            .args(["--target=x86_64-pc-windows-msvc", "-g", "-gcodeview", "-c"])
            .arg(&source)
            .arg("-o")
            .arg(object));
    }
    let image = t.path("names.exe");
    run(t
        .as_lld_link()
        .args(["/entry:entry", "/nodefaultlib", "/subsystem:console", "/debug"])
        .args(&objects)
        .path_arg("/out", &image));
    let pdb = std::fs::read(image.with_extension("pdb")).unwrap();
    for name in names {
        assert!(pdb.windows(name.len()).any(|bytes| bytes == name), "{}", name.escape_ascii());
    }
}

/// A driver's `/align` may be below the file alignment. The raw padding of a
/// section then spans the next one's addresses, whose contributions and
/// publics are still that section's.
#[test]
fn small_section_alignment_keeps_each_sections_publics() {
    let Some(t) = P::requiring(&["llvm-pdbutil"], "clang, llvm-readobj or llvm-pdbutil missing") else {
        return;
    };
    let source = "int value = 5; const int table[3] = {1, 2, 3}; int code(int a) { return a + value + table[a]; }\n";
    let object = t.cc_flags("x86_64-pc-windows-msvc", "driver.c", source, &["-O1", "-gcodeview"]);
    let object = object.to_str().unwrap().to_owned();
    let options = ["/dll", "/noentry", "/driver", "/align:32", "/opt:noref", "/debug", &object];
    let [reference, bald] = linked_images(link_both(&t, "driver", "dll", &options)).map(|image| {
        let pdb = image.with_extension("pdb");
        let dump = run(Command::new("llvm-pdbutil").args(["dump", "--publics"]).arg(pdb));
        let mut lines = dump.lines().filter(|line| line.contains("S_PUB32") || line.contains("addr = "));
        let mut publics = Vec::new();
        while let (Some(name), Some(address)) = (lines.next(), lines.next()) {
            let section = address.rsplit_once("= ").unwrap().1.split(':').next().unwrap();
            publics.push((name.split('`').nth(1).unwrap().to_owned(), section.to_owned()));
        }
        publics.sort();
        publics
    });
    assert_eq!(reference.len(), 3, "{reference:?}");
    assert_eq!(reference, bald);
}

/// Dropping an object's only data symbols leaves no empty subsection for the
/// linker to warn about, which `/wx` would make an error.
#[test]
fn symbols_that_all_go_with_unused_data_give_no_warning() {
    let Some(t) = P::with_tools() else { return };
    let source = "static int dead = 3; int *unused(void) { return &dead; } int main(void) { return 0; }\n";
    let flags = ["-O1", "-g", "-gcodeview", "-ffunction-sections", "-fdata-sections"];
    let object = t.cc_flags("x86_64-pc-windows-msvc", "unused.c", source, &flags);
    let object = object.to_str().unwrap().to_owned();
    let options = ["/entry:main", "/subsystem:console", "/nodefaultlib", "/debug", "/opt:ref", "/wx", &object];
    linked_images(link_both(&t, "unused", "exe", &options));
}
