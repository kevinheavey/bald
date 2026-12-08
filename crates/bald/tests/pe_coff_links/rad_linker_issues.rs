//! Reproducers taken from RAD Linker bug reports, open and closed
//! (https://github.com/EpicGames/raddebugger/issues). Each test links the
//! reported input shape with bald under the `lld-link` driver, which MSVC
//! build systems invoke, and with the reference lld-link, which must accept
//! the same input.

use bald_test_support_lld::{Flavor, reference_lld};
use bald_test_support_pe::pe::{P, assert_runs_42, bald_as_lld_link, readobj, run, tools};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The reference lld-link, or bald as `lld-link` with a cache in `t`.
fn linker(t: &P, reference: bool) -> Command {
    let mut command = if reference { reference_lld(Flavor::LldLink) } else { bald_as_lld_link(t.dir.path()) };
    command.current_dir(t.dir.path());
    command
}

fn tag(reference: bool) -> &'static str {
    if reference { "lld" } else { "bald" }
}

/// The exported names of `image`, as llvm-readobj lists them.
fn export_names(image: &Path) -> Vec<String> {
    readobj(&["--coff-exports"], image)
        .lines()
        .filter_map(|line| line.trim().strip_prefix("Name: "))
        .map(str::to_owned)
        .collect()
}

/// RAD #582: `/DLL /NOEXP /IMPLIB` with a large number of exports from
/// `.drectve` crashed radlink in its export hash table. Every export must
/// reach the DLL and its import library, and `/NOEXP` must not write a
/// `.exp` file.
#[test]
fn dll_with_noexp_and_many_drectve_exports() {
    if !tools() {
        return;
    }
    let t = P::new();
    // More exports than half the 16-bit ordinal space, which radlink's fix
    // sizes its table for.
    const COUNT: usize = 40_000;
    let mut source = String::from(".text\n");
    for index in 0..COUNT {
        writeln!(source, ".globl export_{index}\nexport_{index}:\n  movl ${index}, %eax\n  ret").unwrap();
    }
    source.push_str(".section .drectve,\"yni\"\n");
    for index in 0..COUNT {
        writeln!(source, ".ascii \" /EXPORT:export_{index}\"").unwrap();
    }
    let exports = t.assemble("exports", "x86_64-windows-msvc", &source);
    let other = t.assemble("other", "x86_64-windows-msvc", ".text\n.globl helper\nhelper: ret\n");
    for reference in [true, false] {
        let name = tag(reference);
        let dll = t.path(&format!("{name}.dll"));
        let lib = t.path(&format!("{name}.lib"));
        run(linker(&t, reference)
            .args(["/MANIFEST:NO", "/DEBUG:FULL", "/NOEXP", "/DLL", "/NOENTRY", "/NODEFAULTLIB"])
            .arg(&exports)
            .arg(&other)
            .arg(format!("/IMPLIB:{}", lib.display()))
            .arg(format!("/OUT:{}", dll.display()))
            .arg(format!("/PDB:{}", t.path(&format!("{name}.pdb")).display())));
        let names = export_names(&dll);
        assert_eq!(names.len(), COUNT, "{name}");
        assert!(names.iter().any(|export| export == "export_0"), "{name}");
        assert!(names.iter().any(|export| *export == format!("export_{}", COUNT - 1)), "{name}");
        let symbols = run(Command::new("llvm-nm").arg(&lib));
        assert!(symbols.contains(&format!("__imp_export_{}", COUNT - 1)), "{name}");
        assert!(!t.path(&format!("{name}.exp")).exists(), "{name}: /NOEXP wrote an export file");
    }
}

/// RAD #515: Jai's x64 backend exports `main` through `/EXPORT:main` without
/// marking the COFF symbol as a function, and radlink rejected it with
/// `export "main" is DATA but has specifier CODE`. Both links must succeed.
/// From `.text` the import is code; from a data section bald deliberately
/// imports it as DATA (see `exported_symbols`), unlike lld-link.
#[test]
fn exports_of_symbols_without_function_type_link() {
    if !tools() {
        return;
    }
    let t = P::new();
    for (case, section) in [("text", ".text"), ("data", ".data")] {
        let object = t.assemble(
            case,
            "x86_64-windows-msvc",
            &format!(
                "{section}\n.globl main\nmain:\n  .byte 0xb8, 42, 0, 0, 0, 0xc3\n\
                 .section .drectve,\"yni\"\n.ascii \" /EXPORT:main\"\n"
            ),
        );
        let entry = t.assemble(
            &format!("{case}-entry"),
            "x86_64-windows-msvc",
            ".text\n.globl entry\nentry:\n  movl $42, %eax\n  ret\n",
        );
        for reference in [true, false] {
            let name = format!("{case}-{}", tag(reference));
            let exe = t.path(&format!("{name}.exe"));
            let lib = t.path(&format!("{name}.lib"));
            run(linker(&t, reference)
                .args(["/ENTRY:entry", "/SUBSYSTEM:CONSOLE", "/NODEFAULTLIB"])
                .arg(format!("/OUT:{}", exe.display()))
                .arg(format!("/IMPLIB:{}", lib.display()))
                .arg(&object)
                .arg(&entry));
            assert_eq!(export_names(&exe), ["main"], "{name}");
            let symbols = run(Command::new("llvm-nm").arg(&lib));
            assert!(symbols.contains("__imp_main"), "{name}: {symbols}");
            if section == ".text" {
                // A code import has a thunk symbol as well as `__imp_main`.
                assert!(symbols.lines().any(|line| line.ends_with(" T main")), "{name}: {symbols}");
            }
            assert_runs_42(&exe);
        }
    }
}

/// RAD #462: CMake's release configuration puts the user's `/INCREMENTAL:NO`
/// before its own `/debug /INCREMENTAL` and asks for a manifest file;
/// radlink crashed on the sequence. The later `/INCREMENTAL` wins, and the
/// relink CMake runs after embedding the manifest must succeed too.
#[test]
fn cmake_incremental_override_and_manifest_file() {
    if !tools() {
        return;
    }
    let t = P::new();
    let object = t.cc("main.c", "int mainCRTStartup(void) { return 42; }");
    for reference in [true, false] {
        let name = tag(reference);
        let exe = t.path(&format!("{name}.exe"));
        let manifest = t.path(&format!("{name}.exe.manifest"));
        let mut command = linker(&t, reference);
        command
            .arg("/nologo")
            .arg(&object)
            .arg(format!("/out:{}", exe.display()))
            .arg(format!("/implib:{}", t.path(&format!("{name}.lib")).display()))
            .arg(format!("/pdb:{}", t.path(&format!("{name}.pdb")).display()))
            .args(["/version:0.0", "/machine:x64", "/INCREMENTAL:NO", "/debug", "/INCREMENTAL"])
            .args(["/subsystem:console", "/nodefaultlib", "/MANIFEST"])
            .arg(format!("/MANIFESTFILE:{}", manifest.display()));
        run(&mut command);
        assert!(std::fs::read_to_string(&manifest).unwrap().contains("<assembly"), "{name}");
        assert_runs_42(&exe);
        run(&mut command);
        assert_runs_42(&exe);
    }
}

/// RAD #529: rustc passes `.rlib` archives whose `lib.rmeta` member is not
/// COFF; radlink stopped with `unknown file format`. As in link.exe, a
/// member that is not an object is ignored unless it is needed.
#[test]
fn archive_member_that_is_not_coff_is_ignored() {
    if !tools() {
        return;
    }
    let t = P::new();
    let object = t.cc("lib.c", "int answer(void) { return 42; }");
    let metadata = t.path("lib.rmeta");
    std::fs::write(&metadata, b"rust\0\0\0\x09\0\0\0\0metadata that is not an object file").unwrap();
    let rlib = t.path("libanswer.rlib");
    run(Command::new("llvm-ar").args(["rcs", "--format=gnu"]).arg(&rlib).arg(&metadata).arg(&object));
    let main = t.cc("main.c", "int answer(void);\nint mainCRTStartup(void) { return answer(); }");
    for reference in [true, false] {
        let exe = t.path(&format!("{}.exe", tag(reference)));
        run(linker(&t, reference)
            .args(["/ENTRY:mainCRTStartup", "/SUBSYSTEM:CONSOLE", "/NODEFAULTLIB", "/OPT:REF,NOICF", "/DEBUG"])
            .arg(format!("/OUT:{}", exe.display()))
            .arg(&main)
            .arg(&rlib));
        assert_runs_42(&exe);
    }
}

/// A `.res` stream: the null header, then each (type, id, data) entry.
fn res_file(path: &Path, entries: &[(u16, u16, &[u8])]) -> PathBuf {
    let header = |bytes: &mut Vec<u8>, size: u32, kind: u16, id: u16, flags: u16, language: u16| {
        bytes.extend_from_slice(&size.to_le_bytes());
        bytes.extend_from_slice(&32u32.to_le_bytes());
        for value in [0xffff, kind, 0xffff, id] {
            bytes.extend_from_slice(&u16::to_le_bytes(value));
        }
        bytes.extend_from_slice(&0u32.to_le_bytes());
        bytes.extend_from_slice(&flags.to_le_bytes());
        bytes.extend_from_slice(&language.to_le_bytes());
        bytes.extend_from_slice(&[0; 8]);
    };
    let mut bytes = Vec::new();
    header(&mut bytes, 0, 0, 0, 0, 0);
    for (kind, id, data) in entries {
        header(&mut bytes, data.len() as u32, *kind, *id, 0x1030, 0x0409);
        bytes.extend_from_slice(data);
        bytes.resize(bytes.len().next_multiple_of(4), 0);
    }
    std::fs::write(path, bytes).unwrap();
    path.to_owned()
}

/// RAD #763: CMake's incremental `vs_link_exe` first links with a manifest
/// resource compiled from an empty manifest file, so the `.res` holds a
/// zero-byte resource. radlink failed with `relocating against symbol that is
/// in a removed section` (`resdat` in `.rsrc$01`). Resource files with no
/// entries and with an empty entry must both link.
#[test]
fn empty_resources_link() {
    if !tools() {
        return;
    }
    let t = P::new();
    let object = t.cc("main.c", "int main(void) { return 42; }\nint mainCRTStartup(void) { return main(); }");
    let header_only = res_file(&t.path("header-only.res"), &[]);
    let empty_manifest = res_file(&t.path("empty-manifest.res"), &[(24, 1, b"")]);
    for (case, res) in [("header-only", &header_only), ("empty-manifest", &empty_manifest)] {
        for reference in [true, false] {
            let name = format!("{case}-{}", tag(reference));
            let exe = t.path(&format!("{name}.exe"));
            let mut command = linker(&t, reference);
            command
                .arg("/nologo")
                .arg(&object)
                .arg(res)
                .arg(format!("/out:{}", exe.display()))
                .arg(format!("/pdb:{}", t.path(&format!("{name}.pdb")).display()))
                .args(["/machine:x64", "/debug", "/INCREMENTAL", "/subsystem:console", "/nodefaultlib"])
                .args(["/entry:mainCRTStartup", "/MANIFEST:NO"]);
            run(&mut command);
            // Windows refuses to load any image with an empty manifest (both
            // linkers' fail with ERROR_BAD_EXE_FORMAT); Wine runs them.
            let runs = !(cfg!(windows) && res == &empty_manifest);
            if runs {
                assert_runs_42(&exe);
            }
            if res == &empty_manifest {
                let dump = readobj(&["--coff-resources"], &exe);
                assert!(dump.contains("MANIFEST"), "{name}: {dump}");
            }
            // CMake relinks once the real manifest exists.
            run(&mut command);
            if runs {
                assert_runs_42(&exe);
            }
        }
    }
}

/// A one-image 16x16 32-bit icon file, and that image's bytes.
fn icon_file(path: &Path) -> Vec<u8> {
    let mut image = Vec::new();
    for value in [40u32, 16, 32] {
        image.extend_from_slice(&value.to_le_bytes());
    }
    image.extend_from_slice(&1u16.to_le_bytes());
    image.extend_from_slice(&32u16.to_le_bytes());
    image.extend_from_slice(&[0; 24]);
    // A distinctive colour gradient, then the AND mask.
    image.extend((0..16 * 16 * 4).map(|index| (index * 7 % 251) as u8));
    image.extend_from_slice(&[0; 16 * 4]);
    let mut file = vec![0, 0, 1, 0, 1, 0, 16, 16, 0, 0, 1, 0, 32, 0];
    file.extend_from_slice(&(image.len() as u32).to_le_bytes());
    file.extend_from_slice(&22u32.to_le_bytes());
    file.extend_from_slice(&image);
    std::fs::write(path, file).unwrap();
    image
}

/// RAD #414: an `.rc` with an `ICON` and an `RCDATA` file linked through its
/// `.res` lost the icon in radlink's image. Both icon resource types and the
/// raw data must reach `.rsrc` as lld-link writes them.
#[test]
fn icon_resources_are_embedded() {
    if !tools() || !bald_test_support_pe::pe::has("llvm-rc") {
        return;
    }
    let t = P::new();
    let icon = icon_file(&t.path("demo.ico"));
    let pack = b"packed image data that must survive verbatim";
    std::fs::write(t.path("images.pack"), pack).unwrap();
    std::fs::write(t.path("demo.rc"), "icon ICON \"demo.ico\"\nimages RCDATA \"images.pack\"\n").unwrap();
    run(Command::new("llvm-rc").current_dir(t.dir.path()).args(["/fo", "demo.res", "/l", "0x409", "--", "demo.rc"]));
    let object = t.cc("demo.c", "int mainCRTStartup(void) { return 42; }");
    let mut dumps = Vec::new();
    for reference in [true, false] {
        let exe = t.path(&format!("{}.exe", tag(reference)));
        run(linker(&t, reference)
            .args(["/nologo", "/incremental:no", "/subsystem:console", "/nodefaultlib", "/entry:mainCRTStartup"])
            .arg(format!("/out:{}", exe.display()))
            .arg(&object)
            .arg(t.path("demo.res")));
        let image = std::fs::read(&exe).unwrap();
        for data in [&icon[..], &pack[..]] {
            assert!(bald_test_support_pe::pe::contains_bytes(&image, data), "{}", tag(reference));
        }
        let dump = readobj(&["--coff-resources"], &exe);
        for text in
            ["Type: ICON (ID 3)", "Type: GROUP_ICON (ID 14)", "Type: RCDATA (ID 10)", "Name: ICON", "Name: IMAGES"]
        {
            assert!(dump.contains(text), "{}: {text}: {dump}", tag(reference));
        }
        // The directory tree matches lld-link's apart from file names and where the
        // data lies: Bald sizes the headers for the sections it keeps, as link.exe
        // does, so `.rsrc` can start a file block earlier (LLD #39727).
        dumps.push(
            dump.lines()
                .filter(|line| {
                    !line.contains("RVA") && !line.contains("Base Table Address") && !line.starts_with("File:")
                })
                .collect::<Vec<_>>()
                .join("\n"),
        );
    }
    assert_eq!(dumps[0], dumps[1]);
}

/// RAD #393: with `-debug` and no `-pdb`, radlink wrote `demo.pdb` to the
/// working directory instead of beside `bin\demo.exe`. The default PDB goes
/// beside the output.
#[test]
fn default_pdb_is_written_beside_an_output_in_a_subdirectory() {
    if !tools() {
        return;
    }
    let t = P::new();
    let object = t.cc("demo.c", "int mainCRTStartup(void) { return 42; }");
    for reference in [true, false] {
        let dir = t.path(tag(reference));
        std::fs::create_dir_all(dir.join("bin")).unwrap();
        std::fs::copy(&object, dir.join("bin/demo.obj")).unwrap();
        run(linker(&t, reference)
            .current_dir(&dir)
            .args(["-nologo", "-debug", "-incremental:no", "-subsystem:console", "-nodefaultlib"])
            .args(["-entry:mainCRTStartup", "-out:bin/demo.exe", "bin/demo.obj"]));
        assert!(dir.join("bin/demo.pdb").is_file(), "{}", tag(reference));
        assert!(!dir.join("demo.pdb").exists(), "{}", tag(reference));
        assert_runs_42(&dir.join("bin/demo.exe"));
    }
}
