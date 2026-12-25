use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_macho::image::{load_commands, segments};
use bald_test_support_macho::macho::{Md, Sdk, have_arm64_clang, ld64, sdk_path, sym_addr};
use std::path::Path;
use std::process::Command;

fn success(command: &mut Command) -> String {
    let output = command.output().unwrap();
    assert!(output.status.success(), "{command:?}: {}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8_lossy(&output.stdout).into_owned()
}

#[test]
fn the_last_entry_operand_names_the_function_in_lc_main() {
    let Some(t) = have_arm64_clang().then(Md::new) else { return };
    let sdk = Sdk::or_stand_in();
    let object = t.cc("entries.c", "int main(void){return 1;} int first(void){return 2;} int second(void){return 3;}");
    let cases: &[(&[&str], &str)] = &[
        (&[], "_main"),
        (&["-e", "_first", "-e", "_second"], "_second"),
        (&["-e", "_second", "-e", "_first"], "_first"),
        (&["-e", "_missing", "-e", "_second"], "_second"),
    ];
    for linker in [std::path::PathBuf::from(env!("CARGO_BIN_EXE_bald")), ld64()] {
        for (index, &(flags, expected)) in cases.iter().enumerate() {
            let image = t.path(&format!("entry-{index}"));
            success(
                Command::new(&linker)
                    .args(["-arch", "arm64", "-platform_version", "macos", "11", "11", "-dead_strip"])
                    .args(flags)
                    .arg(&object)
                    .args(sdk.libs())
                    .arg("-o")
                    .arg(&image),
            );
            let data = std::fs::read(&image).unwrap();
            let text = segments(&data).into_iter().find(|s| s.name == "__TEXT").unwrap();
            let commands: Vec<_> = load_commands(&data).into_iter().filter(|c| c.cmd == 0x8000_0028).collect();
            let [main] = commands.as_slice() else { panic!("expected one LC_MAIN for {linker:?} {flags:?}") };
            let offset = Le::get_at::<u64>(&data, main.offset + 8);
            assert!(offset >= text.fileoff && offset - text.fileoff < text.filesize);
            assert_eq!(text.vmaddr + (offset - text.fileoff), sym_addr(&image, expected), "{linker:?} {flags:?}");
        }
    }
}

/// `-e` names a symbol-table name exactly: `-e _start` is C `start`, so a
/// file defining only C `_start` (`__start`) has no entry, and `-e start`
/// does not find `_start`. bald retried each name with one more underscore.
#[test]
fn the_entry_operand_is_not_retried_with_an_underscore() {
    let Some(t) = have_arm64_clang().then(Md::new) else { return };
    let sdk = Sdk::or_stand_in();
    let underscored = t.cc("underscored.c", "int _start(void){return 1;}");
    let plain = t.cc("plain.c", "int start(void){return 2;}");
    let both = t.cc("both.c", "int start(void){return 3;} int _start(void){return 4;}");
    let cases = [("_start", &underscored, None), ("start", &plain, None), ("_start", &both, Some("_start"))];
    for linker in [std::path::PathBuf::from(env!("CARGO_BIN_EXE_bald")), ld64()] {
        for (index, &(entry, object, expected)) in cases.iter().enumerate() {
            let image = t.path(&format!("underscore-{index}"));
            let output = Command::new(&linker)
                .args(["-arch", "arm64", "-platform_version", "macos", "13", "13", "-e", entry])
                .arg(object)
                .args(sdk.libs())
                .arg("-o")
                .arg(&image)
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&output.stderr);
            let Some(expected) = expected else {
                assert!(!output.status.success(), "{linker:?} -e {entry} linked {object:?}");
                assert!(stderr.contains(entry), "{linker:?}: {stderr}");
                continue;
            };
            assert!(output.status.success(), "{linker:?}: {stderr}");
            let data = std::fs::read(&image).unwrap();
            let text = segments(&data).into_iter().find(|s| s.name == "__TEXT").unwrap();
            let main = load_commands(&data).into_iter().find(|c| c.cmd == 0x8000_0028).unwrap();
            let offset = Le::get_at::<u64>(&data, main.offset + 8);
            assert_eq!(text.vmaddr + (offset - text.fileoff), sym_addr(&image, expected), "{linker:?}");
        }
    }
}

#[test]
fn archive_loading_uses_the_first_spelling_and_force_overrides_start_lib() {
    use bald_test_support_macho::lld_pairs::Image;
    let Some(t) = have_arm64_clang().then(Md::new) else { return };
    let root = t.cc("root.c", "int anchor;");
    let member = t.cc("member.c", "int marker;");
    t.archive("members.a", &[&member]);
    let image = t.path("image");
    let dir = image.parent().unwrap();
    let name = member.file_name().unwrap().to_str().unwrap();
    for linker in [std::path::PathBuf::from(env!("CARGO_BIN_EXE_bald")), ld64()] {
        for (args, extracted) in [
            (vec!["members.a", "-force_load", "members.a"], false),
            (vec!["-force_load", "members.a", "members.a"], true),
            (vec!["--start-lib", name, "--end-lib"], false),
            (vec!["--start-lib", name, "--end-lib", "-all_load"], true),
            (vec!["--start-lib", "-force_load", name, "--end-lib"], true),
        ] {
            success(
                Command::new(&linker)
                    .current_dir(dir)
                    .args(["-dylib", "-arch", "arm64", "-platform_version", "macos", "11", "11"])
                    .arg(&root)
                    .args(&args)
                    .arg("-o")
                    .arg(&image),
            );
            assert_eq!(Image::read(&image).has("_marker"), extracted, "{linker:?} {args:?}");
        }
    }
}

#[cfg(unix)]
#[test]
fn force_load_opens_the_exact_native_archive_name() {
    use bald_test_support_macho::lld_pairs::Image;
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;
    let Some(t) = have_arm64_clang().then(Md::new) else { return };
    let root = t.cc("root.c", "int anchor;");
    let member = t.cc("member.c", "int marker;");
    let archive = t.archive("ordinary.a", &[&member]);
    let native = archive.with_file_name(OsStr::from_bytes(b"member\xff.a"));
    if let Err(error) = std::fs::copy(&archive, &native) {
        assert_eq!(error.raw_os_error(), Some(libc_eilseq()), "{error}");
        return;
    }
    let image = t.path("image");
    for linker in [std::path::PathBuf::from(env!("CARGO_BIN_EXE_bald")), ld64()] {
        success(
            Command::new(&linker)
                .args(["-dylib", "-arch", "arm64", "-platform_version", "macos", "11", "11"])
                .arg(&root)
                .arg("-force_load")
                .arg(&native)
                .arg("-o")
                .arg(&image),
        );
        assert!(Image::read(&image).has("_marker"), "{linker:?}");
    }
}

#[cfg(unix)]
#[test]
fn runtime_search_paths_keep_distinct_native_bytes_and_drop_exact_repeats() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;
    let Some(t) = have_arm64_clang().then(Md::new) else { return };
    let root = t.cc("root.c", "int anchor;");
    let expected = [b"dir/\xfe".as_slice(), b"dir/\xff"];
    for linker in [std::path::PathBuf::from(env!("CARGO_BIN_EXE_bald")), ld64()] {
        let image = t.path("native-rpaths.dylib");
        let mut command = Command::new(linker);
        command.args(["-dylib", "-arch", "arm64", "-platform_version", "macos", "11", "11"]).arg(&root);
        for path in [expected[0], expected[1], expected[0]] {
            command.arg("-rpath").arg(OsStr::from_bytes(path));
        }
        success(command.arg("-o").arg(&image));
        let bytes = std::fs::read(image).unwrap();
        let paths: Vec<_> = load_commands(&bytes)
            .into_iter()
            .filter(|cmd| cmd.cmd == 0x8000_001c)
            .map(|cmd| {
                let start = cmd.offset + Le::get_at::<u32>(&bytes, cmd.offset + 8) as usize;
                let end = cmd.offset + Le::get_at::<u32>(&bytes, cmd.offset + 4) as usize;
                let value = &bytes[start..end];
                &value[..value.iter().position(|&b| b == 0).unwrap()]
            })
            .collect();
        assert_eq!(paths, expected);
    }
}

#[test]
fn library_warnings_follow_live_references_and_warning_controls() {
    let Some(t) = have_arm64_clang().then(Md::new) else { return };
    let object = t.cc(
        "main.c",
        "int used(void); int unused(void); int dead(void) { return unused(); } int main(void) { return used(); }",
    );
    let stub = |stem: &str| {
        let path = t.path(&format!("{stem}.tbd"));
        std::fs::write(&path, format!("--- !tapi-tbd-v3\narchs: [ arm64 ]\nplatform: macosx\ninstall-name: /example/lib{stem}.dylib\nexports:\n  - archs: [ arm64 ]\n    symbols: [ _{stem} ]\n...\n")).unwrap();
        path
    };
    let used = stub("used");
    let unused = stub("unused");
    let unreferenced = stub("unreferenced");
    let alias = t.path("alias.tbd");
    std::fs::copy(&used, &alias).unwrap();
    let member = t.cc("archive.c", "int archived(void) { return 1; }");
    let archive = t.path("libarchive.a");
    success(Command::new("llvm-ar").arg("crs").arg(&archive).arg(member));
    let link = |flags: &[&str]| {
        let output = bald_test_support_macho::macho::link_command()
            .env("BALD_CACHE", t.path("cache"))
            .args(["--no-fork", "--stats", "-o"])
            .arg(t.path("out"))
            .arg(&object)
            .arg(&used)
            .arg(&alias)
            .arg(&unused)
            .arg(&unreferenced)
            .arg(&archive)
            .arg(&archive)
            .args(flags)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        (output.status.success(), stderr)
    };
    let flags = ["-dead_strip", "-warn_unused_dylibs", "-warn_duplicate_libraries"];
    // Repeat the same command: a cached output must not hide diagnostics.
    for _ in 0..2 {
        let (ok, stderr) = link(&flags);
        assert!(ok, "{stderr}");
        assert_eq!(stderr.matches("duplicate library:").count(), 2, "{stderr}");
        assert!(stderr.contains("unused dylib: /example/libunreferenced.dylib"), "{stderr}");
        // Dylib load policy includes references from dead atoms, even though
        // the emitted bindings remain live-only.
        assert!(!stderr.contains("unused dylib: /example/libunused.dylib"), "{stderr}");
        assert!(!stderr.contains("unused dylib: /example/libused.dylib"), "{stderr}");
        assert!(!stderr.contains("null-link"), "{stderr}");
    }
    let symbols = success(Command::new("llvm-nm").arg("-u").arg(t.path("out")));
    assert!(symbols.contains("_used") && !symbols.contains("_unused"), "{symbols}");
    let (ok, stderr) = link(&["-warn_unused_dylibs"]);
    assert!(ok && stderr.contains("unused dylib: /example/libunreferenced.dylib"), "{stderr}");
    assert!(!stderr.contains("unused dylib: /example/libunused.dylib"), "{stderr}");
    for fatal in [&["--fatal-warnings"][..], &["-w", "--fatal-warnings"]] {
        let (ok, stderr) = link(&[&flags[..], fatal].concat());
        assert!(!ok && stderr.contains("error: duplicate library:"), "{stderr}");
    }
    for disable in [&["-no_warn_unused_dylibs", "-no_warn_duplicate_libraries"][..], &["-w"]] {
        let (ok, stderr) = link(&[&flags[..], disable].concat());
        assert!(ok && !stderr.contains("warning:"), "{stderr}");
    }
}

#[test]
fn ast_paths_match_reference_debug_map() {
    bald_test_support_host_tools::skip_unless!(have_arm64_clang(), "skipping: Mach-O LLVM tools unavailable");
    let t = Md::new();
    let object = t.cc("main.c", "int main(void) { return 0; }");
    let first = t.path("one.swiftmodule");
    let second = t.path("two.swiftmodule");
    let lld = ld64();
    for linker in [Path::new(env!("CARGO_BIN_EXE_bald")), &lld] {
        let out = t.path("out");
        success(
            Command::new(linker)
                .args(["-arch", "arm64", "-platform_version", "macos", "11.0", "11.0", "-o"])
                .arg(&out)
                .arg(&object)
                .arg("-add_ast_path")
                .arg(&first)
                .arg("-add_ast_path")
                .arg(&second)
                // No dylib: Bald, like Apple ld, then wants -static.
                .args((linker != lld).then_some("-static"))
                .args(["-e", "_main"]),
        );
        let table = success(Command::new("dsymutil").arg("-s").arg(&out));
        let rows: Vec<_> = table.lines().filter(|line| line.contains("N_AST")).collect();
        assert_eq!(rows.len(), 2, "{table}");
        assert!(rows[0].contains(first.to_str().unwrap()) && rows[1].contains(second.to_str().unwrap()), "{table}");
        assert!(rows.iter().all(|line| line.contains("0000000000000000")), "{table}");
    }
}

#[test]
fn redirected_reexports_are_tracked_and_do_not_change_install_names() {
    bald_test_support_host_tools::skip_unless!(have_arm64_clang(), "skipping: ARM64 clang unavailable");
    let t = Md::new();
    let object = t.cc("main.c", "int selected(void); int main(void) { return selected(); }");
    let umbrella = t.path("umbrella.tbd");
    let replacement = t.path("replacement.tbd");
    let install = "/unavailable/libnested.dylib";
    std::fs::write(&umbrella, format!("--- !tapi-tbd-v3\narchs: [ arm64 ]\nplatform: macosx\ninstall-name: /example/libumbrella.dylib\nexports:\n  - archs: [ arm64 ]\n    re-exports: [ '{install}' ]\n...\n")).unwrap();
    let stub = |symbol: &str| {
        format!(
            "--- !tapi-tbd-v3\narchs: [ arm64 ]\nplatform: macosx\ninstall-name: {install}\nexports:\n  - archs: [ arm64 ]\n    symbols: [ {symbol} ]\n...\n"
        )
    };
    std::fs::write(&replacement, stub("_selected")).unwrap();
    let mut command = bald_test_support_macho::macho::link_command();
    command.env("BALD_CACHE", t.path("cache"));
    command
        .arg("-o")
        .arg(t.path("out"))
        .arg(&object)
        .arg(&umbrella)
        .arg("-dylib_file")
        .arg(format!("{install}:{}", replacement.display()));
    success(
        bald_test_support_macho::macho::link_command()
            .args(command.get_args())
            .env("BALD_CACHE", t.path("cache"))
            .arg("-dependency_info")
            .arg(t.path("dependencies")),
    );
    let dependencies = std::fs::read(t.path("dependencies")).unwrap();
    // Existing inputs are recorded by filesystem identity, even when TMPDIR
    // names that directory through a symlink. Keep the native path bytes.
    let dependency = replacement.canonicalize().unwrap();
    assert!(
        dependencies
            .windows(dependency.as_os_str().as_encoded_bytes().len())
            .any(|window| window == dependency.as_os_str().as_encoded_bytes())
    );
    let libraries = success(Command::new("llvm-objdump").args(["--macho", "--dylibs-used"]).arg(t.path("out")));
    assert!(libraries.contains("/example/libumbrella.dylib") && !libraries.contains("replacement.tbd"), "{libraries}");
    success(&mut command);
    success(&mut command);
    // A same-command relink must reread the selected replacement.
    std::fs::write(&replacement, stub("_different")).unwrap();
    let failed = command.output().unwrap();
    assert!(!failed.status.success(), "stale replacement exports accepted");
    assert!(String::from_utf8_lossy(&failed.stderr).contains("selected"));
}

/// The warning about a `-dylib_file` replacement that cannot be opened went
/// straight to the terminal, so `-fatal_warnings` and `-w` did not apply.
#[test]
fn an_unusable_reexport_override_is_an_ordinary_warning() {
    bald_test_support_host_tools::skip_unless!(have_arm64_clang(), "skipping: ARM64 clang unavailable");
    let t = Md::new();
    let object = t.cc("main.c", "int selected(void); int main(void) { return selected(); }");
    // -dylib_file splits at the first colon, which a Windows path has early,
    // so the library is found below -syslibroot instead.
    let install = "/example/libnested.dylib";
    std::fs::create_dir(t.path("example")).unwrap();
    let stub = |name: &str, exports: &str| {
        format!(
            "--- !tapi-tbd-v3\narchs: [ arm64 ]\nplatform: macosx\ninstall-name: {name}\nexports:\n  - archs: [ arm64 ]\n    {exports}\n...\n"
        )
    };
    let umbrella = t.path("umbrella.tbd");
    std::fs::write(&umbrella, stub("/example/libumbrella.dylib", &format!("re-exports: [ '{install}' ]"))).unwrap();
    std::fs::write(t.path("example/libnested.tbd"), stub(install, "symbols: [ _selected ]")).unwrap();
    let link = |extra: &[&str]| {
        let output = bald_test_support_macho::macho::link_command()
            .env("BALD_CACHE", t.path("cache"))
            .arg("-o")
            .arg(t.path("out"))
            .args([&object, &umbrella])
            .arg("-syslibroot")
            .arg(t.path(""))
            .arg("-dylib_file")
            .arg(format!("{install}:{}", t.path("missing").display()))
            .args(extra)
            .output()
            .unwrap();
        (output.status.success(), String::from_utf8_lossy(&output.stderr).into_owned())
    };
    // A relink that has nothing to do repeats the warning.
    for _ in 0..2 {
        let (linked, stderr) = link(&[]);
        assert!(linked && stderr.matches("ignoring -dylib_file option").count() == 1, "{stderr}");
    }
    let (linked, stderr) = link(&["-w"]);
    assert!(linked && !stderr.contains("-dylib_file"), "{stderr}");
    let (linked, stderr) = link(&["-fatal_warnings"]);
    assert!(!linked && stderr.contains("ignoring -dylib_file option"), "{stderr}");
}

#[test]
fn retained_lto_object_supports_debugging_and_is_recreated() {
    bald_test_support_host_tools::skip_unless!(cfg!(target_os = "macos"), "skipping: native macOS libLTO required");
    let t = Md::new();
    let source = t.path("main.c");
    let object = t.path("main.o");
    let retained = t.path("retained.o");
    std::fs::write(&source, "int main(void) { return 0; }").unwrap();
    success(Command::new("xcrun").args(["clang", "-flto", "-g", "-c"]).arg(&source).arg("-o").arg(&object));
    let clang = success(Command::new("xcrun").args(["-f", "clang"]));
    let lto = Path::new(clang.trim()).parent().unwrap().parent().unwrap().join("lib/libLTO.dylib");
    let mut command = bald_test_support_macho::macho::link_command();
    command.env("BALD_CACHE", t.path("cache"));
    command
        .args(["-arch", "arm64", "-static", "-e", "_main", "-o"])
        .arg(t.path("out"))
        .arg(&object)
        .arg("-lto_library")
        .arg(lto)
        .arg("-object_path_lto")
        .arg(&retained);
    for _ in 0..2 {
        success(&mut command);
        assert!(retained.exists());
        let map = success(Command::new("dsymutil").args(["--dump-debug-map"]).arg(t.path("out")));
        assert!(map.contains(retained.to_str().unwrap()) && !map.contains("<lto>"), "{map}");
        success(Command::new("dsymutil").arg(t.path("out")).arg("-o").arg(t.path("out.dSYM")));
        std::fs::remove_file(&retained).unwrap();
    }
    std::fs::write(&retained, b"previous side output").unwrap();
    // Failure after code generation must roll back the requested side output.
    let failed =
        command.args(["-sectcreate", "__TEXT", "__probe"]).arg(t.path("missing-section-data")).output().unwrap();
    assert!(!failed.status.success());
    assert_eq!(std::fs::read(&retained).unwrap(), b"previous side output");
}

#[test]
fn binary_reexport_override_matches_apple_linker() {
    bald_test_support_host_tools::skip_unless!(
        cfg!(target_os = "macos"),
        "skipping: Apple linker required for -dylib_file reference"
    );
    let t = Md::new();
    let sdk = sdk_path().expect("macOS SDK");
    let nested = t.cc("nested.c", "int selected(void) { return 42; }");
    let umbrella = t.cc("umbrella.c", "int anchor(void) { return 0; }");
    let main = t.cc("main.c", "int selected(void); int main(void) { return selected(); }");
    let install = "/unavailable/libnested.dylib";
    let nested_dylib = t.path("nested.dylib");
    let umbrella_dylib = t.path("umbrella.dylib");
    let replacement = t.path("relocated.dylib");
    let base = || {
        let mut command = Command::new(ld64());
        command.args(["-arch", "arm64", "-platform_version", "macos", "11.0", "11.0"]);
        command
    };
    success(base().args(["-dylib", "-install_name", install]).arg(nested).arg("-o").arg(&nested_dylib));
    success(
        base()
            .args(["-dylib", "-install_name", "/example/umbrella.dylib"])
            .arg(umbrella)
            .arg("-reexport_library")
            .arg(&nested_dylib)
            .arg("-o")
            .arg(&umbrella_dylib),
    );
    std::fs::rename(nested_dylib, &replacement).unwrap();
    for linker in [env!("CARGO_BIN_EXE_bald"), "/usr/bin/ld"] {
        let output = t.path("out");
        success(
            Command::new(linker)
                .args(["-arch", "arm64", "-platform_version", "macos", "11.0", "11.0", "-syslibroot"])
                .arg(&sdk)
                .arg("-lSystem")
                .arg(&main)
                .arg(&umbrella_dylib)
                .arg("-dylib_file")
                .arg(format!("{install}:{}", replacement.display()))
                .arg("-o")
                .arg(&output),
        );
        let libs = success(Command::new("llvm-objdump").args(["--macho", "--dylibs-used"]).arg(&output));
        assert!(libs.contains("/example/umbrella.dylib") && !libs.contains("relocated.dylib"), "{libs}");
    }
}

#[cfg(unix)]
#[test]
fn dependency_info_preserves_native_bytes_for_inputs_and_output() {
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt;
    bald_test_support_host_tools::skip_unless!(have_arm64_clang(), "skipping: Mach-O LLVM tools unavailable");
    let t = Md::new();
    let original = t.cc("main.c", "int main(void) { return 0; }");
    let raw = t.path("base").with_file_name(OsString::from_vec(b"a\xff.o".to_vec()));
    let replacement = t.path("a\u{fffd}.o");
    // APFS refuses names that are not UTF-8 (EILSEQ).
    if let Err(error) = std::fs::copy(&original, &raw) {
        assert_eq!(error.raw_os_error(), Some(libc_eilseq()), "{error}");
        eprintln!("skipping: the filesystem refuses non-UTF-8 names");
        return;
    }
    let helper = t.cc("helper.c", "int helper(void) { return 7; }");
    std::fs::copy(&helper, &replacement).unwrap();
    let out = t.path("out-é");
    let ledger = t.path("dependencies");
    for linker in [std::path::PathBuf::from(env!("CARGO_BIN_EXE_bald")), ld64()] {
        success(
            Command::new(&linker)
                .args(["-arch", "arm64", "-platform_version", "macos", "11.0", "11.0", "-e", "_main", "-o"])
                .arg(&out)
                .arg(&raw)
                .arg(&replacement)
                .args((linker != ld64()).then_some("-static"))
                .arg("-dependency_info")
                .arg(&ledger),
        );
        let bytes = std::fs::read(&ledger).unwrap();
        let records: Vec<_> = bytes.split(|byte| *byte == 0).filter(|record| !record.is_empty()).collect();
        for path in [&raw, &replacement] {
            // Bald records existing inputs' canonical filesystem identities;
            // LLD records its input buffer names as supplied. Both retain the
            // native bytes, distinguishing 0xff from the UTF-8 replacement char.
            let input = if linker == ld64() { path.clone() } else { path.canonicalize().unwrap() };
            let mut expected = vec![0x10];
            expected.extend_from_slice(input.as_os_str().as_encoded_bytes());
            assert!(records.contains(&expected.as_slice()), "missing native input {input:?}");
        }
        let mut expected = vec![0x40];
        expected.extend_from_slice(out.as_os_str().as_encoded_bytes());
        assert!(records.contains(&expected.as_slice()), "missing native output");
    }
}

/// `EILSEQ`, which a filesystem returns for a name it cannot encode.
#[cfg(unix)]
fn libc_eilseq() -> i32 {
    if cfg!(target_os = "linux") { 84 } else { 92 }
}

#[test]
fn undefined_warnings_follow_live_imports_and_explicit_exemptions() {
    let Some(t) = have_arm64_clang().then(Md::new) else { return };
    let object = t.cc("ref.c", "extern int missing; int *refs[2] = {&missing, &missing};");
    let library = t.cc("lib.c", "int missing = 9;");
    let provider = t.path("libprovider.dylib");
    let bald = Path::new(env!("CARGO_BIN_EXE_bald"));
    let config = ["-arch", "arm64", "-platform_version", "macos", "11", "11", "-dylib"];
    success(Command::new(bald).args(config).arg(&library).arg("-o").arg(&provider));
    for (index, (flags, provide, ok, warned)) in [
        (&[][..], false, true, true),
        (&["-fatal_warnings"], false, false, true),
        (&["-fatal_warnings", "-U", "_missing"], false, true, false),
        (&["-fatal_warnings", "-u", "_missing", "-U", "_missing"], false, true, false),
        (&["-fatal_warnings"], true, true, false),
        (&["-u", "_missing"], false, true, true),
        (&["-undefined", "suppress"], false, true, false),
    ]
    .into_iter()
    .enumerate()
    {
        let out = t.path(&format!("policy-{index}.dylib"));
        let result = Command::new(bald)
            .args(config)
            .args(["-flat_namespace", "-undefined", "warning"])
            .args(flags)
            .arg(&object)
            .args(provide.then_some(&provider))
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert_eq!((result.status.success(), out.exists()), (ok, ok), "{flags:?}: {stderr}");
        assert_eq!(stderr.matches("undefined symbol: _missing").count(), usize::from(warned), "{flags:?}: {stderr}");
    }
    // ld64.lld synthesizes boundary symbols and ignores DTrace probe names,
    // so neither is reported as undefined, even when fatal.
    for (index, name) in ["section$start$bad", "segment$end$bad", "___dtrace_probe"].into_iter().enumerate() {
        let out = t.path(&format!("unreported-{index}.dylib"));
        let result = Command::new(bald)
            .args(config)
            .args(["-flat_namespace", "-undefined", "warning", "-fatal_warnings", "-U", "_missing", "-u", name])
            .arg(&object)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(result.status.success() && out.exists() && stderr.is_empty(), "{name}: {stderr}");
    }
}
