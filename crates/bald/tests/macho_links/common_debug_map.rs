use bald_test_support_macho::lld_pairs::{Image, N_FUN, N_GSYM, N_OSO};
use bald_test_support_macho::macho::Md;
use std::collections::BTreeSet;
use std::path::PathBuf;

const COMMON_USER: &str = "int common; int api(void) { return common; }";

#[test]
fn common_symbols_get_a_global_debug_map_entry() {
    let Some(t) = crate::support::lld_pairs() else { return };
    let obj = t.cc("arm64", COMMON_USER, &["-g", "-fcommon"], "c");
    for image in t.both("arm64", &[&obj], &["-dylib"]) {
        assert!(!image.stabs_of("_common", N_GSYM).is_empty(), "{:?}", image.stabs());
    }
}

#[test]
fn common_debug_entries_follow_the_winning_definition() {
    let Some(t) = crate::support::lld_pairs() else { return };
    for arch in ["arm64", "x86_64"] {
        for strong in [false, true] {
            let a = t.cc(arch, COMMON_USER, &["-g", "-fcommon"], "c");
            let definition = format!("int common{}", if strong { " = 7;" } else { ";" });
            let b = t.cc(arch, &definition, &["-g", "-fcommon"], "c");
            for flags in [&["-dylib"][..], &["-dylib", "-dead_strip"]] {
                for image in t.both(arch, &[&a, &b], flags) {
                    let records = image.stabs_of("_common", N_GSYM);
                    assert!(!records.is_empty(), "{arch} strong={strong}: {:?}", image.stabs());
                    let sections = image.sections();
                    for record in records {
                        assert_eq!(record.n_value, image.value("_common"), "{arch} strong={strong} {flags:?}");
                        assert!(record.n_sect > 0, "{arch} strong={strong} {flags:?}");
                        assert!(
                            sections.iter().any(|s| s.address <= record.n_value && record.n_value < s.address + s.size),
                            "{arch} strong={strong} {flags:?}"
                        );
                    }
                }
            }
        }
    }
}

/// `same.c` in two directories, each defining a common and a weak `api`.
fn same_basename_objects(md: &Md, arch: &str) -> Vec<PathBuf> {
    let target = format!("{arch}-apple-macos11");
    [
        ("first", "int common; __attribute__((weak)) int api(void){return common;}"),
        ("second", "int common; __attribute__((weak)) int api(void){return 7;}"),
    ]
    .into_iter()
    .map(|(directory, body)| {
        std::fs::create_dir_all(md.path(directory)).unwrap();
        md.compile(&["clang", "-target", &target], &format!("{directory}/same.c"), body, &["-g", "-fcommon"])
    })
    .collect()
}

#[test]
fn partial_debug_maps_keep_owners_that_share_a_basename() {
    let Some(t) = crate::support::lld_pairs() else { return };
    for arch in ["arm64", "x86_64"] {
        let inputs = same_basename_objects(&t.md, arch);
        let expected: BTreeSet<String> = inputs.iter().map(|p| p.to_string_lossy().into_owned()).collect();
        for order in [[&inputs[0], &inputs[1]], [&inputs[1], &inputs[0]]] {
            let order = order.map(PathBuf::as_path);
            let (moved, _) = t.link(arch, false, &order, &["-r"], true);
            let moved = moved.unwrap();
            let partial = Image::read(&moved);
            let (last, _) = t.link_ok(arch, false, &[&moved], &["-dylib"]);
            let strong = t.cc(arch, "int common = 9;", &["-g"], "c");
            let (overridden, _) = t.link_ok(arch, false, &[&moved, &strong], &["-dylib"]);
            let records = overridden.stabs_of("_common", N_GSYM);
            assert_eq!(records.len(), 1, "{:?}", overridden.stabs());
            assert_eq!(records[0].n_value, overridden.value("_common"));

            let owners: Vec<String> = last.stabs().into_iter().filter(|s| s.n_type == N_OSO).map(|s| s.name).collect();
            assert_eq!(owners.len(), 2, "{owners:?}");
            assert_eq!(owners.into_iter().collect::<BTreeSet<_>>(), expected);
            for (image, is_partial) in [(&partial, true), (&last, false)] {
                assert!(!image.stabs_of("_common", N_GSYM).is_empty());
                for stab in image.stabs() {
                    let what = (arch, order, is_partial, &stab.name);
                    if is_partial && (stab.name.as_str(), stab.n_type) == ("_common", N_GSYM) {
                        assert_eq!((stab.n_sect, stab.n_value), (0, 0), "{what:?}");
                    } else if [("_common", N_GSYM), ("_api", N_FUN)].contains(&(stab.name.as_str(), stab.n_type)) {
                        assert_eq!(stab.n_value, image.value(&stab.name), "{what:?}");
                        assert!(stab.n_sect > 0, "{what:?}");
                    }
                }
            }
        }
    }
}

/// Rewrite every N_GSYM of the object at `path` as ld64 -r writes it:
/// sectionless, with value 0.
fn sectionless_gsyms(path: &std::path::Path) {
    let mut bytes = std::fs::read(path).unwrap();
    let u32_at = |bytes: &[u8], at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
    let (mut at, commands) = (32, u32_at(&bytes, 16));
    for _ in 0..commands {
        if u32_at(&bytes, at) == 2 {
            let (symoff, nsyms) = (u32_at(&bytes, at + 8), u32_at(&bytes, at + 12));
            for entry in (0..nsyms).map(|index| symoff + index * 16) {
                if bytes[entry + 4] == N_GSYM {
                    bytes[entry + 5] = 0;
                    bytes[entry + 8..entry + 16].fill(0);
                }
            }
        }
        at += u32_at(&bytes, at + 4);
    }
    std::fs::write(path, bytes).unwrap();
}

/// ld64 -r writes N_GSYM rows without a section or address; dsymutil finds
/// the variable by name. Forwarding one translated address 0, the object's
/// first atom, into a code address, and dropped the row when -dead_strip
/// removed that atom.
#[test]
fn sectionless_global_stabs_pass_through() {
    let Some(t) = crate::support::lld_pairs() else { return };
    let source = "__attribute__((visibility(\"hidden\"))) int unused_first(void) { return 1; }\nint gvar = 5;\nint api(void) { return gvar; }\n";
    let object = t.cc("arm64", source, &["-g"], "c");
    let (relocatable, _) = t.link("arm64", false, &[&object], &["-r"], true);
    let relocatable = relocatable.unwrap();
    sectionless_gsyms(&relocatable);
    for flags in [&[][..], &["-dead_strip"]] {
        let (image, _) = t.link_ok("arm64", false, &[&relocatable], &[&["-dylib"], flags].concat());
        let records = image.stabs_of("_gvar", N_GSYM);
        assert_eq!(records.len(), 1, "{flags:?}: {:?}", image.stabs());
        assert_eq!((records[0].n_sect, records[0].n_value), (0, 0), "{flags:?}");
    }
}

/// A data-only object from `-r` has an empty `__text` at address 0. Data
/// stabs at addresses past it were translated through that empty section,
/// to code addresses.
#[test]
fn data_stabs_skip_empty_sections() {
    let Some(t) = crate::support::lld_pairs() else { return };
    let data = t.cc("arm64", "int gd = 5;\nstatic int sd[2] = {1, 2};\nint *pd = sd;\n", &["-g"], "c");
    let main = t.cc("arm64", "extern int gd, *pd;\nint api(void) { return gd + *pd; }\n", &["-g"], "c");
    let (relocatable, _) = t.link("arm64", false, &[&data], &["-r"], true);
    let (image, _) = t.link_ok("arm64", false, &[&main, &relocatable.unwrap()], &["-dylib"]);
    for (name, kind) in [("_gd", N_GSYM), ("_pd", N_GSYM), ("_sd", 0x26)] {
        let records = image.stabs_of(name, kind);
        assert!(!records.is_empty(), "{name}: {:?}", image.stabs());
        for record in records {
            assert_eq!(record.n_value, image.value(name), "{name}: {:?}", image.stabs());
        }
    }
}

/// An archive may hold several members of one name: each N_OSO carries its
/// own member's date, or dsymutil skips the second as a duplicate. A
/// universal archive's dates are its slice's.
#[test]
fn archive_debug_map_dates_are_the_members_own() {
    let Some(t) = crate::support::lld_pairs() else { return };
    let set_date = |path: &std::path::Path, seconds: u64| {
        let time = std::time::UNIX_EPOCH + std::time::Duration::from_secs(seconds);
        std::fs::File::options().write(true).open(path).unwrap().set_modified(time).unwrap();
    };
    let one = t.cc("arm64", "int one(int x) { return x + 1; }\n", &["-g"], "c");
    let two = t.cc("arm64", "int two(int x) { return x + 2; }\n", &["-g"], "c");
    let main = t.cc("arm64", "int one(int), two(int);\nint api(void) { return one(1) + two(2); }\n", &["-g"], "c");
    let (first, second) = (t.path("d1/x.o"), t.path("d2/x.o"));
    for (from, to, date) in [(&one, &first, 1_704_067_200), (&two, &second, 1_735_689_600)] {
        std::fs::create_dir_all(to.parent().unwrap()).unwrap();
        std::fs::copy(from, to).unwrap();
        set_date(to, date);
    }
    let archive = t.path("libd.a");
    let ar = |args: &[&std::ffi::OsStr]| {
        let output = std::process::Command::new("llvm-ar").args(args).output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    };
    ar(&["qcU".as_ref(), "--format=darwin".as_ref(), archive.as_os_str(), first.as_os_str(), second.as_os_str()]);
    let link = |inputs: &[&std::path::Path]| {
        let out = t.path("dated");
        let output = std::process::Command::new(bald_test_support_base::bald_executable())
            .args(["--no-fork", "-dylib", "-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "-o"])
            .arg(&out)
            .args(inputs)
            .env("ZERO_AR_DATE", "0")
            .env("BALD_CACHE", "0")
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        Image::read(&out)
    };
    let image = link(&[&main, &archive]);
    let dates: BTreeSet<u64> = (image.stabs().into_iter())
        .filter(|stab| stab.n_type == N_OSO && stab.name.ends_with("libd.a(x.o)"))
        .map(|stab| stab.n_value)
        .collect();
    assert_eq!(dates, BTreeSet::from([1_704_067_200, 1_735_689_600]), "{:?}", image.stabs());
    // A member whose own name holds a parenthesis: the archive path ends at
    // the first `(` that leaves an archive, not at the last one.
    let paren = t.path("d3/f(1).o");
    std::fs::create_dir_all(paren.parent().unwrap()).unwrap();
    std::fs::copy(&one, &paren).unwrap();
    set_date(&paren, 1_704_067_200);
    let paren_archive = t.path("libp.a");
    ar(&["qcU".as_ref(), "--format=darwin".as_ref(), paren_archive.as_os_str(), paren.as_os_str()]);
    let main = t.cc("arm64", "int one(int);\nint api(void) { return one(1); }\n", &["-g"], "c");
    let image = link(&[&main, &paren_archive]);
    assert!(
        (image.stabs().iter())
            .any(|stab| stab.n_type == N_OSO && stab.name.ends_with("libp.a(f(1).o)") && stab.n_value == 1_704_067_200),
        "{:?}",
        image.stabs()
    );
    // A thin archive holds its members' dates, not their contents: a lookup
    // that stepped over each member's size refused to link.
    let thin = t.path("thin.a");
    ar(&["rcUT".as_ref(), "--format=gnu".as_ref(), thin.as_os_str(), first.as_os_str(), second.as_os_str()]);
    assert!(std::fs::read(&thin).unwrap().starts_with(b"!<thin>\n"));
    let both = t.cc("arm64", "int one(int), two(int);\nint api(void) { return one(two(1)); }\n", &["-g"], "c");
    let image = link(&[&both, &thin]);
    let dates: BTreeSet<u64> = (image.stabs().into_iter())
        .filter(|stab| stab.n_type == N_OSO && stab.name.contains("thin.a("))
        .map(|stab| stab.n_value)
        .collect();
    assert_eq!(dates, BTreeSet::from([1_704_067_200, 1_735_689_600]), "{:?}", image.stabs());
    // A universal archive with an x86_64 slice beside the arm64 one.
    let x86 = t.cc("x86_64", "int one(int x) { return x + 1; }\n", &["-g"], "c");
    let (arm_archive, x86_archive, fat) = (t.path("la.a"), t.path("lx.a"), t.path("fat.a"));
    ar(&["qcU".as_ref(), "--format=darwin".as_ref(), arm_archive.as_os_str(), first.as_os_str()]);
    ar(&["qcU".as_ref(), "--format=darwin".as_ref(), x86_archive.as_os_str(), x86.as_os_str()]);
    let Some(lipo) = ["llvm-lipo", "llvm-lipo-18"].into_iter().find_map(|lipo| {
        let mut command = std::process::Command::new(lipo);
        command.arg("-create").args([&arm_archive, &x86_archive]).arg("-output").arg(&fat).output().ok()
    }) else {
        return;
    };
    assert!(lipo.status.success(), "{}", String::from_utf8_lossy(&lipo.stderr));
    let main = t.cc("arm64", "int one(int);\nint api(void) { return one(1); }\n", &["-g"], "c");
    let image = link(&[&main, &fat]);
    assert!(
        image.stabs().iter().any(|stab| stab.n_type == N_OSO && stab.n_value == 1_704_067_200),
        "{:?}",
        image.stabs()
    );
}

/// The `-object_path_lto` object is published only when the link commits,
/// after the debug map is written: its date must be the staged file's own,
/// not zero on a first link or the replaced file's on a relink.
#[test]
fn lto_object_debug_map_date_is_the_written_files() {
    let Some(t) = crate::support::lld_pairs() else { return };
    let one = t.cc("arm64", "int one(int x) { return x + 1; }\n", &["-g", "-O1", "-flto"], "c");
    let main = t.cc("arm64", "int one(int);\nint api(void) { return one(1); }\n", &["-g", "-O1", "-flto"], "c");
    let (object, out) = (t.path("lto.o"), t.path("lto.dylib"));
    for _ in 0..2 {
        let output = std::process::Command::new(bald_test_support_base::bald_executable())
            .args(["--no-fork", "-dylib", "-arch", "arm64", "-platform_version", "macos", "13.0", "13.0"])
            .arg("-object_path_lto")
            .arg(&object)
            .arg("-o")
            .arg(&out)
            .args([&main, &one])
            .env("ZERO_AR_DATE", "0")
            .env("BALD_CACHE", "0")
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let written = std::fs::metadata(&object).unwrap().modified().unwrap();
        let written = written.duration_since(std::time::UNIX_EPOCH).unwrap().as_secs();
        let image = Image::read(&out);
        let dates: Vec<u64> = (image.stabs().into_iter())
            .filter(|stab| stab.n_type == N_OSO && stab.name.ends_with("lto.o"))
            .map(|stab| stab.n_value)
            .collect();
        assert_eq!(dates, [written], "{:?}", image.stabs());
        // Let the relink's file get a later date than this one.
        std::thread::sleep(std::time::Duration::from_millis(1100));
    }
}

/// Without `-object_path_lto` no file holds the LTO object. Its debug-map
/// path was `<lto:0>` in the directory the link ran in, so the output named
/// that directory and changed with it.
#[test]
fn lto_debug_maps_do_not_name_the_working_directory() {
    let Some(t) = crate::support::lld_pairs() else { return };
    let object = t.cc("arm64", "int api(void) { return 1; }\n", &["-g", "-O1", "-flto"], "c");
    let out = t.path("lto.dylib");
    let output = std::process::Command::new(bald_test_support_base::bald_executable())
        .args(["--no-fork", "-dylib", "-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "-o"])
        .args([&out, &object])
        .env("BALD_CACHE", "0")
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let image = Image::read(&out);
    let paths: Vec<String> =
        (image.stabs().into_iter()).filter(|stab| stab.n_type == N_OSO).map(|stab| stab.name).collect();
    assert_eq!(paths, ["/tmp/lto.tmp"], "{:?}", image.stabs());
}
