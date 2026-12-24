#![cfg(target_os = "linux")]
use bald_test_support_base::elf_tools::{read_at_va, tools_available};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_host_tools::skip_unless;
use std::path::Path;
use std::process::Command;

use crate::support::{bald_ok, write};
use bald_test_support_lld::{Flavor, reference_lld_path};

fn lld_ok(dir: &Path, args: &[&str]) {
    Command::new(reference_lld_path(Flavor::LdLld)).current_dir(dir).args(args).checked_as("reference ld.lld");
}

fn readelf(args: &[&str], file: &Path) -> String {
    let out = Command::new("readelf").args(args).arg(file).checked_output();
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The value of dynamic tag `tag` (as readelf prints it, e.g.
/// `0x000000007000000d`), if present.
fn dynamic_tag(file: &Path, tag: &str) -> Option<String> {
    readelf(&["-dW"], file)
        .lines()
        .find(|line| line.trim_start().starts_with(tag))
        .and_then(|line| line.split_whitespace().last().map(str::to_owned))
}

/// `(symbol, size)` of each MTE global descriptor `llvm-readelf --memtag`
/// decodes, naming each tagged address by the `.symtab` symbol there.
fn memtag_globals(file: &Path) -> Vec<(String, String)> {
    let out = Command::new("llvm-readelf").arg("--memtag").arg(file).checked_output();
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let symbols = readelf(&["-sW"], file);
    let name_at = |address: u64| {
        symbols
            .lines()
            .filter_map(|line| {
                let parts: Vec<&str> = line.split_whitespace().collect();
                (parts.len() >= 8 && parts[3] == "OBJECT" && u64::from_str_radix(parts[1], 16).ok() == Some(address))
                    .then(|| parts[7].to_owned())
            })
            .next()
            .unwrap_or_else(|| format!("{address:#x}"))
    };
    let mut found: Vec<(String, String)> = text
        .lines()
        .skip_while(|line| !line.contains("Memtag Global Descriptors"))
        .skip(1)
        .filter_map(|line| {
            let (address, size) = line.trim().split_once(": ")?;
            let address = u64::from_str_radix(address.strip_prefix("0x")?, 16).ok()?;
            Some((name_at(address), size.trim().to_owned()))
        })
        .collect();
    found.sort();
    found
}

/// Android's MTE global tagging (`clang -fsanitize=memtag-globals`, as the NDK
/// enables for `memtag_globals` builds) leaves an
/// SHT_AARCH64_MEMTAG_GLOBALS_STATIC `.memtag.globals.static` section whose
/// R_AARCH64_NONE relocations name every global to tag. LLD 23 turns it into an
/// allocated `.memtag.globals.dynamic` (SHT_AARCH64_MEMTAG_GLOBALS_DYNAMIC)
/// holding the ULEB128 descriptors bionic reads, points
/// DT_AARCH64_MEMTAG_GLOBALS / DT_AARCH64_MEMTAG_GLOBALSSZ at it and keeps the
/// tagged globals' GOT loads (an untagged `adrp+add` address would fault once
/// tagged).
#[test]
fn lld_aarch64_memtag_globals_get_dynamic_descriptors() {
    skip_unless!(tools_available(&["clang", "readelf", "llvm-readelf"]));
    let dir = tempfile::tempdir().expect("temp dir");
    let dir = dir.path();
    let src = write(
        dir,
        "g.c",
        "int arr[16] = {1, 2, 3};\n\
         static char buf[100];\n\
         const char *strs[] = {\"a\", \"b\"};\n\
         int *pa = &arr[3];\n\
         char *get(void) { return buf; }\n\
         int *ga(void) { return arr; }\n",
    );
    let compiled = Command::new("clang")
        .args([
            "--target=aarch64-linux-android34",
            "-march=armv8.5a+memtag",
            "-fsanitize=memtag-globals",
            "-fPIC",
            "-O2",
            "-c",
        ])
        .input_output(&src, dir.join("g.o"))
        .output()
        .expect("run clang");
    skip_unless!(compiled.status.success(), "skipping: clang cannot build memtag-globals objects");
    // An untagged NOBITS input crosses the genuine 64 MiB planning threshold
    // without a large object or output payload. The planning layout must still
    // value the tagged symbols whose dynamic descriptors finalization reads.
    let padding = write(dir, "padding.s", ".section .bss.lazy_planning,\"aw\",@nobits\n.space 67108864\n");
    Command::new("clang")
        .args(["--target=aarch64-linux-android34", "-c"])
        .input_output(&padding, dir.join("padding.o"))
        .checked_as("assemble untagged NOBITS padding");
    for (case, padding) in [("small", &[][..]), ("long-planning", &["padding.o"][..])] {
        let args: Vec<&str> = ["-shared", "-z", "memtag-mode=sync", "-z", "memtag-heap", "g.o"]
            .into_iter()
            .chain(padding.iter().copied())
            .collect();
        let reference_name = format!("ref-{case}.so");
        lld_ok(dir, &[&args[..], &["-o", reference_name.as_str()]].concat());

        let globals = "0x000000007000000d";
        let reference = dir.join(&reference_name);
        assert!(dynamic_tag(&reference, globals).is_some(), "{case}: LLD writes DT_AARCH64_MEMTAG_GLOBALS");
        let descriptors = memtag_globals(&reference);
        assert!(descriptors.len() >= 4, "{case}: LLD describes every tagged global: {descriptors:?}");

        let bald_name = format!("bald-{case}.so");
        bald_ok(dir, "ld.lld", &[&args[..], &["-o", bald_name.as_str()]].concat());
        let bald = dir.join(bald_name);
        assert!(
            dynamic_tag(&bald, globals).is_some(),
            "{case}: bald writes no DT_AARCH64_MEMTAG_GLOBALS:\n{}",
            readelf(&["-dW"], &bald)
        );
        assert_eq!(memtag_globals(&bald), descriptors, "{case}: the descriptors must describe the same tagged globals");
    }
}

/// An object built without `-fsanitize=memtag-globals` reaches globals by
/// untagged addresses, which fault once the global is tagged: LLD tags only
/// the globals every object that mentions them agrees on. bald tagged them if
/// any object did, and refused the link where the definition was untagged.
#[test]
fn lld_aarch64_memtag_globals_need_every_object_to_agree() {
    skip_unless!(tools_available(&["clang", "readelf", "llvm-readelf"]));
    let dir = tempfile::tempdir().expect("temp dir");
    let dir = dir.path();
    let sources = [
        ("def", "int g[4] = {1}; int h[4] = {2}; int only[4] = {3}; int *p = &g[2];\n"),
        (
            "use",
            "extern int g[4]; extern int h[4]; int own[4] = {4}; int use(int i) { return g[i] + h[i] + own[i]; }\n",
        ),
    ];
    for (name, text) in sources {
        let source = write(dir, &format!("{name}.c"), text);
        for (suffix, flags) in [("tagged", &["-fsanitize=memtag-globals"][..]), ("plain", &[])] {
            let compiled = Command::new("clang")
                .args(["--target=aarch64-linux-android34", "-march=armv8.5a+memtag", "-fPIC", "-O2", "-c"])
                .args(flags)
                .input_output(&source, dir.join(format!("{name}-{suffix}.o")))
                .output()
                .expect("run clang");
            skip_unless!(compiled.status.success(), "skipping: clang cannot build memtag-globals objects");
        }
    }
    let relr = &["-z", "pack-relative-relocs"][..];
    for (inputs, expected) in [
        (["def-tagged.o", "use-tagged.o"], &["g", "h", "only", "own", "p"][..]),
        (["def-tagged.o", "use-plain.o"], &["only", "p"]),
        (["use-plain.o", "def-tagged.o"], &["only", "p"]),
        (["def-plain.o", "use-tagged.o"], &["own"]),
        (["use-tagged.o", "def-plain.o"], &["own"]),
    ] {
        for flags in [&[][..], relr] {
            let args = [&["-shared", "-z", "memtag-mode=sync"][..], flags, &inputs[..]].concat();
            lld_ok(dir, &[&args[..], &["-o", "reference.so"]].concat());
            bald_ok(dir, "ld.lld", &[&args[..], &["-o", "bald.so"]].concat());
            let tagged = memtag_globals(&dir.join("bald.so"));
            let names: Vec<&str> = tagged.iter().map(|(name, _)| name.as_str()).collect();
            assert_eq!(names, expected, "{inputs:?} {flags:?}");
            assert_eq!(tagged, memtag_globals(&dir.join("reference.so")), "{inputs:?} {flags:?}");
        }
    }
}

/// `-r` cannot say which of its inputs reach a global untagged, so it keeps no
/// tagging records. bald merged them: the final link then tagged `g`, which
/// `use-plain.o` reads untagged, and that read faults.
#[test]
fn partial_links_do_not_claim_memtag_agreement() {
    skip_unless!(tools_available(&["clang", "readelf", "llvm-readelf"]));
    let dir = tempfile::tempdir().expect("temp dir");
    let dir = dir.path();
    let clang = |name: &str, text: &str, flags: &[&str]| {
        let source = write(dir, &format!("{name}.c"), text);
        Command::new("clang")
            .args(["--target=aarch64-linux-android34", "-march=armv8.5a+memtag", "-fPIC", "-O2", "-c"])
            .args(flags)
            .input_output(&source, dir.join(format!("{name}.o")))
            .output()
            .expect("run clang")
            .status
            .success()
    };
    let tagged = clang("def-tagged", "int g[4] = {1}; int *p = &g[2];\n", &["-fsanitize=memtag-globals"]);
    skip_unless!(tagged, "skipping: clang cannot build memtag-globals objects");
    let plain = "extern int g[4] __attribute__((visibility(\"hidden\"))); int use(int i) { return g[i]; }\n";
    assert!(clang("use-plain", plain, &[]));
    for driver in ["ld.lld", "ld.bfd"] {
        bald_ok(dir, driver, &["-r", "def-tagged.o", "use-plain.o", "-o", "partial.o"]);
        let sections = readelf(&["-SW"], &dir.join("partial.o"));
        assert!(!sections.contains(".memtag.globals.static"), "{driver}:\n{sections}");
        bald_ok(dir, "ld.lld", &["-shared", "-z", "memtag-mode=sync", "partial.o", "-o", "partial.so"]);
        assert_eq!(memtag_globals(&dir.join("partial.so")), [], "{driver}");
    }
}

/// With tagged globals bionic reads the word at every R_AARCH64_RELATIVE place
/// as the offset to derive the pointer's tag from. bald left the addresses of
/// functions and untagged data there, so the loader read tags from unmapped
/// memory and crashed. Only an out-of-bounds pointer to a tagged global has an
/// offset to store; `--apply-dynamic-relocs` asks for what cannot work.
#[test]
fn memtag_images_keep_addresses_out_of_relative_places() {
    skip_unless!(tools_available(&["clang", "readelf", "llvm-readelf"]));
    let dir = tempfile::tempdir().expect("temp dir");
    let dir = dir.path();
    let source = write(
        dir,
        "g.c",
        "__attribute__((visibility(\"hidden\"))) int g[4] = {1};\n\
         __attribute__((visibility(\"hidden\"), no_sanitize(\"memtag\"))) int plain[4] = {2};\n\
         __attribute__((visibility(\"hidden\"))) int hidden(void) { return 7; }\n\
         int (*function)(void) = hidden; int *data = &plain[1]; int *inside = &g[1]; int *end = &g[4];\n\
         __attribute__((constructor)) static void start(void) { ++*data; }\n\
         int *address(int i) { return i ? plain : g; } void *code(void) { return (void *)hidden; }\n",
    );
    let compiled = Command::new("clang")
        .args(["--target=aarch64-linux-android34", "-march=armv8.5a+memtag", "-fPIC", "-O2", "-c"])
        .arg("-fsanitize=memtag-globals")
        .input_output(&source, dir.join("g.o"))
        .output()
        .expect("run clang");
    skip_unless!(compiled.status.success(), "skipping: clang cannot build memtag-globals objects");
    let image = dir.join("g.so");
    for flags in [&[][..], &["--no-relax"], &["--no-apply-dynamic-relocs"], &["--pack-dyn-relocs=relr"]] {
        let link = [&["-shared", "-z", "memtag-mode=sync", "g.o", "-o", "g.so"][..], flags].concat();
        bald_ok(dir, "ld.lld", &link);
        let relocations = readelf(&["-rW"], &image);
        let places: Vec<u64> = relocations
            .lines()
            .filter(|line| line.contains("R_AARCH64_RELATIVE"))
            .map(|line| u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap())
            .collect();
        assert!(!places.is_empty(), "{flags:?}:\n{relocations}");
        let offsets: Vec<i64> = places
            .iter()
            .map(|&place| i64::from_le_bytes(read_at_va(&image, place, 8).try_into().unwrap()))
            .filter(|&offset| offset != 0)
            .collect();
        assert_eq!(offsets, [-16], "{flags:?}: only `end` lies outside its global\n{relocations}");
    }
    let refused = Command::new(bald_test_support_base::bald_as(dir, "ld.lld"))
        .current_dir(dir)
        .args(["--no-fork", "-shared", "-z", "memtag-mode=sync", "--apply-dynamic-relocs", "g.o", "-o", "no.so"])
        .output()
        .expect("run bald");
    assert!(!refused.status.success());
    let stderr = String::from_utf8_lossy(&refused.stderr);
    assert!(stderr.contains("--apply-dynamic-relocs cannot be used with MTE globals"), "{stderr}");
}
