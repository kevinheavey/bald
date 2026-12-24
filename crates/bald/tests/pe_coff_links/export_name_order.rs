//! `GetProcAddress` searches the export name table by bytes. Names that other
//! orders would sort differently must stand where the reference linkers put
//! them, with the ordinals and import hints those give.

use crate::lld_link_fixture::{Arch, Fixture, Image, LINKERS};
use crate::support::{gnu_ld, have_mingw_tools};
use bald_test_support_base::bald_as;
use bald_test_support_lld::{Flavor, reference_lld_path};
use bald_test_support_relink_rng::Rng;
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

/// Case, `_` and digits between the cases, prefixes, lengths and
/// decorations.
const NAMES: &[&str] = &[
    "Zed",
    "apple",
    "Apple",
    "APPLE",
    "applE",
    "zed",
    "_zed",
    "_Zed",
    "__zed",
    "a",
    "A",
    "ab",
    "aB",
    "a_b",
    "aZb",
    "a0",
    "a00",
    "a1",
    "a10",
    "a2",
    "Z",
    "z",
    "z9",
    "Z9",
    "Beta",
    "beta10",
    "beta9",
    "$dollar",
    "?cxx@@YAXXZ",
    "?Cxx@@YAXXZ",
    "std@8",
    "Std@4",
    "a_name_longer_than_eight_bytes",
    "A_name_longer_than_eight_bytes",
    "a_name_longer_than_eight_byte",
];

/// The name table in order, as `name @ordinal`.
fn table(image: &Image) -> Vec<String> {
    let (rva, _) = image.directory(0);
    let (base, ordinals) = (image.u32(rva + 16), image.u32(rva + 36));
    let entries = image.export_entries();
    assert!(entries.windows(2).all(|pair| pair[0].0 < pair[1].0), "unsorted: {entries:?}");
    (0..)
        .step_by(2)
        .zip(entries)
        .map(|(at, (name, _))| {
            let ordinal = u16::from_le_bytes(image.bytes(ordinals + at, 2).try_into().unwrap());
            format!("{} @{}", String::from_utf8(name).unwrap(), base + u32::from(ordinal))
        })
        .collect()
}

/// Each import's name and hint, sorted.
fn hints(image: &Image) -> Vec<(String, u16)> {
    let mut found = Vec::new();
    let mut at = image.u32(image.directory(1).0);
    while let name @ 1.. = image.u32(at) {
        let hint = u16::from_le_bytes(image.bytes(name, 2).try_into().unwrap());
        found.push((String::from_utf8(image.string(name + 2)).unwrap(), hint));
        at += 8;
    }
    found.sort();
    found
}

/// A shuffled source of functions for the names `defined`, and one calling them.
fn objects(f: &Fixture, defined: &[&str]) -> [std::path::PathBuf; 2] {
    let mut names = defined.to_vec();
    Rng::new(7).shuffle(&mut names);
    let mut library = String::from(".text\n.globl entry\nentry: ret\n");
    let mut client = library.clone();
    for name in &names {
        write!(library, ".globl \"{name}\"\n\"{name}\": ret\n").unwrap();
        writeln!(client, "callq *\"__imp_{name}\"(%rip)").unwrap();
    }
    [f.cc("library", &library, Arch::X64), f.cc("client", &client, Arch::X64)]
}

#[test]
fn msvc_export_names_are_ordered_and_hinted_like_lld_link() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    let [library, client] = objects(&f, NAMES);
    let options: Vec<String> = NAMES.iter().map(|name| format!("/export:{name}")).collect();
    // Some ordinals are fixed, so table order and ordinal order part.
    let numbered: Vec<String> = (options.iter().enumerate())
        .map(|(index, option)| if index % 3 == 0 { format!("{option},@{}", 100 - index) } else { option.clone() })
        .collect();
    for options in [options, numbered] {
        let flags: Vec<&str> =
            ["/dll", "/implib:names.lib"].into_iter().chain(options.iter().map(String::as_str)).collect();
        let [bald, lld] = LINKERS.map(|linker| {
            let dll = f.link(linker, "names", &[&library], &flags).0;
            let exe = f.link(linker, "client", &[&client, &f.path("names.lib")], &[]).0;
            (table(&dll), dll.export_entries(), hints(&exe))
        });
        assert_eq!(bald, lld);
    }
}

#[test]
fn mingw_export_names_are_ordered_and_hinted_like_the_reference() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    if !have_mingw_tools(&[]) {
        return;
    }
    // GNU ld reads `@` in a definition as an ordinal or a stdcall suffix.
    let names: Vec<&str> = NAMES.iter().copied().filter(|name| !name.contains('@')).collect();
    let [library, client] = objects(&f, &names);
    let link = |linker: &Path, out: &str, args: &[&str]| {
        let mut command = Command::new(linker);
        command.current_dir(f.t.dir.path()).env("BALD_CACHE", "0").args(["-m", "i386pep", "-e", "entry", "-o", out]);
        let output = command.args(args).output().unwrap();
        assert!(output.status.success(), "{}: {}", linker.display(), String::from_utf8_lossy(&output.stderr));
        Image::read(&f.path(out))
    };
    let [library, client] = [&library, &client].map(|path| path.to_str().unwrap());
    for (reference, flavor) in [(gnu_ld(), "x86_64-w64-mingw32-ld"), (reference_lld_path(Flavor::LdLld), "ld.lld")] {
        let [bald, theirs] = [bald_as(f.t.dir.path(), flavor), reference].map(|linker| {
            let dll = link(&linker, "names.dll", &["--shared", "--out-implib", "names.a", library]);
            let exe = link(&linker, "client.exe", &[client, "names.a"]);
            (table(&dll), hints(&exe))
        });
        assert_eq!(bald, theirs, "{flavor}");
    }
}
