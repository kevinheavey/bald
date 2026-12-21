#![cfg(target_os = "linux")]
use crate::support::{run_ok, write};
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::scratch_dir;
use std::path::Path;
use std::process::Command;

/// The 64-bit little-endian words of `section` in `image`.
fn section_words(image: &Path, section: &str) -> Vec<u64> {
    let headers = run_ok(Command::new("readelf").arg("-SW").arg(image), "readelf -S");
    let Some(line) = headers.lines().find(|line| line.split_whitespace().any(|field| field == section)) else {
        return Vec::new();
    };
    let fields: Vec<&str> = line.split(']').nth(1).unwrap().split_whitespace().collect();
    let offset = usize::from_str_radix(fields[3], 16).unwrap();
    let size = usize::from_str_radix(fields[4], 16).unwrap();
    let bytes = std::fs::read(image).unwrap();
    bytes[offset..offset + size].chunks(8).map(|word| u64::from_le_bytes(word.try_into().unwrap())).collect()
}

fn symbol_address(image: &Path, name: &str) -> u64 {
    let symbols = run_ok(Command::new("nm").arg(image), "nm");
    let line = symbols
        .lines()
        .find(|line| line.ends_with(&format!(" {name}")))
        .unwrap_or_else(|| panic!("{name} missing:\n{symbols}"));
    u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
}

/// Linux's `scripts/module.lds` (the script every `.ko` is partially linked
/// with: `ld -r -T scripts/module.lds`) gathers `__patchable_function_entries :
/// { *(__patchable_function_entries) }`. With `-fpatchable-function-entry`, GCC
/// emits one such `SHF_LINK_ORDER` section per function, and the one of an
/// inline/template function is a member of that function's COMDAT group. GNU ld
/// 2.44's `-r` keeps group members out of script statements: the ordinary
/// functions' records go to a plain `__patchable_function_entries` (`sh_link`
/// `.text`), and each COMDAT copy keeps its own record inside its group. When a
/// later final link selects another object's copy of that inline function, it
/// discards the whole group, and with it the patch records of the ordinary,
/// non-COMDAT functions `fa` and `fb`.
#[test]
fn gnu_partial_script_keeps_group_patch_records_apart_from_ordinary_ones() {
    bald_test_support_host_tools::skip_unless!(
        available("g++") && available("readelf") && available("nm"),
        "skipping: needs g++, readelf and nm"
    );
    let dir = &scratch_dir();
    let shared = "inline int inl(int x) { return x * 3; }\ntemplate <class T> T tw(T x) { return x + 1; }\n";
    let sources = [
        ("p1.cc", format!("{shared}int fa(int x) {{ return inl(x) + tw(x); }}\n")),
        ("p2.cc", format!("{shared}int fb(int x) {{ return inl(x) + tw(x); }}\n")),
        (
            "p3.cc",
            "inline int inl(int x) { return x * 3; }\nint fc(int x) { return inl(x); }\n\
             int fa(int); int fb(int);\nint main() { return fa(1) + fb(2) + fc(3); }\n"
                .to_owned(),
        ),
    ];
    let mut objects = Vec::new();
    for (name, text) in &sources {
        let source = write(dir, name, text);
        let object = source.with_extension("o");
        run_ok(
            Command::new("g++")
                .args(["-O1", "-fno-inline", "-fpatchable-function-entry=2", "-c", "-o"])
                .arg(&object)
                .arg(&source),
            "g++",
        );
        objects.push(object);
    }
    let script = write(
        dir,
        "module.lds",
        "SECTIONS {\n\
         \t/DISCARD/ : { *(.discard) *(.discard.*) }\n\
         \t__patchable_function_entries : { *(__patchable_function_entries) }\n\
         \t.text : { *(.text .text.[0-9a-zA-Z_]*) }\n\
         }\n",
    );
    let ld = bald_as(dir, "ld");
    let partial = dir.join("part.o");
    run_ok(
        Command::new(&ld).arg("-r").arg("-T").arg(&script).arg(&objects[0]).arg(&objects[1]).arg("-o").arg(&partial),
        "bald -r",
    );
    // p3.o comes first, so its copy of the inline function wins the COMDAT.
    let image = dir.join("prog");
    run_ok(Command::new(&ld).args(["-e", "main", "-o"]).arg(&image).arg(&objects[2]).arg(&partial), "bald link");

    let records = section_words(&image, "__patchable_function_entries");
    for function in ["_Z2fai", "_Z2fbi", "_Z2fci", "main"] {
        let address = symbol_address(&image, function);
        assert!(
            // The record follows an `endbr64` when CET is on by default.
            records.iter().any(|&record| (address..=address + 4).contains(&record)),
            "{function} at {address:#x} lost its __patchable_function_entries record \
             (GNU ld 2.44's -r output keeps it); records: {records:x?}"
        );
    }
}

/// The same local name occurs in every file, with a distinct value after
/// placement. Keep the records in file order even for a table large enough
/// to distribute among workers. A second table names an empty section.
#[cfg(target_arch = "x86_64")]
#[test]
fn retained_records_preserve_file_order_and_empty_targets() {
    bald_test_support_host_tools::skip_unless!(
        available("cc") && available("readelf"),
        "skipping: needs cc and readelf"
    );
    let dir = &scratch_dir();
    let source = write(
        dir,
        "input.s",
        ".text\nlocal: ret\n.data\n.rept 1024\n.quad local\n.endr\n\
         .section .empty,\"a\"\nanchor:\n.section .refs,\"a\"\n.quad anchor\n",
    );
    let object = dir.join("input.o");
    run_ok(Command::new("cc").arg("-c").arg(&source).arg("-o").arg(&object), "assemble");
    let ld = bald_as(dir, "ld");
    let link = |threads: &str| {
        let out = dir.join(threads);
        run_ok(
            Command::new(&ld)
                .args(["--emit-relocs", threads, "-e", "0"])
                .args(std::iter::repeat_n(&object, 24))
                .arg("-o")
                .arg(&out),
            "retain relocation records",
        );
        out
    };
    let serial = link("--threads=1");
    let parallel = link("--threads=4");
    assert!(std::fs::read(&serial).unwrap() == std::fs::read(&parallel).unwrap());
    let data = section_words(&parallel, ".rela.data");
    assert_eq!(data.len(), 24 * 1024 * 3);
    for (i, record) in data.as_chunks::<3>().0.iter().enumerate() {
        assert_eq!(record[0], data[0] + 8 * i as u64);
        assert_eq!(record[2], (i / 1024) as u64);
    }
    assert_eq!(section_words(&parallel, ".rela.refs").len(), 24 * 3);
    let headers = run_ok(Command::new("readelf").arg("-SW").arg(&parallel), "readelf -S");
    assert!(headers.split_whitespace().any(|field| field == ".empty"));
}
