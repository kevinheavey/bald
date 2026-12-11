use std::fs;
use std::process::Command;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff_types::IMAGE_SCN_CNT_UNINITIALIZED_DATA;
use bald_test_support_base::bald_as;
use bald_test_support_pe::pe::{P, pe_has_section, pe_section, pe_section_bytes, run, run_err};

use super::coff::{
    ADDR32NB, ADDR64, CODE, COMDAT, DATA, READ_ONLY, Section, Symbol, X64, console, entry, link_image, write,
};
use super::image::{optional_header, section_header};
use super::inputs::reference;

fn section_reference(t: &P, name: &str, kind: u16, width: usize, flags: u32) -> std::path::PathBuf {
    write(
        t,
        "root.obj",
        X64,
        &[
            Section::new(".text", b"\xc3", CODE),
            Section::new(".data", &vec![0; width], DATA).with_relocations(&[(0, 1, kind)]),
        ],
        &[Symbol::external("entry", 1, 0), Symbol::undefined_section(name, flags)],
    )
}

fn image_base(image: &[u8]) -> u64 {
    Le::get_at::<u64>(image, optional_header(image) + 24)
}

#[test]
fn undef_section() {
    let t = P::new();
    let root = section_reference(&t, ".mysect", ADDR32NB, 4, READ_ONLY);
    let section = write(&t, "section.obj", X64, &[Section::new(".mysect", &[1, 2, 3], READ_ONLY)], &[]);
    let output = link_image(&t, "section.exe", &[], &[&root, &section]);
    let (rva, data) = pe_section(&output, b".mysect");
    assert_eq!(data, [1, 2, 3]);
    assert_eq!(u64::from(Le::get_at::<u32>(&pe_section_bytes(&output, b".data"), 0)), rva);
}

#[test]
fn sect_symbol() {
    let t = P::new();
    let root = section_reference(&t, ".mysect$2222", ADDR64, 8, DATA);
    let section = write(&t, "group.obj", X64, &[Section::new(".mysect$1", b"hello, world", DATA)], &[]);
    let output = link_image(&t, "merged.exe", &["/merge:.mysect=.data"], &[&root, &section]);
    let (rva, data) = pe_section(&output, b".data");
    assert_eq!(Le::get_at::<u64>(&data, 0), image_base(&fs::read(&output).unwrap()) + rva + 8);
    assert_eq!(&data[8..], b"hello, world");
    assert!(!pe_has_section(&output, b".mysect"));
}

#[test]
fn undef_reloc_section() {
    let t = P::new();
    let root = section_reference(&t, ".reloc", ADDR64, 8, 0x4200_0040);
    let error = run_err(console(&t, "bad.exe").arg(root));
    assert!(error.contains(".reloc"), "{error}");
}

#[test]
fn relocate_undefined_section_symbol() {
    let t = P::new();
    let names: Vec<_> = (0..25).map(|i| format!(".ref{i:02}")).collect();
    let targets: Vec<_> = names
        .iter()
        .enumerate()
        .map(|(i, name)| {
            write(
                &t,
                &format!("target{i}.obj"),
                X64,
                &[Section::new(name, &[i as u8 + 1], READ_ONLY | COMDAT)],
                &[Symbol::definition(name, 1, 1, 2, 0), Symbol::external(name, 1, 0)],
            )
        })
        .collect();
    let relocs: Vec<_> = (0..25).map(|i| (4 * i, 3 + i, ADDR32NB)).collect();
    let mut symbols = vec![Symbol::definition(".caller", 1, 100, 2, 0), Symbol::external("caller", 1, 0)];
    symbols.extend(names.iter().map(|name| Symbol::undefined_section(name, READ_ONLY)));
    let caller = write(
        &t,
        "caller.obj",
        X64,
        &[Section::new(".caller", &[0; 100], DATA | COMDAT).with_relocations(&relocs)],
        &symbols,
    );
    let root = reference(&t, "caller");
    let mut inputs = vec![root.as_path(), caller.as_path()];
    inputs.extend(targets.iter().map(|path| path.as_path()));
    // RAD keeps the referenced sections. A section-class reference keeps
    // nothing live in link.exe or lld-link: /OPT:REF collects the COMDATs,
    // after which link.exe leaves the references dangling and lld-link
    // rejects them. Bald gives a reference into an empty output section the
    // first section's address, as for any zero-sized contribution there.
    let output = link_image(&t, "relocate.exe", &["/opt:ref"], &inputs);
    let image = fs::read(&output).unwrap();
    let headers = optional_header(&image) + usize::from(Le::get_at::<u16>(&image, optional_header(&image) - 4));
    let first = Le::get_at::<u32>(&image, headers + 12);
    let data = pe_section_bytes(&output, b".caller");
    for (i, name) in names.iter().enumerate() {
        assert!(!pe_has_section(&output, name.as_bytes()), "{name}");
        assert_eq!(Le::get_at::<u32>(&data, 4 * i), first, "{name}");
    }
}

#[test]
fn common_block() {
    let t = P::new();
    let a = write(
        &t,
        "a.obj",
        X64,
        &[
            Section::new(".data", &[0; 6], DATA).with_relocations(&[(0, 0, 2)]),
            Section::new(".bss", &[0], (DATA & !0x40) | IMAGE_SCN_CNT_UNINITIALIZED_DATA),
        ],
        &[Symbol::external("A", 0, 3)],
    );
    let b = write(
        &t,
        "b.obj",
        X64,
        &[Section::new(".data", &[0; 9], DATA).with_relocations(&[(0, 0, ADDR64)])],
        &[Symbol::external("B", 0, 6)],
    );
    let output =
        link_image(&t, "common.exe", &["/fixed", "/largeaddressaware:no", "/merge:.bss=.comm"], &[&a, &b, &entry(&t)]);
    let image = fs::read(&output).unwrap();
    let header = section_header(&image, b".comm");
    let base = image_base(&image) + u64::from(Le::get_at::<u32>(header, 12));
    let size = u64::from(Le::get_at::<u32>(header, 8));
    let data = pe_section_bytes(&output, b".data");
    let a = u64::from(Le::get_at::<u32>(&data, 0)) - base;
    let b = Le::get_at::<u64>(&data, 6) - base;
    // RAD sorts common symbols by size. The relocations must address aligned, disjoint storage.
    assert!(a > 0 && a.is_multiple_of(4) && a + 3 <= size);
    assert!(b > 0 && b.is_multiple_of(8) && b + 6 <= size);
    assert!(a + 3 <= b || b + 6 <= a);
    assert!(size <= 19);
    assert!(data[4..6].iter().chain(&data[14..]).all(|&byte| byte == 0));
}

#[test]
fn function_pad_min() {
    let t = P::new();
    let aligned_code = (CODE & !0x00f0_0000) | 0x0030_0000;
    let object = write(
        &t,
        "padding.obj",
        X64,
        &[
            Section::new(".text", b"\xc3", aligned_code),
            Section::new(".text", b"\xc3", aligned_code),
            Section::new(".text", b"\xc3", CODE),
        ],
        &[
            Symbol::external("entry", 1, 0).function(),
            Symbol::external("B", 2, 0).function(),
            Symbol::external("C", 3, 0).function(),
        ],
    );
    let image = link_image(&t, "pad.exe", &["/functionpadmin:1", "/incremental:no"], &[&object]);
    // RAD pads unmarked objects. Bald's lld-link mode requires the hot-patch marker.
    assert_eq!(pe_section_bytes(&image, b".text"), [0xc3, 0xcc, 0xcc, 0xcc, 0xc3, 0xc3]);

    let native = bald_as(t.dir.path(), "bald-pe");
    run(Command::new(native)
        .current_dir(t.dir.path())
        .env("BALD_CACHE", "0")
        .env_remove("LIB")
        .args([
            "--no-fork",
            "/entry:entry",
            "/subsystem:console",
            "/out:native.exe",
            "/functionpadmin:1",
            "/incremental:no",
        ])
        .arg(object));
    assert_eq!(
        pe_section_bytes(&t.path("native.exe"), b".text"),
        [0xcc, 0xcc, 0xcc, 0xcc, 0xc3, 0xcc, 0xcc, 0xcc, 0xc3, 0xcc, 0xc3]
    );
}

#[test]
fn asan_discarded_associative_metadata() {
    let t = P::new();
    let first = write(
        &t,
        "first.obj",
        X64,
        &[
            Section::new(".owner", b"OWNER_A", READ_ONLY | COMDAT),
            Section::new(".names", b"FIRST.c\0", READ_ONLY | COMDAT),
        ],
        &[
            Symbol::definition(".owner", 1, 7, 2, 0),
            Symbol::external("shared", 1, 0),
            Symbol::definition(".names", 2, 8, 5, 1),
        ],
    );
    let mut pointers = [0; 24];
    for (at, value) in [(0, 5), (8, 7), (12, 9), (16, 2), (20, 11)] {
        pointers[at] = value;
    }
    let second = write(
        &t,
        "second.obj",
        X64,
        &[
            Section::new(".owner", b"OWNER_B", READ_ONLY | COMDAT),
            Section::new(".names", b"SECOND.c\0", READ_ONLY | COMDAT),
            Section::new(".data", &pointers, DATA).with_relocations(&[
                (0, 5, ADDR64),
                (8, 5, ADDR32NB),
                (12, 5, 11),
                (16, 5, 10),
                (20, 5, 4),
            ]),
        ],
        &[
            Symbol::definition(".owner", 1, 7, 2, 0),
            Symbol::external("shared", 1, 0),
            Symbol::definition(".names", 2, 9, 5, 1),
            Symbol::local("filename", 2, 3),
            Symbol::external("pointers", 3, 0),
        ],
    );
    let root = entry(&t);
    for gc in ["/opt:ref,noicf", "/opt:noref,noicf"] {
        // RAD writes a tombstone for the discarded local target. Bald diagnoses it.
        let error = run_err(
            console(&t, "discarded.exe")
                .args([gc, "/include:shared", "/include:pointers"])
                .args([&first, &second, &root]),
        );
        assert!(error.contains("relocation against local symbol `filename` in a discarded section"), "{error}");
        let output =
            link_image(&t, "selected.exe", &[gc, "/include:shared", "/include:pointers"], &[&second, &first, &root]);
        let (name_rva, names) = pe_section(&output, b".names");
        assert_eq!(names, b"SECOND.c\0");
        assert_eq!(pe_section_bytes(&output, b".owner"), b"OWNER_B");
        let (data_rva, data) = pe_section(&output, b".data");
        let image = fs::read(&output).unwrap();
        let optional = optional_header(&image);
        let sections = optional + usize::from(Le::get_at::<u16>(&image, optional - 4));
        let names_header = section_header(&image, b".names");
        let number = (names_header.as_ptr() as usize - image.as_ptr() as usize - sections) / 40 + 1;
        assert_eq!(Le::get_at::<u64>(&data, 0), image_base(&image) + name_rva + 8);
        assert_eq!(u64::from(Le::get_at::<u32>(&data, 8)), name_rva + 10);
        assert_eq!(Le::get_at::<u32>(&data, 12), 12);
        assert_eq!(usize::from(Le::get_at::<u16>(&data, 16)), number + 2);
        assert_eq!(Le::get_at::<u32>(&data, 20) as i32 as i64, name_rva as i64 + 3 + 11 - data_rva as i64 - 24);
        let reloc = pe_section_bytes(&output, b".reloc");
        let page = Le::get_at::<u32>(&reloc, 0);
        let fixup = Le::get_at::<u16>(&reloc, 8);
        assert_eq!(fixup >> 12, 10);
        assert_eq!(u64::from(page) + u64::from(fixup & 0xfff), data_rva);
    }
}
