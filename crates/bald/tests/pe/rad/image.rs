use std::fs;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_pe::pe::{P, pe_data_directory, pe_section, pe_section_bytes, run, run_err};

use super::coff::{
    ADDR32NB, ADDR64, CODE, DATA, READ_ONLY, REL32, Section, Symbol, X64, archive, console, directive, entry, link,
    link_image, object, write,
};

fn read_u16(bytes: &[u8], offset: usize) -> u16 {
    u16::from_le_bytes(bytes[offset..offset + 2].try_into().unwrap())
}

pub fn optional_header(bytes: &[u8]) -> usize {
    Le::get_at::<u32>(bytes, 0x3c) as usize + 24
}

pub fn section_header<'a>(image: &'a [u8], name: &[u8]) -> &'a [u8] {
    let offset = optional_header(image);
    let table = offset + usize::from(read_u16(image, offset - 4));
    let count = usize::from(read_u16(image, offset - 18));
    image[table..table + 40 * count]
        .as_chunks::<40>()
        .0
        .iter()
        .find(|header| header[..8].split(|&byte| byte == 0).next() == Some(name))
        .unwrap_or_else(|| panic!("missing section {}", String::from_utf8_lossy(name)))
}

#[test]
fn simple_link_test() {
    let t = P::new();
    let main = write(
        &t,
        "main.obj",
        X64,
        &[
            Section::new(".text", b"\xc3", CODE),
            Section::new(".data", b"qwe", DATA),
            Section::new(".zero", &[0; 5], 0xc010_0080),
        ],
        &[Symbol::external("entry", 1, 0)],
    );
    let path = link_image(&t, "main.exe", &["/fixed", "/filealign:512", "/align:4096"], &[&main]);
    let image = fs::read(&path).unwrap();
    let optional = optional_header(&image);
    let coff = optional - 20;
    assert_eq!(read_u16(&image, coff), X64);
    assert_eq!(read_u16(&image, coff + 2), 3);
    assert_eq!(Le::get_at::<u32>(&image, coff + 12), 0);
    assert_eq!(read_u16(&image, optional), 0x20b);
    assert_eq!(read_u16(&image, optional + 68), 3);
    assert_eq!(Le::get_at::<u32>(&image, optional + 32), 4096);
    assert_eq!(Le::get_at::<u32>(&image, optional + 36), 512);
    assert_eq!(Le::get_at::<u32>(&image, optional + 108), 16);
    let table = optional + usize::from(read_u16(&image, coff + 16));
    for header in image[table..table + 120].as_chunks::<40>().0 {
        assert_eq!(Le::get_at::<u32>(header, 12) % 4096, 0);
        assert_eq!(Le::get_at::<u32>(header, 16) % 512, 0);
    }
    let (text_rva, text) = pe_section(&path, b".text");
    assert_eq!(u64::from(Le::get_at::<u32>(&image, optional + 16)), text_rva);
    assert_eq!(text, b"\xc3");
    assert_eq!(pe_section_bytes(&path, b".data"), b"qwe");
    assert!(pe_section_bytes(&path, b".zero").is_empty());
}

#[test]
fn entry_point() {
    let t = P::new();
    for (main, startup, subsystem) in [
        ("main", "mainCRTStartup", 3),
        ("wmain", "wmainCRTStartup", 3),
        ("WinMain", "WinMainCRTStartup", 2),
        ("wWinMain", "wWinMainCRTStartup", 2),
        ("DllMain", "_DllMainCRTStartup", 2),
    ] {
        let section = [Section::new(".text", b"\xc3\xc3\xc3", CODE)];
        let symbols =
            [Symbol::external(main, 1, 0), Symbol::external(startup, 1, 1), Symbol::external("custom_entry", 1, 2)];
        let input = write(&t, "startup.obj", X64, &section, &symbols);
        let lib = archive(
            &t,
            "startup.lib",
            &[("startup.obj", &object(X64, &section, &symbols), &[main, startup, "custom_entry"])],
            true,
        );
        let startup_options: &[&str] = if main == "DllMain" { &["/dll"] } else { &[] };
        let dll = main == "DllMain";
        let out = t.path("entry.exe");
        let assert_entry = |expected_subsystem, offset| {
            let image = fs::read(&out).unwrap();
            let optional = optional_header(&image);
            assert_eq!(read_u16(&image, optional - 20), X64);
            assert_eq!(read_u16(&image, optional + 68), expected_subsystem);
            assert_eq!(u64::from(Le::get_at::<u32>(&image, optional + 16)), pe_section(&out, b".text").0 + offset);
        };

        run(link(&t, "entry.exe").args(startup_options).arg(&input));
        assert_entry(subsystem, 1);
        for source in [&input, &lib] {
            let options = if dll { "/dll" } else { "/subsystem:console" };
            run(link(&t, "entry.exe").args([options, "/entry:custom_entry"]).arg(source));
            assert_entry(if dll { 2 } else { 3 }, 2);
        }
    }
    let data = write(&t, "data.obj", X64, &[Section::new(".data", b"data", DATA)], &[]);
    let bad_startup = object(
        X64,
        &[Section::new(".text", b"\xe8\0\0\0\0\xc3", CODE).with_relocations(&[(1, 1, REL32)])],
        &[Symbol::external("_DllMainCRTStartup", 1, 0), Symbol::external("missing_dependency", 0, 0)],
    );
    let bad = archive(&t, "bad.lib", &[("bad.obj", &bad_startup, &["_DllMainCRTStartup"])], true);
    let error = run_err(link(&t, "bad.exe").arg("/dll").args([&data, &bad]));
    assert!(error.contains("missing_dependency"), "{error}");
    run(link(&t, "noentry.dll").args(["/dll", "/noentry"]).args([&data, &bad]));
    let image = fs::read(t.path("noentry.dll")).unwrap();
    assert_eq!(Le::get_at::<u32>(&image, optional_header(&image) + 16), 0);
}

#[test]
fn map() {
    let t = P::new();
    let main = write(
        &t,
        "map.obj",
        X64,
        &[Section::new(".text", b"\xc3", CODE)],
        &[Symbol::external("entry", 1, 0), Symbol::local("map_local", 1, 0)],
    );
    link_image(&t, "mapped.exe", &["/map:explicit.map"], &[&main]);
    let map = fs::read_to_string(t.path("explicit.map")).unwrap();
    for fragment in [
        "Timestamp is",
        "Preferred load address is",
        "Publics by Value",
        "entry point at",
        "Static symbols",
        "map_local",
    ] {
        assert!(map.contains(fragment), "{fragment:?} missing from {map}");
    }
    link_image(&t, "default.exe", &["/map"], &[&main]);
    assert!(fs::metadata(t.path("default.map")).unwrap().len() > 0);
    run_err(console(&t, "collision.exe").arg("/map:collision.exe").arg(main));
}

#[test]
fn section_directive_read_only_grouped_section() {
    let t = P::new();
    let root = entry(&t);
    let prot = write(
        &t,
        "prot.obj",
        X64,
        &[
            Section::new("prot$a", b"A", DATA),
            Section::new("prot$mem", b"mem", DATA),
            Section::new("prot$z", b"Z", DATA),
        ],
        &[],
    );
    let dirs = directive(&t, "protection.obj", "/SECTION:prot,R");
    let path = link_image(&t, "prot.exe", &[], &[&root, &prot, &dirs]);
    assert_eq!(pe_section_bytes(&path, b"prot"), b"AmemZ");
    let image = fs::read(path).unwrap();
    assert_eq!(Le::get_at::<u32>(section_header(&image, b"prot"), 36), 0x4000_0040);
}

#[test]
fn section_sort() {
    let t = P::new();
    // Exercise subsection ordering with ordinary data. Bald treats .idata$2
    // and .idata$5 as structured import data.
    let data = write(
        &t,
        "data.obj",
        X64,
        &[
            Section::new(".rdata", b"middle", READ_ONLY),
            Section::new(".data$z", b"five", DATA),
            Section::new(".data$a", b"three", DATA),
            Section::new(".data$bbbbb", b"four", DATA),
            Section::new(".data$", b"two", DATA),
            Section::new(".data", b"one", DATA),
        ],
        &[],
    );
    let path = link_image(&t, "ordered.exe", &[], &[&data, &entry(&t)]);
    assert_eq!(pe_section_bytes(&path, b".data"), b"onetwothreefourfive");
    assert_eq!(pe_section_bytes(&path, b".rdata"), b"middle");
}

#[test]
fn invalid_bss() {
    let t = P::new();
    let bss = write(&t, "bss.obj", X64, &[Section::new(".bss", b"Hello, World", READ_ONLY)], &[]);
    let path = link_image(&t, "initialized.exe", &[], &[&bss, &entry(&t)]);
    assert_eq!(pe_section_bytes(&path, b".bss"), b"Hello, World");
}

#[test]
fn image_base() {
    let t = P::new();
    let main = write(
        &t,
        "base.obj",
        X64,
        &[Section::new(".text", b"\x48\x8d\x0d\0\0\0\0\x48\xb8\0\0\0\0\0\0\0\0\xb8\0\0\0\0\xc3", CODE)
            .with_relocations(&[(3, 0, REL32), (9, 0, ADDR64), (18, 0, ADDR32NB)])],
        &[Symbol::external("__ImageBase", 0, 0), Symbol::external("entry", 1, 0)],
    );
    let path = link_image(&t, "base.exe", &["/base:0x2000000140000000"], &[&main]);
    let (rva, text) = pe_section(&path, b".text");
    let disp = i32::from_le_bytes(text[3..7].try_into().unwrap());
    assert_eq!(rva as i64 + 7 + i64::from(disp), 0);
    assert_eq!(u64::from_le_bytes(text[9..17].try_into().unwrap()), 0x2000_0001_4000_0000);
    assert_eq!(Le::get_at::<u32>(&text, 18), 0);
}

#[test]
fn find_merged_pdata() {
    let t = P::new();
    let pdata = [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0];
    let main = write(
        &t,
        "unwind.obj",
        X64,
        &[
            Section::new(".text", b"\xc3", CODE),
            Section::new(".xdata", &[1, 0, 0, 0], READ_ONLY),
            Section::new(".pdata", &pdata, READ_ONLY).with_relocations(&[
                (0, 0, ADDR32NB),
                (4, 0, ADDR32NB),
                (8, 1, ADDR32NB),
            ]),
        ],
        &[Symbol::external("entry", 1, 0), Symbol::local("unwind", 2, 0)],
    );
    let path = link_image(&t, "unwind.exe", &["/merge:.pdata=.rdata"], &[&main]);
    let (rva, size) = pe_data_directory(&path, 3);
    let (rdata_rva, rdata) = pe_section(&path, b".rdata");
    let offset = (u64::from(rva) - rdata_rva) as usize;
    assert_eq!(size, 12);
    let text_rva = pe_section(&path, b".text").0 as u32;
    assert_eq!(Le::get_at::<u32>(&rdata, offset), text_rva);
    assert_eq!(Le::get_at::<u32>(&rdata, offset + 4), text_rva + 1);
}

#[test]
fn guard_cf_pulls_load_config() {
    let t = P::new();
    let mut config = [0; 64];
    config[..4].copy_from_slice(&64u32.to_le_bytes());
    let member =
        object(X64, &[Section::new(".rdata", &config, READ_ONLY)], &[Symbol::external("_load_config_used", 1, 0)]);
    let library = archive(&t, "loadcfg.lib", &[("loadcfg.obj", &member, &["_load_config_used"])], true);
    let path = link_image(&t, "guarded.exe", &["/guard:cf"], &[&entry(&t), &library]);
    let (rva, size) = pe_data_directory(&path, 10);
    assert_ne!(rva, 0);
    assert_eq!(size, 64);
}

#[test]
fn pdb_header_matches_file_size() {
    let t = P::new();
    link_image(&t, "pages.exe", &["/debug:full", "/pdb:pages.pdb"], &[&entry(&t)]);
    assert_msf_extent(&fs::read(t.path("pages.pdb")).unwrap());
}

#[test]
fn stripped_pdb_header_matches_file_size() {
    let t = P::new();
    link_image(&t, "pages.exe", &["/debug:full", "/pdb:pages.pdb", "/pdbstripped:pages.stripped.pdb"], &[&entry(&t)]);
    assert_msf_extent(&fs::read(t.path("pages.stripped.pdb")).unwrap());
}

fn assert_msf_extent(bytes: &[u8]) {
    assert!(bytes.starts_with(b"Microsoft C/C++ MSF 7.00"));
    let page_size = Le::get_at::<u32>(bytes, 32) as u64;
    let page_count = Le::get_at::<u32>(bytes, 40) as u64;
    assert_eq!(page_size * page_count, bytes.len() as u64);
}

#[test]
fn sect_align() {
    let t = P::new();
    let placements: &[(usize, usize, &[u8])] = &[
        (1, 0, b"q"),
        (16, 16, b"abc"),
        (1, 19, b"wr"),
        (2, 22, b"e"),
        (4, 24, b"ttttt"),
        (8, 32, b"g"),
        (16, 48, b"o"),
        (32, 64, b"p"),
        (64, 128, b"f"),
        (128, 256, b"x"),
        (256, 512, b"c"),
        (512, 1024, b"v"),
        (1024, 2048, b"b"),
        (2048, 4096, b"n"),
        (4096, 8192, b"m"),
        (8192, 16384, b"z"),
    ];
    let sections: Vec<_> = placements
        .iter()
        .map(|&(align, _, data)| Section::new(".a", data, (DATA & !0x00f0_0000) | ((align.trailing_zeros() + 1) << 20)))
        .collect();
    let input = write(&t, "alignment.obj", X64, &sections, &[]);
    let output = link_image(&t, "alignment.exe", &["/align:8192"], &[&input, &entry(&t)]);
    let (rva, bytes) = pe_section(&output, b".a");
    assert_eq!(rva % 8192, 0);
    for &(_, offset, data) in placements {
        assert_eq!(&bytes[offset..offset + data.len()], data);
    }
}

#[test]
fn base_relocs() {
    let t = P::new();
    let root = write(
        &t,
        "root.obj",
        X64,
        &[
            Section::new(".text", b"\x48\xb8\0\0\0\0\0\0\0\0\xc3", CODE).with_relocations(&[(2, 1, ADDR64)]),
            Section::new(".data", &[0; 4], DATA).with_relocations(&[(0, 2, 2)]),
        ],
        &[Symbol::external("entry", 1, 0), Symbol::external("foo", 0, 0), Symbol::local("abs", -1, 0x1234_5678)],
    );
    let foo = write(&t, "foo.obj", X64, &[Section::new(".text", b"\xc3", CODE)], &[Symbol::external("foo", 1, 0)]);
    let path = link_image(&t, "dynamic.exe", &["/dynamicbase", "/largeaddressaware:no"], &[&root, &foo]);
    let (text_rva, _) = pe_section(&path, b".text");
    let (reloc_rva, reloc) = pe_section(&path, b".reloc");
    let (directory_rva, size) = pe_data_directory(&path, 5);
    assert_eq!(u64::from(directory_rva), reloc_rva);
    assert_eq!(size, 12);
    assert_eq!(Le::get_at::<u32>(&reloc, 0), text_rva as u32);
    assert_eq!(Le::get_at::<u32>(&reloc, 4), 12);
    assert_eq!(read_u16(&reloc, 8), (10 << 12) | 2);
    assert_eq!(read_u16(&reloc, 10), 0);
    assert_eq!(Le::get_at::<u32>(&pe_section_bytes(&path, b".data"), 0), 0x1234_5678);
    let aligned = link_image(
        &t,
        "aligned-reloc.exe",
        &["/dynamicbase", "/largeaddressaware:no", "/section:.reloc,align=16384"],
        &[&root, &foo],
    );
    assert_ne!(reloc_rva % 16384, 0);
    let (aligned_rva, aligned_reloc) = pe_section(&aligned, b".reloc");
    assert_eq!(aligned_rva % 16384, 0);
    assert_eq!(aligned_reloc, reloc);
    assert_eq!(pe_data_directory(&aligned, 5), (aligned_rva as u32, size));
    for merge in ["/merge:.reloc=.rdata", "/merge:.rdata=.reloc"] {
        let error = run_err(console(&t, "bad.exe").args(["/dynamicbase", merge]).args([&root, &foo]));
        assert!(error.contains(".reloc"), "{error}");
    }
}

#[test]
fn section_directive_align_grouped_section() {
    let t = P::new();
    let object = write(&t, "prot.obj", X64, &[Section::new("prot$mem", b"mem", DATA)], &[]);
    let main = entry(&t);
    let baseline = link_image(&t, "baseline.exe", &["/section:prot,R"], &[&main, &object]);
    assert_ne!(pe_section(&baseline, b"prot").0 % 16384, 0);
    let dirs = directive(&t, "directive.obj", "/SECTION:prot,R,ALIGN=16384");
    for path in [
        link_image(&t, "directive.exe", &[], &[&main, &object, &dirs]),
        link_image(&t, "command.exe", &["/section:prot,R", "/section:prot,align=0x4000"], &[&main, &object]),
    ] {
        let (rva, bytes) = pe_section(&path, b"prot");
        assert_eq!(bytes, b"mem");
        assert_eq!(rva % 16384, 0);
        // Windows wants each section on the page after the one before it, so
        // the alignment is the whole image's.
        assert_eq!((pe_section(&path, b".text").0, rva), (16384, 2 * 16384));
        let image = fs::read(path).unwrap();
        assert_eq!(Le::get_at::<u32>(&image, optional_header(&image) + 32), 16384);
        assert_eq!(Le::get_at::<u32>(section_header(&image, b"prot"), 36), 0x4000_0040);
    }
}

#[test]
fn entry_must_be_inside_its_input_section() {
    let t = P::new();
    let next = write(&t, "next.obj", X64, &[Section::new(".text$z", b"\xc3\xc3", CODE)], &[]);
    for value in [1, 2] {
        let invalid = write(
            &t,
            "invalid.obj",
            X64,
            &[Section::new(".text$a", b"\xc3", CODE)],
            &[Symbol::external("entry", 1, value)],
        );
        let error = run_err(console(&t, "invalid.exe").args([&invalid, &next]));
        assert!(error.contains("entry symbol `entry` is outside its defining section"), "{error}");
    }
}

#[test]
fn incremental_link_rejects_entry_past_shortened_code() {
    for replace in ["0", "1"] {
        let t = P::new();
        let object = |bytes: &[u8]| {
            write(&t, "entry.obj", X64, &[Section::new(".text", bytes, CODE)], &[Symbol::external("entry", 1, 6)])
        };
        let path = object(b"\x90\x90\x90\x90\x90\x90\xc3\x90");
        let link = || {
            let mut command = console(&t, "app.exe");
            command
                .arg("/incremental")
                .arg(&path)
                .env("BALD_CACHE", t.path("link.cache"))
                .env("BALD_INTERNAL_TEST_PE_REPLACE", replace);
            command
        };
        run(&mut link());
        let original = fs::read(t.path("app.exe")).unwrap();
        object(b"\x90\x90\x90\x90\x90\xc3");
        let error = run_err(&mut link());
        assert!(error.contains("entry symbol `entry` is outside its defining section"), "{error}");
        assert_eq!(fs::read(t.path("app.exe")).unwrap(), original);
        object(b"\x90\x90\x90\x90\x90\x90\x90\xc3");
        run(&mut link());
    }
}

#[test]
fn flag_conf() {
    let t = P::new();
    let executable = READ_ONLY | 0x2000_0000;
    let object = write(
        &t,
        "conflict.obj",
        X64,
        &[Section::new(".mysect", b"one", executable), Section::new(".mysect", b"two", DATA)],
        &[],
    );
    let path = link_image(&t, "flags.exe", &[], &[&object, &entry(&t)]);
    let image = fs::read(path).unwrap();
    let optional = optional_header(&image);
    let table = optional + usize::from(read_u16(&image, optional - 4));
    let count = usize::from(read_u16(&image, optional - 18));
    let flags: Vec<_> = image[table..table + 40 * count]
        .as_chunks::<40>()
        .0
        .iter()
        .filter(|header| &header[..8] == b".mysect\0")
        .map(|header| Le::get_at::<u32>(header, 36))
        .collect();
    assert_eq!(flags, [executable & !0x00f0_0000, DATA & !0x00f0_0000]);
}

#[test]
fn merge() {
    let t = P::new();
    let data = write(&t, "test.obj", X64, &[Section::new(".test", b"hello, world", DATA)], &[]);
    let root = entry(&t);
    for (options, name) in [
        (&["/merge:.test=.qwe"][..], b".qwe".as_slice()),
        (&["/merge:.test=.qwe", "/merge:.qwe=.data"][..], b".data".as_slice()),
        (&["/merge:.qwe=.test"][..], b".test".as_slice()),
    ] {
        let path = link_image(&t, "merged.exe", options, &[&root, &data]);
        assert_eq!(pe_section_bytes(&path, name), b"hello, world");
        assert_eq!(Le::get_at::<u32>(section_header(&fs::read(path).unwrap(), name), 36), 0xc000_0040);
    }
    for options in [&["/merge:.test=.data", "/merge:.data=.test"][..], &["/merge:.test=.reloc"][..]] {
        let error = run_err(console(&t, "bad.exe").args(options).args([&root, &data]));
        assert!(error.to_lowercase().contains("merge"), "{error}");
    }
}

#[test]
fn merge_group_order() {
    let t = P::new();
    let root = entry(&t);
    let order = write(&t, "order.obj", X64, &[Section::new(".a$m", b"a", DATA), Section::new(".z$m", b"z", DATA)], &[]);
    let path = link_image(&t, "order.exe", &["/merge:.a=.z"], &[&root, &order]);
    // RAD places the source first when the suffixes are equal.
    assert_eq!(pe_section_bytes(&path, b".z"), b"za");
}

#[test]
fn determ_test() {
    let t = P::new();
    let root = entry(&t);
    let object =
        write(&t, "data.obj", X64, &[Section::new(".data", b"data", DATA)], &[Symbol::external("public_data", 1, 0)]);
    let options = ["/debug:full", "/pdb:det.pdb", "/pdbaltpath:det.pdb", "/timestamp:0"];
    let image = link_image(&t, "det.exe", &options, &[&root, &object]);
    let pdb = t.path("det.pdb");
    let baseline_image = fs::read(&image).unwrap();
    let baseline_pdb = fs::read(&pdb).unwrap();
    for workers in [2, 4] {
        run(console(&t, "det.exe").args(options).arg(format!("--threads={workers}")).args([&root, &object]));
        assert!(fs::read(&image).unwrap() == baseline_image, "PE differs with {workers} workers");
        assert!(fs::read(&pdb).unwrap() == baseline_pdb, "PDB differs with {workers} workers");
    }
}
