use bald_test_support_drivers::write_fixture;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_base::bald_executable;
use bald_test_support_pe::pe::{
    P, pe_command, pe_data_directory, pe_has_section, pe_section, pe_section_bytes, run, run_err,
};

use super::coff::{
    ADDR32NB, ADDR64, CODE, COMDAT, DATA, READ_ONLY, REL32, Section, Symbol, X64, archive, console, directive, entry,
    link, link_image, object, write,
};
use super::image::{optional_header, section_header};
use super::inputs::reference;

const BY_NAME: u16 = 1;
const NO_PREFIX: u16 = 2;
const UNDECORATE: u16 = 3;

#[test]
fn missing_import_names_the_required_library_kind() {
    // RAD #842 reports which kind of dependency supplies a missing `__imp_` symbol.
    let t = P::new();
    for (name, import) in [("__imp_missing_dependency", true), ("missing_ordinary", false)] {
        let root = reference(&t, name);
        let error = run_err(console(&t, "unresolved.exe").arg(root));
        assert!(
            error.contains(&format!("undefined symbol `{name}`")) && error.contains(">>> referenced by "),
            "{error}"
        );
        assert_eq!(error.contains("link the import library"), import, "{error}");
    }
}

#[test]
fn malformed_archive_diagnostic_names_the_input() {
    let t = P::new();
    let root = entry(&t);
    let healthy = archive(&t, "healthy.lib", &[], true);
    let bad = write_fixture(t.path("truncated.lib"), b"!<arch>\npartial archive header");
    for inputs in [[&healthy, &bad], [&bad, &healthy]] {
        let error = run_err(console(&t, "truncated.exe").arg(&root).args(inputs));
        assert!(error.contains("truncated.lib: cannot read archive"), "{error}");
        assert!(error.contains("truncated archive member header"), "{error}");
    }
}

pub(super) fn short_import(dll: &str, symbol: &str, kind: u16, hint: u16) -> Vec<u8> {
    let mut bytes = vec![0; 20];
    bytes[2..4].copy_from_slice(&0xffffu16.to_le_bytes());
    bytes[6..8].copy_from_slice(&X64.to_le_bytes());
    bytes.extend_from_slice(symbol.as_bytes());
    bytes.push(0);
    bytes.extend_from_slice(dll.as_bytes());
    bytes.push(0);
    let size = (bytes.len() - 20) as u32;
    bytes[12..16].copy_from_slice(&size.to_le_bytes());
    bytes[16..18].copy_from_slice(&hint.to_le_bytes());
    bytes[18..20].copy_from_slice(&(kind << 2).to_le_bytes());
    bytes
}

fn at_rva(image: &[u8], rva: u32) -> &[u8] {
    let coff = optional_header(image) - 20;
    let sections = u16::from_le_bytes(image[coff + 2..coff + 4].try_into().unwrap()) as usize;
    let optional_size = u16::from_le_bytes(image[coff + 16..coff + 18].try_into().unwrap()) as usize;
    let at = coff + 20 + optional_size;
    for header in image[at..at + 40 * sections].as_chunks::<40>().0 {
        let start = Le::get_at::<u32>(header, 12);
        let raw_size = Le::get_at::<u32>(header, 16);
        if let Some(offset) = rva.checked_sub(start).filter(|&offset| offset < raw_size) {
            let file_offset = Le::get_at::<u32>(header, 20) as usize;
            return &image[file_offset + offset as usize..file_offset + raw_size as usize];
        }
    }
    panic!("RVA {rva:#x} has no file-backed section");
}

fn c_string(bytes: &[u8]) -> &[u8] {
    &bytes[..bytes.iter().position(|&byte| byte == 0).unwrap()]
}

fn rel32_destination(image: &[u8], instruction: u32, displacement: u32) -> u32 {
    let addend = Le::get_at::<u32>(at_rva(image, instruction), displacement as usize) as i32;
    (instruction + displacement + 4).checked_add_signed(addend).unwrap()
}

fn named_import(kind: u16, cases: &[(&str, &str)]) {
    let t = P::new();
    for &(symbol, exported) in cases {
        let iat_symbol = format!("__imp_{symbol}");
        let member = short_import("sample.dll", symbol, kind, 17);
        let library = archive(&t, "sample.lib", &[("import.obj", &member, &[symbol, &iat_symbol])], true);
        let root = write(
            &t,
            "caller.obj",
            X64,
            &[Section::new(".text", b"\x48\x83\xec\x28\xe8\0\0\0\0\xff\x15\0\0\0\0\x48\x83\xc4\x28\xc3", CODE)
                .with_relocations(&[(5, 2, REL32), (11, 3, REL32)])],
            &[
                Symbol::external("entry", 1, 0),
                Symbol::external("__delayLoadHelper2", 1, 19),
                Symbol::external(symbol, 0, 0),
                Symbol::external(&iat_symbol, 0, 0),
            ],
        );
        for gc in ["/opt:ref", "/opt:noref"] {
            for delayed in [false, true] {
                let mut options = vec![gc, "/nodefaultlib"];
                let (directory, descriptor_size, name_field, lookup_field, iat_field) = if delayed {
                    options.push("/delayload:sample.dll");
                    (13, 32, 4, 16, 12)
                } else {
                    (1, 20, 12, 0, 16)
                };
                let path = link_image(&t, "imported.exe", &options, &[&root, &library]);
                let image = fs::read(&path).unwrap();
                let descriptor = at_rva(&image, pe_data_directory(&path, directory).0);
                assert_eq!(c_string(at_rva(&image, Le::get_at::<u32>(descriptor, name_field))), b"sample.dll");
                assert!(descriptor[descriptor_size..2 * descriptor_size].iter().all(|&byte| byte == 0));

                let lookup = at_rva(&image, Le::get_at::<u32>(descriptor, lookup_field));
                let hint_name =
                    at_rva(&image, u32::try_from(u64::from_le_bytes(lookup[..8].try_into().unwrap())).unwrap());
                assert_eq!(c_string(&hint_name[2..]), exported.as_bytes(), "{symbol}, delayed={delayed}");
                if !delayed {
                    assert_eq!(&hint_name[..2], &17u16.to_le_bytes());
                }
                assert_eq!(&lookup[8..16], &[0; 8]);

                let iat = Le::get_at::<u32>(descriptor, iat_field);
                let entry = Le::get_at::<u32>(&image, optional_header(&image) + 16);
                let thunk = rel32_destination(&image, entry, 5);
                assert_eq!(&at_rva(&image, thunk)[..2], b"\xff\x25");
                assert_eq!(rel32_destination(&image, entry, 11), iat);
                assert_eq!(rel32_destination(&image, thunk, 2), iat);
                let slots = at_rva(&image, iat);
                assert_ne!(&slots[..8], &[0; 8]);
                assert_eq!(&slots[8..16], &[0; 8]);
            }
        }
    }
}

#[test]
fn import_name_no_prefix() {
    named_import(
        NO_PREFIX,
        &[
            ("_add", "add"),
            ("_StdcallImport@8", "StdcallImport@8"),
            ("@FastcallImport@8", "FastcallImport@8"),
            ("?Method@Class@@QEAAXXZ", "Method@Class@@QEAAXXZ"),
            ("__DoublePrefix", "_DoublePrefix"),
            ("PlainImport@8", "PlainImport@8"),
        ],
    );
}

#[test]
fn import_undecorate() {
    named_import(
        UNDECORATE,
        &[
            ("?CppImport@@YAHXZ", "CppImport"),
            ("_StdcallImport@8", "StdcallImport"),
            ("@FastcallImport@8", "FastcallImport"),
            ("PlainImport", "PlainImport"),
        ],
    );
}

#[test]
fn link_large_import_object() {
    let t = P::new();
    let count = 22_000;
    let names: Vec<_> = (0..count).map(|index| format!("import_{index:05}")).collect();
    let iat_names: Vec<_> = names.iter().map(|name| format!("__imp_{name}")).collect();
    let members: Vec<_> = names.iter().map(|name| short_import("large.dll", name, BY_NAME, 0)).collect();
    let indexes: Vec<_> = names.iter().zip(&iat_names).map(|(name, iat)| [name.as_str(), iat.as_str()]).collect();
    let library_members: Vec<_> = members
        .iter()
        .zip(&indexes)
        .map(|(bytes, symbols)| ("import.obj", bytes.as_slice(), symbols.as_slice()))
        .collect();
    let library = archive(&t, "large.lib", &library_members, true);
    let mut symbols: Vec<_> = iat_names.iter().map(|name| Symbol::external(name, 0, 0)).collect();
    symbols.push(Symbol::external(names.last().unwrap(), 0, 0));
    symbols.push(Symbol::external("references", 1, 0));
    let relocations: Vec<_> = (0..=count).map(|index| ((index * 8) as u32, index as u32, ADDR64)).collect();
    let refs = write(
        &t,
        "refs.obj",
        X64,
        &[Section::new(".data", &vec![0; (count + 1) * 8], DATA).with_relocations(&relocations)],
        &symbols,
    );
    let output = link_image(
        &t,
        "large.exe",
        &["/opt:ref", "/include:references", "/debug:full"],
        &[&entry(&t), &refs, &library],
    );
    let image = fs::read(&output).unwrap();
    let descriptor = at_rva(&image, pe_data_directory(&output, 1).0);
    assert_eq!(c_string(at_rva(&image, Le::get_at::<u32>(descriptor, 12))), b"large.dll");
    let mut lookup = at_rva(&image, Le::get_at::<u32>(descriptor, 0)).as_chunks::<8>().0.iter();
    for name in names {
        let rva = u64::from_le_bytes(*lookup.next().unwrap());
        assert_eq!(c_string(&at_rva(&image, u32::try_from(rva).unwrap())[2..]), name.as_bytes());
    }
    assert_eq!(lookup.next().unwrap(), &[0; 8]);
}

#[test]
fn import_kernel32() {
    let t = P::new();
    let names = ["CreateFileA", "CloseHandle", "CompareStringW"];
    let iat_names = ["__imp_CreateFileA", "__imp_CloseHandle", "__imp_CompareStringW"];
    let bytes = names.map(|name| short_import("kernel32.dll", name, BY_NAME, 0));
    let indexes = std::array::from_fn::<_, 3, _>(|i| [names[i], iat_names[i]]);
    let members = std::array::from_fn::<_, 3, _>(|i| ("import.obj", bytes[i].as_slice(), indexes[i].as_slice()));
    let library = archive(&t, "kernel32.lib", &members, true);
    // Allocate Win64 home space, call CreateFileA with CREATE_ALWAYS, then close
    // the handle. The third import is referenced only by a discarded COMDAT.
    let create_and_close = b"\x48\x83\xec\x68\
        \xc7\x44\x24\x48\x18\0\0\0\
        \x48\xc7\x44\x24\x50\0\0\0\0\
        \xc7\x44\x24\x58\0\0\0\0\
        \x48\xc7\x44\x24\x30\0\0\0\0\
        \xc7\x44\x24\x28\x80\0\0\0\
        \xc7\x44\x24\x20\x02\0\0\0\
        \x4c\x8d\x4c\x24\x48\x45\x33\xc0\xba\0\0\0\x40\
        \x48\x8d\x0d\0\0\0\0\xff\x15\0\0\0\0\x48\x89\xc1\xff\x15\0\0\0\0\
        \x33\xc0\x48\x83\xc4\x68\xc3";
    let root = write(
        &t,
        "runtime.obj",
        X64,
        &[
            Section::new(".data", b"test\0", DATA),
            Section::new(".text", create_and_close, CODE).with_relocations(&[
                (70, 2, REL32),
                (76, 5, REL32),
                (85, 6, REL32),
            ]),
            Section::new(".text$dead", &[0; 4], CODE | COMDAT).with_relocations(&[(0, 7, ADDR32NB)]),
        ],
        &[
            Symbol::definition(".text$dead", 3, 4, 2, 0),
            Symbol::external("filename", 1, 0),
            Symbol::external("entry", 2, 0),
            Symbol::external("dead", 3, 0),
            Symbol::external(iat_names[0], 0, 0),
            Symbol::external(iat_names[1], 0, 0),
            Symbol::external(iat_names[2], 0, 0),
        ],
    );
    let path = link_image(&t, "runtime.exe", &["/fixed", "/opt:ref", "/nodefaultlib"], &[&root, &library]);
    let image = fs::read(&path).unwrap();
    let descriptor = at_rva(&image, pe_data_directory(&path, 1).0);
    let mut lookup = at_rva(&image, Le::get_at::<u32>(descriptor, 0)).as_chunks::<8>().0.iter();
    for name in ["CloseHandle", "CreateFileA"] {
        let rva = u64::from_le_bytes(*lookup.next().unwrap());
        assert_eq!(c_string(&at_rva(&image, u32::try_from(rva).unwrap())[2..]), name.as_bytes());
    }
    assert_eq!(lookup.next().unwrap(), &[0; 8]);
    if cfg!(target_arch = "x86_64")
        && let Some(mut command) = pe_command(&path)
    {
        run(command.current_dir(t.dir.path()));
        assert!(t.path("test").is_file());
    }
}

#[test]
fn lib_member_imp_and_regular_symbol_queued_once() {
    let t = P::new();
    let payload = object(
        X64,
        &[Section::new(".text", b"\xc3", CODE), Section::new(".idata", &[0; 8], READ_ONLY)],
        &[Symbol::external("foo", 1, 0).function(), Symbol::external("__imp_foo", 2, 0)],
    );
    let lib = archive(&t, "rust_style.rlib", &[("core.rcgu.o", &payload, &["foo", "__imp_foo"])], true);
    let root = write(
        &t,
        "entry.obj",
        X64,
        &[Section::new(".text", b"\x48\xc7\xc0\0\0\0\0\x48\xc7\xc0\0\0\0\0\xc3", CODE)
            .with_relocations(&[(3, 1, ADDR32NB), (10, 2, ADDR32NB)])],
        &[Symbol::external("entry", 1, 0), Symbol::external("foo", 0, 0), Symbol::external("__imp_foo", 0, 0)],
    );
    let path = link_image(&t, "picked-once.exe", &[], &[&root, &lib]);
    let image = fs::read(path).unwrap();
    let entry_rva = Le::get_at::<u32>(&image, optional_header(&image) + 16);
    let entry = at_rva(&image, entry_rva);
    let foo = Le::get_at::<u32>(entry, 3);
    let import = Le::get_at::<u32>(entry, 10);
    assert_ne!(foo, import);
    assert_eq!(at_rva(&image, foo)[0], 0xc3);
    assert_eq!(&at_rva(&image, import)[..8], &[0; 8]);
}

fn named_exports(image: &[u8], directory: &[u8]) -> std::collections::BTreeMap<Vec<u8>, u32> {
    let count = Le::get_at::<u32>(directory, 24) as usize;
    let functions = at_rva(image, Le::get_at::<u32>(directory, 28));
    let names = at_rva(image, Le::get_at::<u32>(directory, 32));
    let ordinals = at_rva(image, Le::get_at::<u32>(directory, 36));
    (0..count)
        .map(|i| {
            let name = c_string(at_rva(image, Le::get_at::<u32>(names, 4 * i))).to_vec();
            let ordinal = usize::from(Le::get_at::<u16>(ordinals, 2 * i));
            (name, Le::get_at::<u32>(functions, 4 * ordinal))
        })
        .collect()
}

#[test]
fn import_export() {
    let t = P::new();
    let names = [("foo", 0), ("ord", 1), ("ord2", 2), ("ord3", 9), ("ord4", 10)];
    let symbols: Vec<_> = names.iter().map(|&(name, offset)| Symbol::external(name, 1, offset)).collect();
    let input = write(&t, "export.obj", X64, &[Section::new(".exports", b"test\0\0\0\0\0\x09\x0a", DATA)], &symbols);
    run(link(&t, "export.dll")
        .args([
            "/dll",
            "/noentry",
            "/implib:export.lib",
            "/export:foo",
            "/export:bar=foo",
            "/export:ord,@5",
            "/export:ord2,@6,DATA",
            "/export:ord3,@7,NONAME,PRIVATE",
            "/export:ord4,@8,NONAME,DATA",
            "/export:baz=BAZ.qwe",
            "/export:baf=BAZ.#1",
        ])
        .arg(&input));
    let image = t.path("export.dll");
    let bytes = fs::read(&image).unwrap();
    let (rva, size) = pe_data_directory(&image, 0);
    let directory = at_rva(&bytes, rva);
    let exports = named_exports(&bytes, directory);
    assert_eq!(
        exports.keys().map(Vec::as_slice).collect::<Vec<_>>(),
        [b"baf".as_slice(), b"bar", b"baz", b"foo", b"ord", b"ord2"]
    );
    for (name, target) in [(b"baf", b"BAZ.#1".as_slice()), (b"baz", b"BAZ.qwe")] {
        let forward = exports[name.as_slice()];
        assert!((rva..rva + size).contains(&forward));
        assert_eq!(c_string(at_rva(&bytes, forward)), target);
    }
    let data = pe_section(&image, b".exports").0 as u32;
    assert_eq!(exports[b"foo".as_slice()], data);
    assert_eq!(exports[b"bar".as_slice()], data);
    assert_eq!(Le::get_at::<u32>(directory, 16), 5);
    assert_eq!(Le::get_at::<u32>(directory, 20), 8);
    let functions = at_rva(&bytes, Le::get_at::<u32>(directory, 28));
    for (index, offset) in [1, 2, 9, 10].into_iter().enumerate() {
        assert_eq!(Le::get_at::<u32>(functions, index * 4), data + offset);
    }
    let imported = t.path("export.lib");
    let caller = reference(&t, "__imp_bar");
    let application = link_image(&t, "import.exe", &[], &[&caller, &imported]);
    let image = fs::read(&application).unwrap();
    let descriptor = at_rva(&image, pe_data_directory(&application, 1).0);
    assert_eq!(c_string(at_rva(&image, Le::get_at::<u32>(descriptor, 12))), b"export.dll");
    let lookup = at_rva(&image, Le::get_at::<u32>(descriptor, 0));
    assert_eq!(c_string(&at_rva(&image, Le::get_at::<u64>(lookup, 0) as u32)[2..]), b"bar");

    let by_ordinal = reference(&t, "__imp_ord4");
    let app = link_image(&t, "ordinal.exe", &[], &[&by_ordinal, &imported]);
    let image = fs::read(&app).unwrap();
    let descriptor = at_rva(&image, pe_data_directory(&app, 1).0);
    let lookup = at_rva(&image, Le::get_at::<u32>(descriptor, 0));
    assert_eq!(Le::get_at::<u64>(lookup, 0), (1 << 63) | 8);
    let private = reference(&t, "__imp_ord3");
    let error = run_err(console(&t, "private.exe").args([&private, &imported]));
    assert!(error.contains("undefined symbol `__imp_ord3`"), "{error}");
}

#[test]
fn def_file_full() {
    let t = P::new();
    let input = write(
        &t,
        "module.obj",
        X64,
        &[Section::new(".text", b"\xc3", CODE), Section::new(".rdata", b"test", DATA)],
        &[Symbol::external("entry", 1, 0), Symbol::external("foo", 2, 0)],
    );
    let link = |def: &str| {
        let mut command = Command::new(bald_executable());
        command.current_dir(t.dir.path()).env("BALD_CACHE", "0").env_remove("LIB");
        command.args(["-flavor", "link", "--no-fork", "/entry:entry", "/subsystem:console"]);
        command.arg(format!("/def:{def}")).arg(&input);
        command
    };
    let valid = "; leading comment\nNAME \"def full.exe\" BASE=0x140020000\nVERSION 7.8\nHEAPSIZE 0x30000,0x4000\nSTACKSIZE 0x50000,0x6000\nEXPORTS foo @2 DATA\n";
    write_fixture(t.path("full.def"), valid);
    run(link("full.def").arg("/section:.rdata,R"));
    let output = t.path("def full.exe");
    let bytes = fs::read(&output).unwrap();
    let header = &bytes[optional_header(&bytes)..];
    assert_eq!(Le::get_at::<u64>(header, 24), 0x140020000);
    assert_eq!((Le::get_at::<u16>(header, 44), Le::get_at::<u16>(header, 46)), (7, 8));
    for (at, value) in [(72, 0x50000), (80, 0x6000), (88, 0x30000), (96, 0x4000)] {
        assert_eq!(Le::get_at::<u64>(header, at), value);
    }
    assert_eq!(Le::get_at::<u32>(section_header(&bytes, b".rdata"), 36), 0x4000_0040);
    let directory = at_rva(&bytes, pe_data_directory(&output, 0).0);
    assert_eq!(Le::get_at::<u32>(directory, 16), 2);
    assert_eq!(named_exports(&bytes, directory).len(), 1);
    assert!(named_exports(&bytes, directory).contains_key(b"foo".as_slice()));
    write_fixture(t.path("sections.def"), valid.replace("EXPORTS", "SECTIONS .rdata READ\nEXPORTS"));
    // RAD accepts SECTIONS in a definition file. Bald uses the /SECTION option.
    assert!(run_err(&mut link("sections.def")).contains("unknown directive: SECTIONS"));
    write_fixture(t.path("library.def"), "LIBRARY folded BASE=0x180020000\nEXPORTS foo DATA\n");
    run(link("library.def").args(["/dll", "/noentry"]));
    let dll = t.path("folded.dll");
    let bytes = fs::read(&dll).unwrap();
    assert_eq!(Le::get_at::<u64>(&bytes, optional_header(&bytes) + 24), 0x180020000);
    let exports = named_exports(&bytes, at_rva(&bytes, pe_data_directory(&dll, 0).0));
    assert_eq!(exports.keys().map(Vec::as_slice).collect::<Vec<_>>(), [b"foo"]);
}

fn imports_archive(t: &P, file: &str, dll: &str, names: &[&str]) -> PathBuf {
    let bytes: Vec<_> = names.iter().enumerate().map(|(i, name)| short_import(dll, name, BY_NAME, i as u16)).collect();
    let iats: Vec<_> = names.iter().map(|name| format!("__imp_{name}")).collect();
    let index: Vec<_> = names.iter().zip(&iats).map(|(&name, iat)| [name, iat.as_str()]).collect();
    let members: Vec<_> =
        bytes.iter().zip(&index).map(|(data, index)| ("import.obj", data.as_slice(), index.as_slice())).collect();
    archive(t, file, &members, true)
}

fn call_delay_slots(t: &P, names: &[&str]) -> PathBuf {
    let mut code = Vec::new();
    let mut relocations = Vec::new();
    let iats: Vec<_> = names.iter().map(|name| format!("__imp_{name}")).collect();
    let mut symbols = vec![Symbol::external("entry", 1, 0)];
    for iat in &iats {
        relocations.push((code.len() as u32 + 2, symbols.len() as u32, REL32));
        code.extend_from_slice(b"\xff\x15\0\0\0\0");
        symbols.push(Symbol::external(iat, 0, 0));
    }
    code.extend_from_slice(b"\x33\xc0\xc3");
    symbols.push(Symbol::external("__delayLoadHelper2", 1, code.len() as u32 - 3));
    write(t, "delay.obj", X64, &[Section::new(".text", &code, CODE).with_relocations(&relocations)], &symbols)
}

fn check_delay_descriptors(path: &Path, expected: &[(&[u8], &[&str])]) {
    let image = fs::read(path).unwrap();
    let table = at_rva(&image, pe_data_directory(path, 13).0);
    let entry = Le::get_at::<u32>(&image, optional_header(&image) + 16);
    let mut sites = Vec::new();
    for (dll, names) in expected {
        let descriptor = table
            .as_chunks::<32>()
            .0
            .iter()
            .take(expected.len())
            .find(|descriptor| c_string(at_rva(&image, Le::get_at::<u32>(&descriptor[..], 4))) == *dll)
            .unwrap();
        assert_eq!(Le::get_at::<u32>(descriptor, 0), 1);
        assert_ne!(Le::get_at::<u32>(descriptor, 8), 0);
        let iat = Le::get_at::<u32>(descriptor, 12);
        let lookup = at_rva(&image, Le::get_at::<u32>(descriptor, 16));
        // RAD reserves bound and unload tables. Bald leaves those optional fields empty.
        assert_eq!(&descriptor[20..], &[0; 12]);
        for (i, expected_name) in names.iter().enumerate() {
            let name_rva = u32::try_from(Le::get_at::<u64>(lookup, i * 8)).unwrap();
            assert_eq!(c_string(&at_rva(&image, name_rva)[2..]), expected_name.as_bytes());
            sites.push(iat + i as u32 * 8);
        }
        assert_eq!(Le::get_at::<u64>(lookup, names.len() * 8), 0);
    }
    assert_eq!(&table[expected.len() * 32..(expected.len() + 1) * 32], &[0; 32]);
    for (i, site) in sites.into_iter().enumerate() {
        assert_eq!(rel32_destination(&image, entry + i as u32 * 6, 2), site);
    }
}

#[test]
fn delay_import() {
    let t = P::new();
    let a = imports_archive(&t, "a.lib", "a.dll", &["return_1", "return_2"]);
    let b = imports_archive(&t, "b.lib", "b.dll", &["return_123", "return_321"]);
    let input = call_delay_slots(&t, &["return_1", "return_2", "return_123", "return_321"]);
    let output = link_image(&t, "delay.exe", &["/fixed", "/delayload:a.dll", "/delayload:b.dll"], &[&input, &a, &b]);
    check_delay_descriptors(
        &output,
        &[(b"a.dll", &["return_1", "return_2"]), (b"b.dll", &["return_123", "return_321"])],
    );
}

#[test]
fn delay_import_user32() {
    let t = P::new();
    let user = imports_archive(&t, "user32.lib", "user32.dll", &["MessageBoxA"]);
    let input = call_delay_slots(&t, &["MessageBoxA"]);
    let output = link_image(&t, "user.exe", &["/fixed", "/debug:full", "/delayload:user32.dll"], &[&input, &user]);
    check_delay_descriptors(&output, &[(b"user32.dll", &["MessageBoxA"])]);
    assert_eq!(pe_data_directory(&output, 1), (0, 0));
    assert_ne!(pe_data_directory(&output, 6).0, 0);
}

#[test]
fn defer_impl_link_to_second_search_pass() {
    let t = P::new();
    let first = imports_archive(&t, "foo.lib", "foo.dll", &["foo"]);
    let second = imports_archive(&t, "foo2.lib", "foo.dll", &["foo"]);
    let member = object(
        X64,
        &[Section::new(".text", b"\xe8\0\0\0\0\xc3", CODE).with_relocations(&[(1, 1, REL32)])],
        &[Symbol::external("func", 1, 0), Symbol::external("foo", 0, 0)],
    );
    let archive = archive(&t, "impl_ref.lib", &[("impl.obj", &member, &["func"])], true);
    let root = write(
        &t,
        "root.obj",
        X64,
        &[Section::new(".text", b"\xff\x15\0\0\0\0\xe8\0\0\0\0\xc3", CODE)
            .with_relocations(&[(2, 1, REL32), (7, 2, REL32)])],
        &[Symbol::external("entry", 1, 0), Symbol::external("__imp_foo", 0, 0), Symbol::external("func", 0, 0)],
    );
    let output = link_image(&t, "passes.exe", &[], &[&first, &second, &root, &archive]);
    let image = fs::read(&output).unwrap();
    let descriptor = at_rva(&image, pe_data_directory(&output, 1).0);
    let entry = Le::get_at::<u32>(&image, optional_header(&image) + 16);
    let helper = rel32_destination(&image, entry + 6, 1);
    let thunk = rel32_destination(&image, helper, 1);
    let iat = Le::get_at::<u32>(descriptor, 16);
    assert_eq!(rel32_destination(&image, entry, 2), iat);
    assert_eq!(rel32_destination(&image, thunk, 2), iat);
    assert_eq!(&descriptor[20..40], &[0; 20]);
}

#[test]
fn defer_duplicate_imp_link() {
    let t = P::new();
    let from_bar = short_import("bar.dll", "bar", BY_NAME, 0);
    let from_foo = short_import("foo.dll", "bar", BY_NAME, 0);
    let qwe = object(
        X64,
        &[Section::new(".text", b"\xff\x25\0\0\0\0", CODE).with_relocations(&[(2, 1, REL32)])],
        &[Symbol::external("qwe", 1, 0), Symbol::external("__imp_bar", 0, 0)],
    );
    let thunk = object(
        X64,
        &[Section::new(".text", b"\xe8\0\0\0\0\xe9\0\0\0\0", CODE).with_relocations(&[(1, 1, REL32), (6, 2, REL32)])],
        &[Symbol::external("thunk", 1, 0), Symbol::external("bar", 0, 0), Symbol::external("qwe", 0, 0)],
    );
    let bar =
        archive(&t, "bar.lib", &[("import.obj", &from_bar, &["bar", "__imp_bar"]), ("qwe.obj", &qwe, &["qwe"])], true);
    let foo = archive(
        &t,
        "foo.lib",
        &[("import.obj", &from_foo, &["bar", "__imp_bar"]), ("thunk.obj", &thunk, &["thunk"])],
        true,
    );
    let output = link_image(&t, "duplicate.exe", &["/include:thunk"], &[&bar, &foo, &entry(&t)]);
    let image = fs::read(&output).unwrap();
    let imports = at_rva(&image, pe_data_directory(&output, 1).0);
    // RAD selects foo.dll after the deferred search. Bald keeps the first library's import.
    assert_eq!(c_string(at_rva(&image, Le::get_at::<u32>(imports, 12))), b"bar.dll");
    assert_eq!(&imports[20..40], &[0; 20]);
    let ilt = at_rva(&image, Le::get_at::<u32>(imports, 0));
    let iat = at_rva(&image, Le::get_at::<u32>(imports, 16));
    assert_eq!(&iat[..16], &ilt[..16]);
    assert_eq!(c_string(&at_rva(&image, Le::get_at::<u64>(ilt, 0) as u32)[2..]), b"bar");
    assert_eq!(&ilt[8..16], &[0; 8]);
}

#[test]
fn infer_asan() {
    let t = P::new();
    let runtime = object(X64, &[Section::new(".text", b"\xc3", CODE)], &[Symbol::external("asan_runtime", 1, 0)]);
    archive(&t, "clang_rt.asan_dynamic-x86_64.lib", &[("runtime.obj", &runtime, &["asan_runtime"])], true);
    for thunk in ["dynamic", "static"] {
        let marker = format!(".{thunk}");
        let member = object(X64, &[Section::new(&marker, b"thunk", READ_ONLY)], &[]);
        archive(&t, &format!("clang_rt.asan_{thunk}_runtime_thunk-x86_64.lib"), &[("thunk.obj", &member, &[])], true);
    }
    // Stub libraries make the CRT selection test portable across hosts.
    for (crt, thunk, other) in [
        ("msvcrt", ".dynamic", ".static"),
        ("msvcrtd", ".dynamic", ".static"),
        ("libcmt", ".static", ".dynamic"),
        ("libcmtd", ".static", ".dynamic"),
    ] {
        let default = directive(&t, "infer.obj", &format!("/defaultlib:{crt} /inferasanlibs"));
        let stub = object(X64, &[Section::new(".crtstub", b"CRT", READ_ONLY)], &[Symbol::external("crt_marker", 1, 0)]);
        archive(&t, &format!("{crt}.lib"), &[("crt.obj", &stub, &["crt_marker"])], true);
        let root = reference(&t, "asan_runtime");
        let output =
            link_image(&t, "asan.exe", &["/libpath:.", "/include:crt_marker", "/opt:noref"], &[&root, &default]);
        assert_eq!(pe_section_bytes(&output, thunk.as_bytes()), b"thunk");
        assert!(!pe_has_section(&output, other.as_bytes()));
        let error = run_err(
            console(&t, "disabled.exe")
                .args(["/libpath:.", "/inferasanlibs:no", "/include:crt_marker"])
                .args([&root, &default]),
        );
        assert!(error.contains("asan_runtime"), "{error}");
    }
}

#[test]
fn infer_asan_command_line_no() {
    let t = P::new();
    let runtime = |name, section, marker| {
        let member =
            object(X64, &[Section::new(section, &[marker], READ_ONLY)], &[Symbol::external("asan_runtime", 1, 0)]);
        archive(&t, name, &[("runtime.obj", &member, &["asan_runtime"])], true)
    };
    let explicit = runtime("explicit_asan.lib", ".explic", 0x11);
    runtime("clang_rt.asan_dynamic_runtime_thunk-x86_64.lib", ".thunk", 0x22);
    archive(&t, "clang_rt.asan_dynamic-x86_64.lib", &[], true);
    let crt = archive(&t, "msvcrt.lib", &[], true);
    let root = reference(&t, "asan_runtime");

    // RAD expects a duplicate-symbol error by default. Bald resolves the reference to the inferred thunk.
    let input = directive(&t, "infer.obj", "/INFERASANLIBS");
    for (section, other, marker, flags) in [
        (b".thunk".as_slice(), b".explic".as_slice(), 0x22, &["/libpath:."][..]),
        (b".explic".as_slice(), b".thunk".as_slice(), 0x11, &["/libpath:.", "/INFERASANLIBS:NO"][..]),
    ] {
        let image = link_image(&t, "override.exe", flags, &[&root, &input, &explicit, &crt]);
        let (rva, bytes) = pe_section(&image, section);
        assert_eq!(bytes, [marker], "{flags:?}");
        assert!(!pe_has_section(&image, other), "{flags:?}");
        let target = Le::get_at::<u32>(&pe_section_bytes(&image, b".text"), 3);
        assert_eq!(u64::from(target), rva, "{flags:?}");
    }
    // RAD takes this for the bare option; lld-link, which `-flavor link` runs as, has no such option.
    let input = directive(&t, "infer.obj", "/INFERASANLIBS:YES");
    let error = run_err(console(&t, "override.exe").arg("/libpath:.").args([&root, &input, &explicit, &crt]));
    assert!(error.contains("/INFERASANLIBS:YES is not allowed in .drectve"), "{error}");
}

#[test]
fn infer_asan_respects_requested_libraries() {
    // Regression for https://github.com/EpicGames/raddebugger/pull/941
    for (crt, flavor) in [("msvcrt", "dynamic"), ("libcmt", "static")] {
        for suffix in ["", "-x86_64"] {
            let t = P::new();
            for dir in ["compiler rt", "runtime only", "thunk only", "fallback"] {
                fs::create_dir(t.path(dir)).unwrap();
            }
            let runtime_name = format!("clang_rt.asan_dynamic{suffix}.lib");
            let thunk_name = format!("clang_rt.asan_{flavor}_runtime_thunk{suffix}.lib");
            let runtime = |dir, name: &str, mark| {
                let member = object(
                    X64,
                    &[Section::new(".asanrt", &[mark], READ_ONLY)],
                    &[Symbol::external("asan_runtime", 1, 0)],
                );
                archive(&t, &format!("{dir}/{name}"), &[("runtime.obj", &member, &["asan_runtime"])], true)
            };
            let thunk = |dir, name: &str, mark| {
                let member = object(
                    X64,
                    &[Section::new(".asanth", &[mark], READ_ONLY)],
                    &[Symbol::external("asan_thunk", 1, 0)],
                );
                let registration = object(X64, &[Section::new(".asanreg", &[mark], READ_ONLY)], &[]);
                archive(
                    &t,
                    &format!("{dir}/{name}"),
                    &[("thunk.obj", &member, &["asan_thunk"]), ("register.obj", &registration, &[])],
                    true,
                )
            };
            let compiler_runtime = runtime("compiler rt", &runtime_name, 1);
            let compiler_thunk = thunk("compiler rt", &thunk_name, 1);
            let runtime_only = runtime("runtime only", &runtime_name, 1);
            let thunk_only = thunk("thunk only", &thunk_name, 1);
            runtime("fallback", &runtime_name, 2);
            let fallback_thunk = thunk("fallback", &thunk_name, 2);
            if suffix.is_empty() {
                runtime("fallback", "clang_rt.asan_dynamic-x86_64.lib", 3);
                thunk("fallback", &format!("clang_rt.asan_{flavor}_runtime_thunk-x86_64.lib"), 3);
            }
            let crt = archive(&t, &format!("{crt}.lib"), &[], true);
            let root = write(
                &t,
                "entry.obj",
                X64,
                &[
                    Section::new(".text", b"\xc3", CODE),
                    Section::new(".data", &[0; 16], DATA).with_relocations(&[(0, 1, ADDR64), (8, 2, ADDR64)]),
                ],
                &[
                    Symbol::external("entry", 1, 0),
                    Symbol::external("asan_runtime", 0, 0),
                    Symbol::external("asan_thunk", 0, 0),
                ],
            );
            let request = directive(&t, "request.obj", "/INFERASANLIBS");
            let flags = ["/libpath:fallback", "/opt:noref"];
            let check = |image: &Path, expected_runtime, expected_thunk| {
                assert_eq!(pe_section_bytes(image, b".asanrt"), [expected_runtime], "{flavor} {suffix}");
                assert_eq!(pe_section_bytes(image, b".asanth"), [expected_thunk], "{flavor} {suffix}");
                assert_eq!(pe_section_bytes(image, b".asanreg"), [expected_thunk], "{flavor} {suffix}");
            };

            for (libraries, marks) in [
                (vec![&compiler_runtime, &compiler_thunk], [1, 1]),
                (vec![&compiler_runtime], [1, 1]),
                (vec![&compiler_thunk], [1, 1]),
                (vec![&runtime_only], [1, 2]),
                (vec![&thunk_only], [2, 1]),
            ] {
                let mut inputs = vec![root.as_path(), request.as_path(), crt.as_path()];
                inputs.extend(libraries.into_iter().map(PathBuf::as_path));
                let image = link_image(&t, "inferred.exe", &flags, &inputs);
                check(&image, marks[0], marks[1]);
            }

            let directives = directive(
                &t,
                "explicit.obj",
                &format!("/DEFAULTLIB:\"compiler rt/{runtime_name}\" /DEFAULTLIB:\"compiler rt/{thunk_name}\""),
            );
            let image = link_image(&t, "directives.exe", &flags, &[&root, &request, &directives, &crt]);
            check(&image, 1, 1);

            let suppressed = directive(
                &t,
                "suppressed.obj",
                &format!(
                    "/NODEFAULTLIB:\"compiler rt/{runtime_name}\" /NODEFAULTLIB:\"compiler rt/{thunk_name}\" \
                     /DEFAULTLIB:\"compiler rt/{runtime_name}\" /DEFAULTLIB:\"compiler rt/{thunk_name}\""
                ),
            );
            let image = link_image(&t, "suppressed.exe", &flags, &[&root, &request, &suppressed, &crt]);
            let sdk_mark = if suffix.is_empty() { 3 } else { 2 };
            check(&image, sdk_mark, sdk_mark);

            let whole_compiler = format!("/wholearchive:{}", compiler_thunk.display());
            let image = link_image(
                &t,
                "whole.exe",
                &[flags[0], flags[1], &whole_compiler],
                &[&root, &request, &crt, &compiler_runtime],
            );
            check(&image, 1, 1);
            // Explicit whole-archive options must still expose real conflicts.
            let whole_fallback = format!("/wholearchive:{}", fallback_thunk.display());
            let error = run_err(console(&t, "conflict.exe").args(flags).args([whole_compiler, whole_fallback]).args([
                &root,
                &request,
                &crt,
                &compiler_runtime,
            ]));
            assert!(error.contains("duplicate symbol `asan_thunk`"), "{error}");
        }
    }
}

mod exports;

#[test]
fn guard_stack_pulls_load_config_before_imports() {
    let t = P::new();
    let mut config = [0; 64];
    config[0] = 64;
    let member = object(
        X64,
        &[
            Section::new(".rdata", &config, 0x4040_0040),
            Section::new(".gsref", &[0; 16], 0x4040_0040).with_relocations(&[(0, 1, ADDR64), (8, 2, ADDR64)]),
        ],
        &[
            Symbol::external("_load_config_used", 1, 0),
            Symbol::external("gs_dependency", 0, 0).function(),
            Symbol::external("__imp_gs_dependency", 0, 0),
        ],
    );
    let import = short_import("gs_dependency.dll", "gs_dependency", BY_NAME, 0);
    let provider = archive(
        &t,
        "loadcfg.lib",
        &[
            ("loadcfg.obj", &member, &["_load_config_used"]),
            ("import.obj", &import, &["gs_dependency", "__imp_gs_dependency"]),
        ],
        true,
    );
    let root = write(
        &t,
        "root.obj",
        X64,
        &[Section::new(".data", &[0; 8], DATA).with_relocations(&[(0, 0, ADDR64)])],
        &[Symbol::external("gs_anchor", 0, 0)],
    );
    for (gs, archived, available) in
        [(true, false, true), (true, true, true), (false, false, true), (false, true, true), (true, false, false)]
    {
        let mut sections = vec![Section::new(".data", &[0; 8], DATA)];
        let symbols = [Symbol::local("@feat.00", -1, if gs { 0x100 } else { 0 }), Symbol::external("gs_anchor", 1, 0)];
        let mut cmd = link(&t, "gs-image.dll");
        cmd.args(["/dll", "/noentry", "/machine:x64", "/opt:noref", "/opt:noicf"]);
        if archived {
            // The provider is only visible once the anchor has been extracted.
            sections.push(Section::new(".drectve", b" /DEFAULTLIB:loadcfg.lib", 0x0010_0a00));
            let gs_obj = object(X64, &sections, &symbols);
            let lib = archive(&t, "gs.lib", &[("gs.obj", &gs_obj, &["gs_anchor"])], true);
            cmd.arg("/libpath:.").arg(&root).arg(lib);
        } else {
            cmd.arg("/nodefaultlib").arg(write(&t, "gs.obj", X64, &sections, &symbols));
            if available {
                cmd.arg(&provider);
            }
        }
        run(&mut cmd);
        let dll = t.path("gs-image.dll");
        let image = fs::read(&dll).unwrap();
        let optional = optional_header(&image);
        assert_eq!(Le::get_at::<u32>(&image, optional + 16), 0);
        // Bald roots _load_config_used even without /GS. RAD requires the feature bit.
        if !available {
            assert_eq!(pe_data_directory(&dll, 10), (0, 0));
            assert_eq!(pe_data_directory(&dll, 1), (0, 0));
            continue;
        }
        let (config_rva, size) = pe_data_directory(&dll, 10);
        assert_eq!(size, 64);
        assert_eq!(&at_rva(&image, config_rva)[..64], config);
        let descriptor = at_rva(&image, pe_data_directory(&dll, 1).0);
        assert_eq!(&descriptor[20..40], &[0; 20]);
        assert_eq!(c_string(at_rva(&image, Le::get_at::<u32>(descriptor, 12))), b"gs_dependency.dll");
        let lookup = at_rva(&image, Le::get_at::<u32>(descriptor, 0));
        assert_eq!(Le::get_at::<u64>(lookup, 8), 0);
        let hint = u32::try_from(Le::get_at::<u64>(lookup, 0)).unwrap();
        assert_eq!(c_string(&at_rva(&image, hint)[2..]), b"gs_dependency");

        let refs = pe_section_bytes(&dll, b".gsref");
        let base = Le::get_at::<u64>(&image, optional + 24);
        let iat = Le::get_at::<u32>(descriptor, 16);
        assert_eq!(&at_rva(&image, iat)[..16], &lookup[..16]);
        assert_eq!(Le::get_at::<u64>(&refs, 8), base + u64::from(iat));
        let thunk = u32::try_from(Le::get_at::<u64>(&refs, 0) - base).unwrap();
        assert_eq!(&at_rva(&image, thunk)[..2], b"\xff\x25");
        assert_eq!(rel32_destination(&image, thunk, 2), iat);
    }
}
