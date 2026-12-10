use std::fs;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_pe::pe::{P, pe_data_directory};

use super::coff::{
    ADDR32NB, ADDR64, CODE, COMDAT, DATA, READ_ONLY, REL32, Section, Symbol, X64, archive, entry, link_image, object,
    write,
};
use super::image::optional_header;

const BY_NAME: u16 = 1;
const NO_PREFIX: u16 = 2;
const UNDECORATE: u16 = 3;

fn short_import(dll: &str, symbol: &str, kind: u16, hint: u16) -> Vec<u8> {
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
    #[cfg(all(windows, target_arch = "x86_64"))]
    {
        let status = std::process::Command::new(path).current_dir(t.dir.path()).status().unwrap();
        assert_eq!(status.code(), Some(0));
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
