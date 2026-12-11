use std::fs;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_lld::{Flavor, reference_lld};
use serde_json::json;

use super::super::{python, run, successful, workspace};
use super::{check, clean, compile, rules};

const VERIFIER: &str = "pe_verify";
const EXPORT: usize = 0;
const IMPORT: usize = 1;
const EXCEPTION: usize = 3;
const BASERELOC: usize = 5;

const LIB: &str = r#"
__declspec(dllexport) int lib_value = 7;
__declspec(dllexport) int lib_func(int x) { return x + lib_value; }
__declspec(dllexport) int zeta(void) { return 1; }
__declspec(dllexport) int alpha(void) { return 2; }
"#;
const MAIN: &str = r#"
__declspec(dllimport) int lib_func(int);
void __stdcall ExitProcess(unsigned);
static int helper(int x) { volatile int a[64]; a[x & 63] = x; return a[(x + 1) & 63] + lib_func(x); }
int (*table[])(int) = { helper, lib_func };
const char *names[] = { "a", "b" };
void mainCRTStartup(void) { ExitProcess(table[1](helper(3)) + names[0][0]); }
"#;

struct Image<'a> {
    bytes: &'a [u8],
    optional: usize,
    sections: usize,
    count: usize,
}

impl<'a> Image<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        let header = Le::get_at::<u32>(bytes, 0x3c) as usize;
        assert_eq!(&bytes[header..header + 4], b"PE\0\0");
        let optional = header + 24;
        assert_eq!(Le::get_at::<u16>(bytes, optional), 0x20b);
        let sections = optional + Le::get_at::<u16>(bytes, header + 20) as usize;
        Self { bytes, optional, sections, count: Le::get_at::<u16>(bytes, header + 6) as usize }
    }

    fn directory(&self, index: usize) -> usize {
        self.offset(Le::get_at(self.bytes, self.optional + 112 + 8 * index))
    }

    fn offset(&self, rva: u32) -> usize {
        for index in 0..self.count {
            let at = self.sections + 40 * index;
            let start = Le::get_at::<u32>(self.bytes, at + 12);
            let end = start + Le::get_at::<u32>(self.bytes, at + 8).max(Le::get_at(self.bytes, at + 16));
            if (start..end).contains(&rva) {
                return (Le::get_at::<u32>(self.bytes, at + 20) + rva - start) as usize;
            }
        }
        panic!("RVA {rva:#x} must be inside the reference fixture");
    }
}

#[test]
#[ignore = "requires Clang, reference LLD, and managed Python"]
fn pe_verifier_checks_x64_and_arm64_outputs() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::write(root.join("kernel32.def"), "LIBRARY kernel32.dll\nEXPORTS\nExitProcess\n").unwrap();

    for (arch, machine) in [("x86_64", "x64"), ("aarch64", "arm64")] {
        let target = format!("{arch}-pc-windows-msvc");
        compile(root, &target, "lib.c", "lib.obj", LIB, true);
        compile(root, &target, "main.c", "main.obj", MAIN, true);
        let link = || {
            let mut lld = reference_lld(Flavor::LldLink);
            lld.current_dir(root).args([&format!("/machine:{machine}"), "/nodefaultlib"]);
            lld
        };
        successful(link().args(["/dll", "/noentry", "/def:kernel32.def", "/out:kernel32.dll"]));
        successful(link().args(["/dll", "/noentry", "lib.obj", "/out:lib.dll", "/implib:lib.lib"]));
        successful(link().args([
            "/subsystem:console",
            "/entry:mainCRTStartup",
            "main.obj",
            "lib.lib",
            "kernel32.lib",
            "/out:main.exe",
        ]));
        let exe = root.join("main.exe");
        let dll = root.join("lib.dll");
        clean(VERIFIER, &[&exe, &dll]);
        let data = fs::read(exe).unwrap();
        let image = Image::new(&data);

        let mut header_entry = data.clone();
        Le::put_at(&mut header_entry, image.optional + 16, 0x10u32);
        let found = rules(VERIFIER, root, &header_entry);
        assert_eq!(found.into_iter().collect::<Vec<_>>(), ["entry"], "{machine}");

        let mut missing_section = data.clone();
        let relocations = image.directory(BASERELOC);
        Le::put_at(&mut missing_section, relocations, 0x7fff000u32);
        let found = rules(VERIFIER, root, &missing_section);
        assert_eq!(found.into_iter().collect::<Vec<_>>(), ["base-reloc-target"], "{machine}");

        let mut outside_code = data.clone();
        Le::put_at(&mut outside_code, image.directory(EXCEPTION), 0x10u32);
        assert!(rules(VERIFIER, root, &outside_code).contains("pdata-range"), "{machine}");

        if machine == "x64" {
            let mut gap = data.clone();
            let va = Le::get_at::<u32>(&data, image.sections + 12);
            Le::put_at(&mut gap, image.sections + 12, va + 0x1000);
            assert!(rules(VERIFIER, root, &gap).contains("section-gap"));

            let mut far_pointer = data.clone();
            let page = Le::get_at::<u32>(&data, relocations);
            let entry = Le::get_at::<u16>(&data, relocations + 8);
            far_pointer[image.offset(page + u32::from(entry & 0xfff)) + 3] ^= 0x40;
            assert!(rules(VERIFIER, root, &far_pointer).is_empty());

            let mut bad_iat = data;
            let imports = Image::new(&bad_iat).directory(IMPORT);
            Le::put_at(&mut bad_iat, imports + 16, 0x7fff000u32);
            assert!(rules(VERIFIER, root, &bad_iat).contains("import-iat"));

            let library = fs::read(dll).unwrap();
            let image = Image::new(&library);
            let exports = image.directory(EXPORT);
            let names = image.offset(Le::get_at(&library, exports + 32));
            let mut misordered = library.clone();
            let first = Le::get_at::<u32>(&library, names);
            let second = Le::get_at::<u32>(&library, names + 4);
            Le::put_at(&mut misordered, names, second);
            Le::put_at(&mut misordered, names + 4, first);
            let found = rules(VERIFIER, root, &misordered);
            assert_eq!(found.into_iter().collect::<Vec<_>>(), ["export-sorted"]);

            let mut checksum = library.clone();
            Le::put_at(&mut checksum, image.optional + 64, 0x1234u32);
            let found = rules(VERIFIER, root, &checksum);
            assert_eq!(found.into_iter().collect::<Vec<_>>(), ["checksum"]);
        }
    }

    assert_eq!(check(VERIFIER, &[&root.join("main.c")]), json!([null]));
}

#[test]
#[ignore = "requires managed Python"]
fn verifier_command_dispatches_pe_images() {
    let temp = tempfile::tempdir().unwrap();
    let image = temp.path().join("bad.exe");
    // A PE32+ header without any valid section data.
    let mut bytes = vec![0; 0x40 + 24 + 2 + 400];
    bytes[..2].copy_from_slice(b"MZ");
    Le::put_at(&mut bytes, 0x3c, 0x40u32);
    bytes[0x40..0x44].copy_from_slice(b"PE\0\0");
    Le::put_at(&mut bytes, 0x44, 0x8664u16);
    Le::put_at(&mut bytes, 0x46, 1u16);
    Le::put_at(&mut bytes, 0x54, 240u16);
    Le::put_at(&mut bytes, 0x56, 0x22u16);
    Le::put_at(&mut bytes, 0x58, 0x20bu16);
    fs::write(&image, bytes).unwrap();
    let output = run(python()
        .arg(workspace().join("scripts/verify-output.py"))
        .arg(image)
        .env_remove("BALD_VERIFY_SKIP")
        .env_remove("BALD_VERIFY_LOG")
        .env_remove("BALD_VERIFY_KEEP"));
    assert_eq!(output.status.code(), Some(1), "{output:?}");
}
