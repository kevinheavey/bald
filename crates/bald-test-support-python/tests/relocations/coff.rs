use std::ffi::OsStr;
use std::fs;
use std::os::unix::fs::symlink;
use std::path::Path;
use std::process::Command;

use super::{assert_checked, available, coff_sources::SOURCES, linker, llvm_tool, sources, stdout, verify};

const EXPORTS: [&str; 7] = ["entry", "sum_pairs", "tls_sum", "use_shared1", "use_shared2", "use_weak", "use_imports"];

fn check_coff(machine: &str, triple: &str) {
    let objdump = llvm_tool("LLVM_OBJDUMP", "llvm-objdump");
    let readobj = llvm_tool("LLVM_READOBJ", "llvm-readobj");
    let lib = llvm_tool("LLVM_LIB", "llvm-lib");
    if ![OsStr::new("clang"), &objdump, &readobj, &lib].into_iter().all(available) {
        eprintln!("skipping: COFF relocation verification: requires clang, llvm-lib, llvm-readobj and llvm-objdump");
        return;
    }
    let temporary = tempfile::tempdir().unwrap();
    let root = temporary.path();
    let lld = root.join("lld-link");
    symlink(linker(), &lld).unwrap();
    sources(root, SOURCES);
    let definition = root.join("ext.def");
    fs::write(&definition, "LIBRARY ext.dll\nEXPORTS\nimp_fn\nimp_data DATA\n").unwrap();
    let lib_path = root.join("ext.lib");
    let def = format!("/def:{}", definition.display());
    let machine_flag = format!("/machine:{machine}");
    let lib_out = format!("/out:{}", lib_path.display());
    stdout(Command::new(lib).args([def.as_str(), &machine_flag, &lib_out]));
    for level in ["-O0", "-O2"] {
        let target = format!("--target={triple}");
        let mut objects = Vec::new();
        for (name, _) in SOURCES {
            let source = root.join(name);
            let object = source.with_extension("obj");
            stdout(
                Command::new("clang")
                    .args([target.as_str(), "-c", level, "-w", "-ffunction-sections", "-fdata-sections"])
                    .arg(source)
                    .arg("-o")
                    .arg(&object),
            );
            objects.push(object);
        }
        for (name, options) in [("noref", "/opt:noref"), ("ref", "/opt:ref"), ("icf", "/opt:ref,icf")] {
            let tag = format!("{machine}{level}-{name}");
            let image = root.join(format!("{tag}.dll"));
            let map = root.join(format!("{tag}.map"));
            stdout(
                Command::new(&lld)
                    .current_dir(root)
                    .env("BALD_CACHE", "0")
                    .args(["/nologo", "/dll", "/noentry", "/demangle:no", &machine_flag, options])
                    .args(EXPORTS.map(|symbol| format!("/export:{symbol}")))
                    .arg(format!("/out:{}", image.display()))
                    .arg(format!("/lldmap:{}", map.display()))
                    .args(&objects)
                    .arg(&lib_path),
            );
            let result = verify("coff", &image, &map, &objdump, Some(&readobj));
            assert_checked(&result, &tag, 15);
            if (machine, level, name) == ("x64", "-O0", "noref") {
                reject_wrong_call(root, &image, &map, &objdump, &readobj);
            }
        }
    }
}

fn reject_wrong_call(root: &Path, image: &Path, map: &Path, objdump: &OsStr, readobj: &OsStr) {
    let disassembly = stdout(Command::new(objdump).arg("-d").arg(image));
    let call = disassembly.lines().find(|line| line.contains("\tcall") && line.contains("e8")).unwrap();
    let address = u64::from_str_radix(call.split(':').next().unwrap().trim(), 16).unwrap();
    let headers = stdout(Command::new(objdump).arg("-h").arg(image));
    let text = headers.lines().find(|line| line.contains(" .text ")).unwrap();
    let text_address = u64::from_str_radix(text.split_whitespace().nth(3).unwrap(), 16).unwrap();
    let mut data = fs::read(image).unwrap();
    let pe = u32::from_le_bytes(data[0x3c..0x40].try_into().unwrap()) as usize;
    let count = u16::from_le_bytes(data[pe + 6..pe + 8].try_into().unwrap()) as usize;
    let optional_size = u16::from_le_bytes(data[pe + 20..pe + 22].try_into().unwrap()) as usize;
    let sections = pe + 24 + optional_size;
    let text = (0..count).map(|i| sections + 40 * i).find(|&at| &data[at..at + 5] == b".text").unwrap();
    let raw = u32::from_le_bytes(data[text + 20..text + 24].try_into().unwrap()) as u64;
    let at = usize::try_from(raw + address - text_address + 1).unwrap();
    data[at] = data[at].wrapping_add(1);
    let changed = root.join("wrong-call.dll");
    fs::write(&changed, data).unwrap();
    let result = verify("coff", &changed, map, objdump, Some(readobj));
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(!result.status.success() && stdout.contains("REL32 WRONG"), "{stdout}");
}

#[test]
#[ignore = "requires Bald, Clang, LLVM binutils, and managed Python"]
fn x64_relocations_match() {
    check_coff("x64", "x86_64-pc-windows-msvc");
}

#[test]
#[ignore = "requires Bald, Clang, LLVM binutils, and managed Python"]
fn arm64_relocations_match() {
    check_coff("arm64", "aarch64-pc-windows-msvc");
}
