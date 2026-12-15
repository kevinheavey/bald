//! End-to-end static REL controls. Both compilers produce negative
//! implicit addends for calls, positive addends for a C array access.
#![cfg(all(target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]
use bald_validate_elf::ReadError;
use bald_validate_elf32::validate_i386;
use object::read::elf::{FileHeader, ProgramHeader, SectionHeader};
use object::{LittleEndian as Le, elf};
use std::fs;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

fn run(command: &mut Command) {
    let result = command.output().unwrap();
    assert!(result.status.success(), "{command:?} {result:?}");
}

fn section(data: &[u8], name: &[u8]) -> usize {
    let h = elf::FileHeader32::<Le>::parse(data).unwrap();
    h.sections(Le, data).unwrap().section_by_name(Le, name).unwrap().1.sh_offset(Le) as usize
}

fn controls(inputs: &[&[u8]; 3], image: &[u8]) {
    let h = elf::FileHeader32::<Le>::parse(image).unwrap();
    let text = section(image, b".text");
    let data = section(image, b".data");
    let symtab = section(image, b".symtab");
    let tables = h.sections(Le, image).unwrap();
    let symbols = tables.section_by_name(Le, b".symtab").unwrap().1.data(Le, image).unwrap();
    let start = symbols
        .as_chunks::<16>()
        .0
        .iter()
        .position(|s| s[4..8] == h.e_entry(Le).to_le_bytes() && s[12] == 0x12)
        .unwrap();
    let header =
        |kind| 52 + 32 * h.program_headers(Le, image).unwrap().iter().position(|p| p.p_type(Le) == kind).unwrap();
    let reject = |at: usize, edit: &[u8], reason: &str| {
        let mut bad = image.to_vec();
        bad[at..at + edit.len()].copy_from_slice(edit);
        let result = validate_i386(inputs, &bad);
        assert!(matches!(&result,Err(ReadError::Malformed(msg))if msg.contains(reason)), "{reason} {result:?}");
    };
    reject(24, &(h.e_entry(Le) + 16).to_le_bytes(), "entry");
    reject(42, &56u16.to_le_bytes(), "header geometry");
    reject(header(elf::PT_GNU_STACK) + 24, &[7], "program header");
    reject(header(elf::PT_LOAD) + 20, &u32::MAX.to_le_bytes(), "segment geometry");
    reject(symtab + start * 16 + 8, &15u32.to_le_bytes(), "symbol binding");
    reject(text + 1, &(-5i32).to_le_bytes(), "REL field");
    reject(text + 5, &[0x90], "ordinary");
    reject(text + 14, &[0x13], "padding");
    for slot in 0..5 {
        let at = data + 4 * slot;
        reject(at + 3, &[image[at + 3] ^ 0x80], "REL field");
    }
    // The PLT32 call and the last PC32 edge name the same function.
    // Switch them both to another live body, then exchange the output
    // names so that both displacements agree with the forged symbol.
    let strings = tables.section_by_name(Le, b".strtab").unwrap().1.data(Le, image).unwrap();
    let word = |at: usize| u32::from_le_bytes(image[at..at + 4].try_into().unwrap());
    let row = |name: &[u8]| {
        (symtab..symtab + symbols.len())
            .step_by(16)
            .find(|&at| strings[word(at) as usize..].split(|&b| b == 0).next() == Some(name))
            .unwrap()
    };
    let compute = row(b"compute");
    let other = row(b"other");
    let delta = word(other + 4).wrapping_sub(word(compute + 4));
    let mut bad = image.to_vec();
    for at in [text + 1, data + 16] {
        bad[at..at + 4].copy_from_slice(&word(at).wrapping_add(delta).to_le_bytes());
    }
    assert!(matches!(validate_i386(inputs, &bad), Err(ReadError::Malformed(s)) if s.contains("REL field")));
    bad[compute..compute + 4].copy_from_slice(&word(other).to_le_bytes());
    bad[other..other + 4].copy_from_slice(&word(compute).to_le_bytes());
    assert!(matches!(validate_i386(inputs, &bad), Err(ReadError::Malformed(s)) if s.contains("symbol binding")));

    let source = section(inputs[0], b".text");
    let field = section(inputs[0], b".data");
    for at in [source + 1, field + 4, field + 11] {
        let mut stale = inputs[0].to_vec();
        stale[at] ^= 1;
        let result = validate_i386(&[&stale, inputs[1], inputs[2]], image);
        assert!(matches!(result,Err(ReadError::Malformed(s))if s.contains("REL field")));
    }
    let rel = section(inputs[0], b".rel.data");
    for (at, value, reason) in [
        (rel + 4, 0xff, "relocation"),
        (rel + 7, 0xff, "symbol index"),
        (rel + 8, 2, "overlapping"),
        (rel + 32, 17, "incomplete"),
    ] {
        let mut broken = inputs[0].to_vec();
        broken[at] = value;
        let result = validate_i386(&[&broken, inputs[1], inputs[2]], image);
        assert!(matches!(&result,Err(ReadError::Unsupported(s))if s.contains(reason)), "{reason} {result:?}");
    }
}

#[test]
#[ignore = "requires Clang and GCC with i386 support, ld.lld, qemu-i386 and BALD_INTERNAL_TEST_GC_LINKER"]
fn real_i386_implicit_addends() {
    let linker = fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap();
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    for (compiler, target) in [("gcc", "-m32"), ("clang", "--target=i386-linux-gnu")] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        run(Command::new(compiler)
            .current_dir(dir)
            .args([
                target,
                "-O2",
                "-ffreestanding",
                "-fcf-protection=none",
                "-fno-pic",
                "-fno-stack-protector",
                "-fno-unwind-tables",
                "-fno-asynchronous-unwind-tables",
                "-c",
            ])
            .args(["start.S", "work.c", "values.c"].map(|s| fixtures.join(s))));
        let names = ["start.o", "work.o", "values.o"];
        let data = names.map(|name| fs::read(dir.join(name)).unwrap());
        let inputs = data.each_ref().map(Vec::as_slice);
        for reference in [false, true] {
            let mut cmd = if reference { Command::new("ld.lld") } else { Command::new(&linker) };
            if !reference {
                cmd.arg0("ld.lld").args(["--no-fork", "--no-incremental"]);
            }
            run(cmd
                .current_dir(dir)
                .args(["--build-id=none", "-m", "elf_i386", "-static", "-e", "_start", "-o", "out"])
                .args(names));
            let out = dir.join("out");
            let image = fs::read(&out).unwrap();
            let report = validate_i386(&inputs, &image).unwrap();
            assert_eq!((report.sections, report.fields), (6, 11));
            assert_eq!(Command::new("qemu-i386").arg(&out).status().unwrap().code(), Some(42));
            controls(&inputs, &image);
        }
    }
}
