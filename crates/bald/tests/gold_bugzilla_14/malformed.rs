//! Corrupt or missing inputs: Bald must reject them with a diagnostic, never
//! crash or read out of bounds.

use super::*;

fn put16(bytes: &mut [u8], at: usize, value: u16) {
    bytes[at..at + 2].copy_from_slice(&value.to_le_bytes());
}

fn put32(bytes: &mut [u8], at: usize, value: u32) {
    bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

fn put64(bytes: &mut [u8], at: usize, value: u64) {
    bytes[at..at + 8].copy_from_slice(&value.to_le_bytes());
}

fn get32(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}

fn get64(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())
}

/// Offset of the section header of the first section of type `sh_type` in
/// the ELF64 little-endian object `bytes`.
fn shdr_of_type(bytes: &[u8], sh_type: u32) -> usize {
    let shoff = get64(bytes, 0x28) as usize;
    let shnum = u16::from_le_bytes([bytes[0x3c], bytes[0x3d]]) as usize;
    (0..shnum).map(|i| shoff + i * 64).find(|&at| get32(bytes, at + 4) == sh_type).expect("section type present")
}

/// Gold PR 23765: a 64-byte ELF header whose `e_shoff` points far outside
/// the file made gold read out of bounds while mapping the section headers.
/// The link must fail with a clean diagnostic.
#[test]
fn pr_23765_huge_e_shoff_is_rejected_cleanly() {
    let Some(f) = Fixture::new(&[]) else { return };
    // The reporter's file: ELF64 LSB ET_REL x86-64 with e_version 0 and
    // e_shoff 0xbada55c0de0ff5e7, everything else zero.
    let mut header = vec![0u8; 64];
    header[..8].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0]);
    put16(&mut header, 0x10, 1);
    put16(&mut header, 0x12, 62);
    put64(&mut header, 0x28, 0xbada_55c0_de0f_f5e7);
    std::fs::write(f.path("testcase.o"), &header).unwrap();
    rejected(&f.gold(&["testcase.o", "-o", "out"]), "reporter's header");

    // The same with a valid e_version and plausible header sizes, so the
    // bad e_shoff is the only thing wrong.
    put32(&mut header, 0x14, 1);
    put16(&mut header, 0x34, 64);
    put16(&mut header, 0x3a, 64);
    put16(&mut header, 0x3c, 3);
    std::fs::write(f.path("testcase2.o"), &header).unwrap();
    rejected(&f.gold(&["testcase2.o", "-o", "out"]), "header with only e_shoff wrong");
}

/// Gold PR 24451: fuzzed objects (bad header sizes, section ranges past the
/// end of the file, absurd alignments, symbol tables with entry size 0 or a
/// huge size, relocations outside their section) crashed gold with invalid
/// reads and writes. Each must be rejected with a diagnostic.
#[test]
fn pr_24451_fuzzed_objects_are_rejected_cleanly() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.asm("good", ".text\n.globl _start\n_start:\n  call helper\n  ret\nhelper:\n  ret\n.data\nvar: .quad helper\n");
    let good = std::fs::read(f.path("good.o")).unwrap();
    const SHT_PROGBITS: u32 = 1;
    const SHT_SYMTAB: u32 = 2;
    const SHT_RELA: u32 = 4;
    let progbits = shdr_of_type(&good, SHT_PROGBITS);
    let symtab = shdr_of_type(&good, SHT_SYMTAB);
    let rela = shdr_of_type(&good, SHT_RELA);
    let rela_offset = get64(&good, rela + 24) as usize;

    type Mutation = Box<dyn Fn(&mut Vec<u8>)>;
    let mutations: Vec<(&str, Mutation)> = vec![
        ("bad e_shentsize", Box::new(|b: &mut Vec<u8>| put16(b, 0x3a, 60545))),
        ("e_ehsize 0", Box::new(|b: &mut Vec<u8>| put16(b, 0x34, 0))),
        ("e_shnum past the file", Box::new(|b: &mut Vec<u8>| put16(b, 0x3c, 0xff00))),
        ("e_shstrndx out of range", Box::new(|b: &mut Vec<u8>| put16(b, 0x3e, 0x7ff0))),
        ("sh_offset huge", Box::new(move |b: &mut Vec<u8>| put64(b, progbits + 24, 0xffff_fd00_0000_0004))),
        ("sh_size huge", Box::new(move |b: &mut Vec<u8>| put64(b, progbits + 32, 0x00c6_0000_0000_0000))),
        ("sh_addralign not a power of two", Box::new(move |b: &mut Vec<u8>| put64(b, progbits + 48, 247))),
        ("symtab sh_entsize 0", Box::new(move |b: &mut Vec<u8>| put64(b, symtab + 56, 0))),
        ("symtab sh_size huge", Box::new(move |b: &mut Vec<u8>| put64(b, symtab + 32, 0x5555_5555_5555_54a0))),
        ("symtab sh_link out of range", Box::new(move |b: &mut Vec<u8>| put32(b, symtab + 40, 0x00ff_ffff))),
        ("relocation offset huge", Box::new(move |b: &mut Vec<u8>| put64(b, rela_offset, 0xec00_0000_0000_001f))),
        (
            "relocation symbol index huge",
            Box::new(move |b: &mut Vec<u8>| put64(b, rela_offset + 8, (0x00ff_ffffu64 << 32) | 4)),
        ),
    ];
    for (i, (what, mutate)) in mutations.iter().enumerate() {
        let mut bytes = good.clone();
        mutate(&mut bytes);
        let name = format!("fuzz{i}.o");
        std::fs::write(f.path(&name), &bytes).unwrap();
        rejected(&f.gold(&[name.as_str(), "-o", "out"]), what);
    }
}

/// Gold PR 25254: an empty `a.o` linked with a script full of
/// `LOADADDR`/`SIZEOF` expressions made gold report "file is empty" and then
/// die with an internal error in `set_address`. Bald must finish with an
/// ordinary diagnostic or output, never a crash.
#[test]
fn pr_25254_empty_object_with_loadaddr_script_does_not_crash() {
    let Some(f) = Fixture::new(&[]) else { return };
    f.write("a.o", "");
    f.write(
        "kernel.ld",
        "DOS_PSP = 0x60;\nMEMOFS = DOS_PSP * 16;\n\
         PGROUP = (MEMOFS + LOADADDR(.ptext)) / 16;\n\
         DGROUP = (MEMOFS + LOADADDR(.data)) / 16;\n\
         INITSIZE = SIZEOF(.idata) + SIZEOF(.ibss);\n\
         SECTIONS {\n\
           .ptext 0 : AT (0) { *(PSP) }\n\
           .data 0 : AT (ALIGN(LOADADDR(.ptext) + SIZEOF(.ptext), 16)) { *(_DATA) }\n\
           .idata 0 : AT (ALIGN(LOADADDR(.data) + SIZEOF(.data), 16)) { *(ID_B) }\n\
           .ibss SIZEOF(.idata) (NOLOAD) : AT (LOADADDR(.idata) + SIZEOF(.idata)) { *(IB_B) }\n\
         }\n",
    );
    for args in
        [&["-Tkernel.ld", "a.o", "-o", "out.bin"][..], &["-m", "elf_i386", "-Tkernel.ld", "a.o", "-o", "out.bin"]]
    {
        let text = no_crash(&f.gold(args), "empty object with script");
        assert!(!text.contains("internal error"), "{text}");
    }
}

/// Gold PR 23971: `-plugin <lto plugin>` with an input file that does not
/// exist printed "cannot open" and then segfaulted. The link must fail
/// cleanly.
#[test]
fn pr_23971_plugin_with_missing_input_fails_cleanly() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let plugin = f.stdout("gcc", &["-print-prog-name=liblto_plugin.so"]).trim().to_string();
    bald_test_support_host_tools::skip_unless!(
        std::path::Path::new(&plugin).exists(),
        "skipping: gcc has no liblto_plugin.so"
    );
    let text = rejected(&f.gold(&["-plugin", plugin.as_str(), "does-not-exist.o"]), "plugin, missing input");
    assert!(text.contains("does-not-exist.o"), "{text}");
}
