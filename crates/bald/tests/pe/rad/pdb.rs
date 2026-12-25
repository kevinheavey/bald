mod types;

use std::fs;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_pdb_msf::msf::Reader;
use bald_test_support_pe::pe::P;

use super::coff::{CODE, DATA, READ_ONLY, Section, Symbol, X64, entry, link_image, write};

const S_CONSTANT: u16 = 0x1107;
const S_PUB32: u16 = 0x110e;
const S_GDATA32: u16 = 0x110d;
const DEBUG_S_SYMBOLS: u32 = 0xf1;
const DEBUG_S_STRINGTABLE: u32 = 0xf3;
const DEBUG_S_FILECHKSMS: u32 = 0xf4;

fn half(bytes: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(bytes[at..at + 2].try_into().unwrap())
}

fn string_at(bytes: &[u8], at: usize) -> &[u8] {
    let tail = &bytes[at..];
    &tail[..tail.iter().position(|&b| b == 0).unwrap()]
}

fn subsection(c13: &mut Vec<u8>, kind: u32, bytes: &[u8]) {
    c13.extend_from_slice(&kind.to_le_bytes());
    c13.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
    c13.extend_from_slice(bytes);
    c13.resize(c13.len().next_multiple_of(4), 0);
}

fn symbol_record(kind: u16, fields: &[u8], name: &[u8]) -> Vec<u8> {
    let mut record = vec![0; 2];
    record.extend_from_slice(&kind.to_le_bytes());
    record.extend_from_slice(fields);
    record.extend_from_slice(name);
    record.push(0);
    record.resize(record.len().next_multiple_of(4), 0);
    let size = (record.len() - 2) as u16;
    record[..2].copy_from_slice(&size.to_le_bytes());
    record
}

fn module_pdb(t: &P, object: &std::path::Path) -> Vec<u8> {
    link_image(t, "debug.exe", &["/debug:full", "/pdb:debug.pdb"], &[&entry(t), object]);
    fs::read(t.path("debug.pdb")).unwrap()
}

// GSI records store one-based offsets into the shared CodeView records.
fn hash_records(hash: &[u8]) -> impl Iterator<Item = usize> {
    assert_eq!(Le::get_at::<u32>(hash, 0), u32::MAX);
    let end = 16 + Le::get_at::<u32>(hash, 8) as usize;
    hash[16..end].as_chunks::<8>().0.iter().map(|entry| (Le::get_at::<u32>(entry, 0) - 1) as usize)
}

#[test]
fn validate_gsi() {
    let t = P::new();
    let mut c13 = 4u32.to_le_bytes().to_vec();
    let constant = "CV_SymKind_BLOCK16";
    let globals = ["__newclmap", "coffeebabe", "deadbeef"];
    subsection(&mut c13, DEBUG_S_SYMBOLS, &symbol_record(S_CONSTANT, &[0, 0, 0, 0, 7, 1], constant.as_bytes()));
    for name in globals {
        let mut fields = [0; 10];
        fields[4..8].copy_from_slice(&123u32.to_le_bytes());
        fields[8..10].copy_from_slice(&1u16.to_le_bytes());
        subsection(&mut c13, DEBUG_S_SYMBOLS, &symbol_record(S_GDATA32, &fields, name.as_bytes()));
    }
    let object = write(&t, "gsi.obj", X64, &[Section::new(".debug$S", &c13, READ_ONLY | 0x0200_0000)], &[]);
    let pdb = module_pdb(&t, &object);
    let msf = Reader::new(&pdb).unwrap();
    let dbi = bald_test_support_par::par(|par| msf.stream(par, 3)).unwrap().unwrap();
    let gsi = bald_test_support_par::par(|par| msf.stream(par, half(&dbi, 12) as usize)).unwrap().unwrap();
    let records = bald_test_support_par::par(|par| msf.stream(par, half(&dbi, 20) as usize)).unwrap().unwrap();
    let found: Vec<_> = hash_records(&gsi)
        .filter_map(|offset| match half(&records, offset + 2) {
            S_CONSTANT => Some(string_at(&records, offset + 10)),
            S_GDATA32 => Some(string_at(&records, offset + 14)),
            _ => None,
        })
        .collect();
    for name in [constant].into_iter().chain(globals) {
        assert!(found.contains(&name.as_bytes()), "missing GSI entry {name}");
    }
}

#[test]
fn validate_psi() {
    let t = P::new();
    let object = write(
        &t,
        "publics.obj",
        X64,
        &[Section::new(".text", b"FOOBAR", CODE), Section::new(".data", b"QWE", DATA)],
        &[
            Symbol::external("global_func", 1, 1).function(),
            Symbol::external("global_var", 2, 1),
            Symbol::local("static_var", 2, 1),
        ],
    );
    let pdb = module_pdb(&t, &object);
    let msf = Reader::new(&pdb).unwrap();
    let dbi = bald_test_support_par::par(|par| msf.stream(par, 3)).unwrap().unwrap();
    let psi = bald_test_support_par::par(|par| msf.stream(par, half(&dbi, 16) as usize)).unwrap().unwrap();
    let records = bald_test_support_par::par(|par| msf.stream(par, half(&dbi, 20) as usize)).unwrap().unwrap();
    let mut found = std::collections::BTreeMap::new();
    for offset in hash_records(&psi[28..]) {
        assert_eq!(half(&records, offset + 2), S_PUB32);
        assert!(half(&records, offset + 12) > 0);
        found.insert(string_at(&records, offset + 14), Le::get_at::<u32>(&records, offset + 4));
    }
    assert_eq!(found.get(b"global_func".as_slice()), Some(&2));
    assert_eq!(found.get(b"global_var".as_slice()), Some(&0));
    assert!(!found.contains_key(b"static_var".as_slice()));
}

#[test]
fn pdb_c13_without_symbols() {
    let t = P::new();
    let mut c13 = 4u32.to_le_bytes().to_vec();
    subsection(&mut c13, DEBUG_S_FILECHKSMS, &[1, 0, 0, 0, 0, 0, 0, 0]);
    subsection(&mut c13, DEBUG_S_STRINGTABLE, b"\0checksums_only.c\0");
    let object = write(&t, "checksums_only.obj", X64, &[Section::new(".debug$S", &c13, READ_ONLY | 0x0200_0000)], &[]);
    let pdb = module_pdb(&t, &object);
    let msf = Reader::new(&pdb).unwrap();
    let dbi = bald_test_support_par::par(|par| msf.stream(par, 3)).unwrap().unwrap();
    let mut offset = 64;
    let end = 64 + Le::get_at::<u32>(&dbi, 24) as usize;
    while offset < end {
        let module_name = string_at(&dbi, offset + 64);
        let object_name = string_at(&dbi, offset + 65 + module_name.len());
        if object_name.ends_with(b"checksums_only.obj") {
            let stream =
                bald_test_support_par::par(|par| msf.stream(par, half(&dbi, offset + 34) as usize)).unwrap().unwrap();
            let symbols = Le::get_at::<u32>(&dbi, offset + 36) as usize;
            // Bald emits synthetic module metadata even when there are no
            // symbol subsections in the input.
            if symbols != 0 {
                assert_eq!(Le::get_at::<u32>(&stream, 0), 4);
                let mut record = 4;
                while record < symbols {
                    let kind = half(&stream, record + 2);
                    assert!(matches!(kind, 0x1101 | 0x113c), "unexpected CodeView record {kind:#x}");
                    record += usize::from(half(&stream, record)) + 2;
                }
                assert_eq!(record, symbols);
            }
            assert!(Le::get_at::<u32>(&dbi, offset + 44) >= 16);
            assert_eq!(Le::get_at::<u32>(&stream, symbols), DEBUG_S_FILECHKSMS);
            assert_eq!(Le::get_at::<u32>(&stream, symbols + 4), 8);
            return;
        }
        offset = (offset + 66 + module_name.len() + object_name.len()).next_multiple_of(4);
    }
    panic!("checksum-only module missing from DBI");
}

#[test]
fn pdbstripped() {
    use bald_test_support_pe::pe::{pe_data_directory, pe_section};

    let t = P::new();
    let mut c13 = 4u32.to_le_bytes().to_vec();
    subsection(&mut c13, DEBUG_S_SYMBOLS, &symbol_record(S_CONSTANT, &[0, 0, 0, 0, 7, 1], b"private_constant"));
    subsection(&mut c13, DEBUG_S_FILECHKSMS, &[1, 0, 0, 0, 0, 0, 0, 0]);
    subsection(&mut c13, DEBUG_S_STRINGTABLE, b"\0private_source.c\0");
    let types = [4, 0, 0, 0, 10, 0, 2, 16, 0x74, 0, 0, 0, 12, 0, 1, 0];
    let unit = write(
        &t,
        "source.obj",
        X64,
        &[
            Section::new(".data", b"DATA", DATA),
            Section::new(".debug$S", &c13, READ_ONLY | 0x0200_0000),
            Section::new(".debug$T", &types, READ_ONLY | 0x0200_0000),
        ],
        &[Symbol::external("public_value", 1, 0)],
    );
    fs::write(t.path("private.txt"), b"custom_private_stream").unwrap();
    let root = entry(&t);
    let options = ["/debug:full", "/pdb:full.pdb", "/pdbstream:private=private.txt", "/timestamp:0"];
    let output = link_image(&t, "image.exe", &options, &[&root, &unit]);
    let reference_image = fs::read(&output).unwrap();
    let mut both = options.to_vec();
    both.push("/PDBSTRIPPED:public.pdb");
    link_image(&t, "image.exe", &both, &[&root, &unit]);
    let full = fs::read(t.path("full.pdb")).unwrap();
    let stripped = fs::read(t.path("public.pdb")).unwrap();
    // The GUID is a hash of the PDB, which has the command line.
    let without_guid = |mut image: Vec<u8>| {
        let at = image.windows(4).position(|bytes| bytes == b"RSDS").unwrap() + 4;
        image[at..at + 16].fill(0);
        image
    };
    assert!(
        without_guid(fs::read(&output).unwrap()) == without_guid(reference_image),
        "image changed when producing the companion"
    );
    let reader = Reader::new(&full).unwrap();
    let public = Reader::new(&stripped).unwrap();
    let full_info = bald_test_support_par::par(|par| reader.stream(par, 1)).unwrap().unwrap();
    let public_info = bald_test_support_par::par(|par| public.stream(par, 1)).unwrap().unwrap();
    assert_eq!(&public_info[8..28], &full_info[8..28]);
    let (directory_rva, _) = pe_data_directory(&output, 6);
    let (rdata_rva, rdata) = pe_section(&output, b".rdata");
    let directory = (u64::from(directory_rva) - rdata_rva) as usize;
    let cv_rva = Le::get_at::<u32>(&rdata, directory + 20);
    let cv = (u64::from(cv_rva) - rdata_rva) as usize;
    assert_eq!(&rdata[cv..cv + 4], b"RSDS");
    assert_eq!(&rdata[cv + 4..cv + 20], &public_info[12..28]);
    assert_eq!(&rdata[cv + 20..cv + 24], &public_info[8..12]);

    let full_dbi = bald_test_support_par::par(|par| reader.stream(par, 3)).unwrap().unwrap();
    let dbi = bald_test_support_par::par(|par| public.stream(par, 3)).unwrap().unwrap();
    assert_eq!(half(&dbi, 56) & 2, 2);
    let full_index =
        bald_test_support_par::par(|par| reader.stream(par, half(&full_dbi, 16) as usize)).unwrap().unwrap();
    let index = bald_test_support_par::par(|par| public.stream(par, half(&dbi, 16) as usize)).unwrap().unwrap();
    assert_eq!(index, full_index);
    let records = bald_test_support_par::par(|par| public.stream(par, half(&dbi, 20) as usize)).unwrap().unwrap();
    let mut offset = 0;
    let mut names = Vec::new();
    while offset < records.len() {
        assert_eq!(half(&records, offset + 2), S_PUB32);
        names.push(string_at(&records, offset + 14));
        offset += usize::from(half(&records, offset)) + 2;
    }
    assert_eq!(offset, records.len());
    assert!(names.contains(&b"public_value".as_slice()));
    assert!(names.contains(&b"entry".as_slice()));

    for stream in [2, 4] {
        assert_eq!(bald_test_support_par::par(|par| public.stream(par, stream)).unwrap().unwrap().len(), 56);
    }
    let mut module = 64;
    let end = module + Le::get_at::<u32>(&dbi, 24) as usize;
    while module < end {
        assert_eq!(half(&dbi, module + 34), u16::MAX);
        assert!(dbi[module + 36..module + 50].iter().all(|&byte| byte == 0));
        let name = string_at(&dbi, module + 64);
        let file = string_at(&dbi, module + 65 + name.len());
        module = (module + 66 + name.len() + file.len()).next_multiple_of(4);
    }
    assert_eq!(module, end);
    let size = Le::get_at::<u32>(&dbi, 28) as usize;
    let full_start = 64 + Le::get_at::<u32>(&full_dbi, 24) as usize;
    assert!(size > 4);
    assert_eq!(&dbi[end..end + size], &full_dbi[full_start..full_start + size]);
    assert!(dbi.windows(b"source.obj".len()).any(|bytes| bytes == b"source.obj"));
    for secret in [b"private_constant".as_slice(), b"private_source.c", b"custom_private_stream"] {
        assert!(full.windows(secret.len()).any(|bytes| bytes == secret));
        assert!(!stripped.windows(secret.len()).any(|bytes| bytes == secret));
    }
}

#[test]
fn pdbstripped_requires_distinct_output_and_rolls_back_on_failure() {
    use super::coff::console;
    use bald_test_support_pe::pe::run_err;

    let t = P::new();
    let root = entry(&t);
    let options = ["/debug:full", "/pdb:full.pdb", "/timestamp:0"];
    let image = link_image(&t, "result.exe", &options, &[&root]);
    let before = fs::read(&image).unwrap();
    let full = fs::read(t.path("full.pdb")).unwrap();
    for (option, diagnostic) in [
        ("/pdbstripped:full.pdb", "distinct"),
        ("/pdbstripped:result.exe", "image output path"),
        ("/pdbstripped:./full.pdb", "distinct"),
        #[cfg(windows)]
        ("/pdbstripped:FULL.pdb", "stripped PDB path"),
        ("/pdbstripped:missing/public.pdb", "cannot create stripped PDB"),
    ] {
        let error = run_err(console(&t, "result.exe").args(options).arg(option).arg(&root));
        assert!(error.contains(diagnostic), "{error}");
        assert!(fs::read(&image).unwrap() == before);
        assert!(fs::read(t.path("full.pdb")).unwrap() == full);
    }
}

#[test]
fn pdbstripped_relink_regenerates_both_outputs() {
    use super::coff::console;
    use bald_test_support_pe::pe::run;

    let t = P::new();
    let recompile = |code, public| {
        write(
            &t,
            "entry.obj",
            X64,
            &[Section::new(".text", code, CODE)],
            &[Symbol::external("entry", 1, 0), Symbol::external(public, 1, 0)],
        )
    };
    let object = recompile(b"\x31\xc0\xc3", "before");
    let link = || {
        run(console(&t, "cached.exe")
            .env_remove("BALD_CACHE")
            .args(["/incremental", "/opt:noref,noicf", "/debug:full", "/pdb:full.pdb", "/pdbstripped:public.pdb"])
            .arg(&object));
    };
    let read_public = || fs::read(t.path("public.pdb")).unwrap();
    link();
    let before = read_public();
    fs::remove_file(t.path("public.pdb")).unwrap();
    link();
    assert!(read_public() == before);
    recompile(b"\x29\xc0\xc3", "after0");
    link();
    let after = read_public();
    assert!(after.windows(6).any(|bytes| bytes == b"after0"));
    assert!(!after.windows(6).any(|bytes| bytes == b"before"));
    let full = fs::read(t.path("full.pdb")).unwrap();
    let full = bald_test_support_par::par(|par| Reader::new(&full).unwrap().stream(par, 1)).unwrap().unwrap();
    let after = bald_test_support_par::par(|par| Reader::new(&after).unwrap().stream(par, 1)).unwrap().unwrap();
    assert_eq!(&after[8..28], &full[8..28]);
}

fn global_records(msf: &Reader<'_>) -> Vec<Vec<u8>> {
    let dbi = bald_test_support_par::par(|par| msf.stream(par, 3)).unwrap().unwrap();
    let gsi = bald_test_support_par::par(|par| msf.stream(par, half(&dbi, 12) as usize)).unwrap().unwrap();
    let records = bald_test_support_par::par(|par| msf.stream(par, half(&dbi, 20) as usize)).unwrap().unwrap();
    hash_records(&gsi)
        .map(|offset| records[offset..offset + 2 + usize::from(half(&records, offset))].to_vec())
        .collect()
}

fn module_symbols(msf: &Reader<'_>, index: u16) -> Vec<u8> {
    let dbi = bald_test_support_par::par(|par| msf.stream(par, 3)).unwrap().unwrap();
    let mut module = &dbi[64..64 + Le::get_at::<u32>(&dbi, 24) as usize];
    assert!(index > 0);
    for _ in 1..index {
        let name = string_at(module, 64);
        let object = string_at(module, 65 + name.len());
        module = &module[(66 + name.len() + object.len()).next_multiple_of(4)..];
    }
    let mut symbols = bald_test_support_par::par(|par| msf.stream(par, half(module, 34) as usize)).unwrap().unwrap();
    symbols.truncate(Le::get_at::<u32>(module, 36) as usize);
    symbols
}

#[test]
fn validate_gsi_procs_and_typedefs() {
    const S_END: &[u8] = &[2, 0, 6, 0];
    const S_GPROC32: u16 = 0x1110;
    const S_LPROC32: u16 = 0x110f;
    const S_PROCREF: u16 = 0x1125;
    const S_LPROCREF: u16 = 0x1127;
    const S_UDT: u16 = 0x1108;

    let t = P::new();
    let mut symbols = symbol_record(0x1101, &0x123u32.to_le_bytes(), b"debug.obj");
    symbols.extend(symbol_record(S_GPROC32, &[0; 35], b"global_proc"));
    symbols.extend_from_slice(S_END);
    symbols.extend(symbol_record(S_UDT, &0x74u32.to_le_bytes(), b"global_typedef"));
    symbols.extend(symbol_record(S_LPROC32, &[0; 35], b"local_proc"));
    symbols.extend(symbol_record(S_UDT, &0x74u32.to_le_bytes(), b"local_typedef"));
    symbols.extend_from_slice(S_END);
    let mut c13 = 4u32.to_le_bytes().to_vec();
    subsection(&mut c13, DEBUG_S_SYMBOLS, &symbols);
    let debug = write(&t, "debug.obj", X64, &[Section::new(".debug$S", &c13, READ_ONLY | 0x0200_0000)], &[]);
    let pdb = module_pdb(&t, &debug);
    let msf = Reader::new(&pdb).unwrap();
    let records = global_records(&msf);
    for (name, reference_kind, procedure_kind) in
        [(b"global_proc".as_slice(), S_PROCREF, S_GPROC32), (b"local_proc".as_slice(), S_LPROCREF, S_LPROC32)]
    {
        let refs: Vec<_> = records.iter().filter(|record| half(record, 2) == reference_kind).collect();
        assert_eq!(refs.len(), 1);
        let reference = refs[0];
        assert_eq!(string_at(reference, 14), name);
        assert_eq!(Le::get_at::<u32>(reference, 4), 0);
        let index = half(reference, 12);
        assert_eq!(index, 2);
        // RAD checks fixed offsets. Follow each reference to its procedure in Bald's module stream.
        let module = module_symbols(&msf, index);
        let offset = Le::get_at::<u32>(reference, 8) as usize;
        assert_eq!(half(&module, offset + 2), procedure_kind);
        assert_eq!(string_at(&module, offset + 39), name);
        if procedure_kind == S_LPROC32 {
            let local = offset + 2 + usize::from(half(&module, offset));
            assert_eq!(half(&module, local + 2), S_UDT);
            assert_eq!(string_at(&module, local + 8), b"local_typedef");
        }
    }
    let typedefs: Vec<_> = records.iter().filter(|record| half(record, 2) == S_UDT).collect();
    assert_eq!(typedefs.len(), 1);
    assert_eq!(string_at(typedefs[0], 8), b"global_typedef");
    assert_eq!(Le::get_at::<u32>(typedefs[0], 4), 0x74);
}
