use std::fs;
use std::path::{Path, PathBuf};

use bald_binary_read::endian::{ByteOrder, Le};
use bald_pdb_msf::msf::Reader;
use bald_test_support_pe::pe::{P, assert_ok, run_err};

use super::super::coff::{READ_ONLY, Section, X64, console, entry, link_image, write};
use super::{DEBUG_S_SYMBOLS, half, module_pdb, subsection, symbol_record};

const DEBUG_SECTION: u32 = READ_ONLY | 0x0200_0000;
const T_VOID: u32 = 0x0003;
const T_SHORT: u32 = 0x0011;
const T_INT: u32 = 0x0074;
const FIRST_TYPE: u32 = 0x1000;
const LF_POINTER: u16 = 0x1002;
const LF_PROCEDURE: u16 = 0x1008;
const LF_PRECOMP: u16 = 0x1509;
const LF_ENDPRECOMP: u16 = 0x0014;
const LF_TYPESERVER2: u16 = 0x1515;
const GHASH_MAGIC: u32 = 0x0133_c9c5;
const GHASH_BLAKE3: u16 = 2;

fn type_record(kind: u16, body: &[u8]) -> Vec<u8> {
    let mut record = vec![0; 2];
    record.extend_from_slice(&kind.to_le_bytes());
    record.extend_from_slice(body);
    let padding = record.len().next_multiple_of(4) - record.len();
    record.extend((1..=padding as u8).rev().map(|n| 0xf0 + n));
    let size = (record.len() - 2) as u16;
    record[..2].copy_from_slice(&size.to_le_bytes());
    record
}

fn type_section(records: &[Vec<u8>]) -> Vec<u8> {
    let mut bytes = 4u32.to_le_bytes().to_vec();
    for record in records {
        bytes.extend_from_slice(record);
    }
    bytes
}

fn pointer(pointee: u32) -> Vec<u8> {
    type_record(LF_POINTER, &words(&[pointee, 0x1000c]))
}

fn words(values: &[u32]) -> Vec<u8> {
    values.iter().flat_map(|value| value.to_le_bytes()).collect()
}

fn procedure(result: u32, call: u8) -> Vec<u8> {
    type_record(LF_PROCEDURE, &words(&[result, u32::from(call), 0]))
}

fn precomp(name: &str, count: u32, signature: u32) -> Vec<u8> {
    let mut body = words(&[FIRST_TYPE, count, signature]);
    body.extend_from_slice(name.as_bytes());
    body.push(0);
    type_record(LF_PRECOMP, &body)
}

fn end_precomp(signature: u32) -> Vec<u8> {
    type_record(LF_ENDPRECOMP, &signature.to_le_bytes())
}

fn type_object(t: &P, name: &str, section: &str, types: &[Vec<u8>]) -> PathBuf {
    write(t, name, X64, &[Section::new(section, &type_section(types), DEBUG_SECTION)], &[])
}

fn link_types(t: &P, debug: &str, objects: &[&Path]) -> Vec<u8> {
    let root = entry(t);
    let mut inputs = vec![root.as_path()];
    inputs.extend_from_slice(objects);
    link_image(t, "types.exe", &[debug, "/pdb:types.pdb"], &inputs);
    fs::read(t.path("types.pdb")).unwrap()
}

fn tpi_records(pdb: &[u8]) -> Vec<Vec<u8>> {
    let tpi = bald_test_support_par::par(|par| Reader::new(pdb).unwrap().stream(par, 2)).unwrap().unwrap();
    let header_size = Le::get_at::<u32>(&tpi, 4) as usize;
    let first = Le::get_at::<u32>(&tpi, 8);
    let end = Le::get_at::<u32>(&tpi, 12);
    let bytes = Le::get_at::<u32>(&tpi, 16) as usize;
    assert_eq!(first, FIRST_TYPE);
    let mut records = Vec::new();
    let mut rest = &tpi[header_size..header_size + bytes];
    while !rest.is_empty() {
        let len = 2 + usize::from(half(rest, 0));
        let (record, tail) = rest.split_at(len);
        records.push(record.to_vec());
        rest = tail;
    }
    assert_eq!(records.len(), (end - first) as usize);
    records
}

#[test]
fn ifc_map_loading_follows_the_final_switch_and_pdb_output() {
    for pdb in [false, true] {
        for (first, last, enabled) in
            [("/ifcdebugrecords", "/ifcdebugrecords:no", false), ("/ifcdebugrecords:no", "/ifcdebugrecords", true)]
        {
            let t = P::new();
            fs::write(t.path("invalid.toml"), [0xff]).unwrap();
            let mut command = console(&t, "ifc.exe");
            if pdb {
                command.args(["/debug:full", "/pdb:ifc.pdb"]);
            }
            command.arg(first).arg(entry(&t)).args(["/ifcmap:invalid.toml", last]);
            if pdb && enabled {
                let error = run_err(&mut command);
                assert!(error.contains("IFC map is not UTF-8"), "{error}");
            } else {
                assert_ok(&command.output().unwrap());
                assert!(t.path("ifc.exe").is_file());
                assert_eq!(t.path("ifc.pdb").is_file(), pdb);
            }
        }
    }
}

#[test]
fn ifc_header_unit_types_are_resolved_once() {
    let t = P::new();
    let digest = [0x5a; 32];
    let partition = b".msvc.trait.debug-records\0";
    let records = pointer(T_INT);
    let toc = 72 + partition.len();
    let offset = toc + 16;
    let mut ifc = vec![0; 72];
    ifc[..4].copy_from_slice(b"TQE\x1a");
    ifc[4..36].copy_from_slice(&digest);
    ifc[36..40].copy_from_slice(&[0, 44, 0, 2]);
    for (field, value) in [(44, 72), (48, partition.len()), (64, toc), (68, 1)] {
        Le::put_at::<u32>(&mut ifc, field, value as u32);
    }
    ifc.extend_from_slice(partition);
    ifc.extend(words(&[0, offset as u32, records.len() as u32, 1]));
    ifc.extend_from_slice(&records);
    fs::write(t.path("unit.ifc"), &ifc).unwrap();
    let map = t.path("units.toml");
    fs::write(&map, "[[header-unit]]\nname = [\"quote\", 'src\\unit.h']\nifc = \"unit.ifc\"\n").unwrap();

    let mut placeholder = 2u16.to_le_bytes().to_vec();
    placeholder.extend_from_slice(&FIRST_TYPE.to_le_bytes());
    placeholder.extend_from_slice(&digest);
    placeholder.extend_from_slice(b"C:\\headers\\unit.h\0");
    let types = [type_record(0x1522, &placeholder), pointer(FIRST_TYPE)];
    let mut symbols = 4u32.to_le_bytes().to_vec();
    let named_type = symbol_record(0x1108, &FIRST_TYPE.to_le_bytes(), b"HeaderType");
    subsection(&mut symbols, DEBUG_S_SYMBOLS, &named_type);
    let a = write(
        &t,
        "a.obj",
        X64,
        &[
            Section::new(".debug$T", &type_section(&types), DEBUG_SECTION),
            Section::new(".debug$S", &symbols, DEBUG_SECTION),
        ],
        &[],
    );
    let b = type_object(&t, "b.obj", ".debug$T", &types);
    let root = entry(&t);
    let map = format!("/ifcmap:{}", map.display());
    let cached = || {
        let mut command = console(&t, "header.exe");
        command
            .env("BALD_CACHE", t.path("cache"))
            .args(["/incremental", "/debug:full", "/pdb:header.pdb", "/ifcdebugrecords", "--stats", &map])
            .args([&root, &a, &b]);
        command
    };
    let output = cached().output().unwrap();
    assert_ok(&output);
    let pdb = fs::read(t.path("header.pdb")).unwrap();
    assert_eq!(tpi_records(&pdb), [records, pointer(FIRST_TYPE)]);
    let reader = Reader::new(&pdb).unwrap();
    assert!(super::global_records(&reader).iter().any(|record| half(record, 2) == 0x1108
        && Le::get_at::<u32>(record, 4) == FIRST_TYPE
        && super::string_at(record, 8) == b"HeaderType"));

    let unchanged = cached().output().unwrap();
    assert_ok(&unchanged);
    let stats = String::from_utf8_lossy(&unchanged.stderr);
    assert!(stats.contains("null-link"), "{stats}");

    ifc[4] ^= 1;
    fs::write(t.path("unit.ifc"), &ifc).unwrap();
    let error = run_err(&mut cached());
    assert!(error.contains("IFC digest mismatch"), "{error}");
}

#[test]
fn cyclic_type() {
    let t = P::new();
    let pointers = type_section(&[pointer(FIRST_TYPE + 1), pointer(FIRST_TYPE)]);
    let mut procedure_fields = [0; 35];
    Le::put_at::<u32>(&mut procedure_fields, 24, FIRST_TYPE + 1);
    let mut proc = symbol_record(0x1110, &procedure_fields, b"foo");
    proc.extend_from_slice(&[2, 0, 6, 0]); // S_END
    let mut symbols = 4u32.to_le_bytes().to_vec();
    subsection(&mut symbols, DEBUG_S_SYMBOLS, &proc);
    let object = write(
        &t,
        "cycle.obj",
        X64,
        &[Section::new(".debug$T", &pointers, DEBUG_SECTION), Section::new(".debug$S", &symbols, DEBUG_SECTION)],
        &[],
    );
    // RAD reports a forward reference in this cycle. Bald preserves both edges.
    let pdb = module_pdb(&t, &object);
    let records = tpi_records(&pdb);
    assert_eq!(records, [pointer(FIRST_TYPE + 1), pointer(FIRST_TYPE)]);
    let reader = Reader::new(&pdb).unwrap();
    let globals = super::global_records(&reader);
    let reference = globals.iter().find(|record| half(record, 2) == 0x1125).unwrap(); // S_PROCREF
    let module = super::module_symbols(&reader, half(reference, 12));
    let offset = Le::get_at::<u32>(reference, 8) as usize;
    assert_eq!(half(&module, offset + 2), 0x1110); // S_GPROC32
    assert_eq!(Le::get_at::<u32>(&module, offset + 28), FIRST_TYPE + 1);
    assert_eq!(super::string_at(&module, offset + 39), b"foo");
}

#[test]
fn debug_p_and_debug_t_in_obj() {
    let t = P::new();
    let pch = type_section(&[pointer(T_VOID), end_precomp(42)]);
    let local = type_section(&[pointer(T_SHORT)]);
    let p = Section::new(".debug$P", &pch, DEBUG_SECTION);
    let t_section = Section::new(".debug$T", &local, DEBUG_SECTION);
    let consumer = type_object(&t, "consumer.obj", ".debug$T", &[precomp("mixed.obj", 1, 42), pointer(FIRST_TYPE)]);
    for sections in [[p, t_section], [t_section, p]] {
        let mixed = write(&t, "mixed.obj", X64, &sections, &[]);
        // RAD diagnoses mixed streams. Bald uses the precompiled stream in either section order.
        let pdb = link_types(&t, "/debug:full", &[&consumer, &mixed]);
        assert_eq!(tpi_records(&pdb), [pointer(T_VOID), pointer(FIRST_TYPE)]);
    }
}

#[test]
fn debug_p_sig_mismatch() {
    let t = P::new();
    let provider = type_object(&t, "pch.obj", ".debug$P", &[pointer(T_VOID), end_precomp(0xcafe_babe)]);
    let consumer = type_object(&t, "stale.obj", ".debug$T", &[precomp("pch.obj", 1, 0xdead_beef), pointer(T_SHORT)]);
    let result = console(&t, "stale.exe")
        .args(["/debug:full", "/pdb:stale.pdb"])
        .args([&entry(&t), &consumer, &provider])
        .output()
        .unwrap();
    assert_ok(&result);
    let warning = String::from_utf8_lossy(&result.stderr);
    assert!(warning.contains("PCH signature mismatch for `pch.obj`: expected 0xdeadbeef, got 0xcafebabe"), "{warning}");
    let pdb = fs::read(t.path("stale.pdb")).unwrap();
    assert_eq!(tpi_records(&pdb), [pointer(T_VOID)]);
}

#[test]
fn pch_sig_fallback() {
    let t = P::new();
    let provider = type_object(&t, "actual.obj", ".debug$P", &[pointer(T_VOID), end_precomp(42)]);
    let consumer = type_object(
        &t,
        "user.obj",
        ".debug$T",
        &[precomp("Z:\\old\\corrupt-pch-file-path.obj", 1, 42), pointer(FIRST_TYPE)],
    );
    let pdb = link_types(&t, "/debug:full", &[&consumer, &provider]);
    assert_eq!(tpi_records(&pdb), [pointer(T_VOID), pointer(FIRST_TYPE)]);
}

#[test]
fn merge_duplicate_types() {
    const NEAR_C: u8 = 0;
    const NEAR_PASCAL: u8 = 2;
    let t = P::new();
    let provider =
        type_object(&t, "pch.obj", ".debug$P", &[pointer(T_VOID), procedure(FIRST_TYPE, NEAR_PASCAL), end_precomp(42)]);
    let consumer = ["first.obj", "second.obj"]
        .map(|name| type_object(&t, name, ".debug$T", &[precomp("pch.obj", 2, 42), procedure(FIRST_TYPE, NEAR_C)]));
    let independent =
        type_object(&t, "independent.obj", ".debug$T", &[pointer(T_SHORT), procedure(FIRST_TYPE, NEAR_C)]);
    let pdb = link_types(&t, "/debug:full", &[&consumer[0], &independent, &consumer[1], &provider]);
    let records = tpi_records(&pdb);
    assert_eq!(records.len(), 5);
    let mut pointees = Vec::new();
    let mut signatures = Vec::new();
    for record in &records {
        match half(record, 2) {
            LF_POINTER => pointees.push(Le::get_at::<u32>(record, 4)),
            LF_PROCEDURE => {
                let result = Le::get_at::<u32>(record, 4);
                let pointer = &records[(result - FIRST_TYPE) as usize];
                assert_eq!(half(pointer, 2), LF_POINTER);
                signatures.push((Le::get_at::<u32>(pointer, 4), record[8]));
            }
            kind => panic!("unexpected leaf {kind:#x}"),
        }
    }
    pointees.sort_unstable();
    signatures.sort_unstable();
    assert_eq!(pointees, [T_VOID, T_SHORT]);
    assert_eq!(signatures, [(T_VOID, NEAR_C), (T_VOID, NEAR_PASCAL), (T_SHORT, NEAR_C)]);
}

#[test]
fn gen_rrt() {
    let t = P::new();
    let provider = type_object(&t, "provider.obj", ".debug$P", &[pointer(T_VOID), end_precomp(42)]);
    let user = type_object(&t, "user.obj", ".debug$T", &[precomp("provider.obj", 1, 42), pointer(FIRST_TYPE)]);
    // RAD writes its private RRT format. Bald supports standard PDB type servers.
    let error = run_err(console(&t, "rrt.exe").args(["/debug:full", "/rad_type_server:foo.rrt"]).args([
        &entry(&t),
        &provider,
        &user,
    ]));
    assert!(error.contains("unknown option") && error.contains("rad_type_server"), "{error}");
    assert!(!t.path("foo.rrt").exists());

    let server = link_types(&t, "/debug:full", &[&user, &provider]);
    assert_eq!(tpi_records(&server), [pointer(T_VOID), pointer(FIRST_TYPE)]);
    let info = bald_test_support_par::par(|par| Reader::new(&server).unwrap().stream(par, 1)).unwrap().unwrap();
    let mut reference = info[12..28].to_vec();
    reference.extend_from_slice(&info[8..12]);
    reference.extend_from_slice(b"types.pdb\0");
    let types = type_section(&[type_record(LF_TYPESERVER2, &reference)]);
    let mut symbols = 4u32.to_le_bytes().to_vec();
    subsection(&mut symbols, DEBUG_S_SYMBOLS, &symbol_record(0x1108, &(FIRST_TYPE + 1).to_le_bytes(), b"ServerAlias"));
    let consumer = write(
        &t,
        "server-user.obj",
        X64,
        &[Section::new(".debug$T", &types, DEBUG_SECTION), Section::new(".debug$S", &symbols, DEBUG_SECTION)],
        &[],
    );
    let output = module_pdb(&t, &consumer);
    assert_eq!(tpi_records(&output), tpi_records(&server));
    let globals = super::global_records(&Reader::new(&output).unwrap());
    assert!(globals.iter().any(|record| {
        half(record, 2) == 0x1108
            && Le::get_at::<u32>(record, 4) == FIRST_TYPE + 1
            && super::string_at(record, 8) == b"ServerAlias"
    }));
}

fn type_hashes(magic: u32, version: u16, algorithm: u16, hashes: &[u64]) -> Vec<u8> {
    let mut bytes = magic.to_le_bytes().to_vec();
    bytes.extend_from_slice(&version.to_le_bytes());
    bytes.extend_from_slice(&algorithm.to_le_bytes());
    for hash in hashes {
        bytes.extend_from_slice(&hash.to_le_bytes());
    }
    bytes
}

fn hashed_object(t: &P, name: &str, types: &[Vec<u8>], hashes: &[u8]) -> PathBuf {
    write(
        t,
        name,
        X64,
        &[
            Section::new(".debug$T", &type_section(types), DEBUG_SECTION),
            Section::new(".debug$H", hashes, DEBUG_SECTION),
        ],
        &[],
    )
}

#[test]
fn ghash_basic() {
    let t = P::new();
    let types = [pointer(T_VOID), pointer(T_SHORT), pointer(T_INT)];
    let a = hashed_object(&t, "a.obj", &types, &type_hashes(GHASH_MAGIC, 0, GHASH_BLAKE3, &[1, 2, 3]));
    let b = hashed_object(&t, "b.obj", &types, &type_hashes(GHASH_MAGIC, 0, GHASH_BLAKE3, &[4, 5, 6]));
    // RAD trusts object hashes in GHASH mode. Bald deduplicates the type records in both modes.
    for debug in ["/debug:full", "/debug:ghash"] {
        assert_eq!(tpi_records(&link_types(&t, debug, &[&a, &b])), types);
    }
}

fn check_hash_fallback(hashes: &[u8]) {
    let t = P::new();
    let types = [pointer(T_VOID), pointer(T_SHORT)];
    let input = hashed_object(&t, "hash.obj", &types, hashes);
    let plain = type_object(&t, "plain.obj", ".debug$T", &[pointer(T_SHORT), pointer(T_INT)]);
    // RAD diagnoses the invalid hash subsection. Bald derives its hashes from .debug$T.
    let actual = tpi_records(&link_types(&t, "/debug:ghash", &[&input, &plain]));
    assert_eq!(actual, [pointer(T_VOID), pointer(T_SHORT), pointer(T_INT)]);
}

#[test]
fn ghash_check_corrupt() {
    check_hash_fallback(&[0xc5, 0xc9, 0x33]);
}

#[test]
fn ghash_check_magic() {
    check_hash_fallback(&type_hashes(123, 0, GHASH_BLAKE3, &[1, 2]));
}

#[test]
fn ghash_check_version() {
    check_hash_fallback(&type_hashes(GHASH_MAGIC, 0xbeef, GHASH_BLAKE3, &[1, 2]));
}

#[test]
fn ghash_check_hash_alg() {
    check_hash_fallback(&type_hashes(GHASH_MAGIC, 0, 1, &[1, 2])); // SHA-1/8
}

#[test]
fn ghash_match_debug_t() {
    check_hash_fallback(&type_hashes(GHASH_MAGIC, 0, GHASH_BLAKE3, &[1, 2, 3]));
}
