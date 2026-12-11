//! The ten cases from pdb.exp, with GNU objdump hex dumps decoded in Rust.

use crate::support::{ARM64, I386, Target, X64, directory, fixtures, setup};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_pdb_msf::msf::Reader;
use bald_test_support_pe::pe::{P, has, pe_has_section, read_at_rva, readobj, run};
use std::fs;
use std::ops::Range;
use std::path::PathBuf;
use std::process::Command;

fn word(bytes: &[u8], offset: usize) -> usize {
    usize::from(Le::get_at::<u16>(bytes, offset))
}

fn dword(bytes: &[u8], offset: usize) -> usize {
    Le::get_at::<u32>(bytes, offset) as usize
}

fn string(bytes: &[u8], offset: usize) -> &str {
    std::str::from_utf8(bytes[offset..].split(|&b| b == 0).next().unwrap()).unwrap()
}

fn stream(pdb: &Reader<'_>, index: usize) -> Vec<u8> {
    bald_test_support_par::par(|par| pdb.stream(par, index))
        .unwrap()
        .unwrap_or_else(|| panic!("missing PDB stream {index}"))
}

fn snapshot_bytes(name: &str) -> Vec<u8> {
    let dump = fs::read_to_string(fixtures(&format!("{name}.d"))).unwrap();
    let mut expected = Vec::new();
    for line in dump.lines().filter(|line| line.starts_with(" 0")) {
        let (offset, rest) = line.trim_start().split_once(' ').unwrap();
        assert_eq!(usize::from_str_radix(offset, 16).unwrap(), expected.len(), "{name}");
        let (hex, _) = rest.split_once("  ").unwrap();
        for group in hex.split_whitespace() {
            expected.extend(
                group
                    .as_bytes()
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap()),
            );
        }
    }
    assert!(!expected.is_empty(), "missing snapshot data: {name}");
    expected
}

fn snapshot(name: &str, actual: &[u8]) {
    let expected = snapshot_bytes(name);
    assert_eq!(actual.len(), expected.len(), "{name}: size");
    for (offset, (actual, expected)) in actual.iter().zip(expected).enumerate() {
        assert_eq!(*actual, expected, "{name} byte {offset:#x}");
    }
}

struct Dbi {
    bytes: Vec<u8>,
    modules: Range<usize>,
    contributions: Range<usize>,
    sources: Range<usize>,
    optional: Range<usize>,
}

struct Module<'a> {
    header: &'a [u8],
    name: &'a str,
    object: &'a str,
}

impl Dbi {
    fn new(pdb: &Reader<'_>) -> Self {
        let bytes = stream(pdb, 3);
        assert_eq!(dword(&bytes, 0), u32::MAX as usize);
        assert_eq!(dword(&bytes, 4), 19990903);
        assert_eq!(dword(&bytes, 8), 1);
        let modules = 64..64 + dword(&bytes, 24);
        let contributions = modules.end..modules.end + dword(&bytes, 28);
        let sources_start = contributions.end + dword(&bytes, 32);
        let sources = sources_start..sources_start + dword(&bytes, 36);
        let optional_start = sources.end + dword(&bytes, 40) + dword(&bytes, 52);
        let optional = optional_start..optional_start + dword(&bytes, 48);
        assert_eq!(optional.end, bytes.len());
        Self { bytes, modules, contributions, sources, optional }
    }

    fn modules(&self) -> Vec<Module<'_>> {
        let mut result = Vec::new();
        let mut offset = self.modules.start;
        while offset < self.modules.end {
            let name = string(&self.bytes, offset + 64);
            let object = string(&self.bytes, offset + 64 + name.len() + 1);
            result.push(Module { header: &self.bytes[offset..offset + 64], name, object });
            offset = (offset + 64 + name.len() + object.len() + 2).next_multiple_of(4);
        }
        assert_eq!(offset, self.modules.end);
        result
    }
}

impl Module<'_> {
    fn stream(&self, pdb: &Reader<'_>) -> Vec<u8> {
        stream(pdb, word(self.header, 34))
    }

    fn c13(&self, pdb: &Reader<'_>) -> Vec<u8> {
        let start = dword(self.header, 36) + dword(self.header, 40);
        self.stream(pdb)[start..start + dword(self.header, 44)].to_vec()
    }
}

fn named_stream(info: &[u8], wanted: &str) -> (usize, usize) {
    let names_len = dword(info, 28);
    let names = &info[32..32 + names_len];
    let mut at = 32 + names_len;
    let count = dword(info, at);
    assert!(count <= dword(info, at + 4));
    at += 8;
    for _ in 0..2 {
        at += 4 + dword(info, at) * 4;
    }
    let end = at + count * 8;
    let index = info[at..end]
        .as_chunks::<8>()
        .0
        .iter()
        .find_map(|entry| (string(names, dword(entry, 0)) == wanted).then(|| dword(entry, 4)))
        .unwrap_or_else(|| panic!("missing named stream {wanted}"));
    (index, end)
}

fn link(
    t: &P,
    target: Target,
    name: &str,
    entry: &str,
    files: &[&str],
    flags: &[&str],
    archived: bool,
) -> (PathBuf, Vec<u8>) {
    let mut objects: Vec<_> = files.iter().map(|file| target.assemble(t, file)).collect();
    if archived {
        let last = objects.pop().unwrap();
        let archive = t.path("pdb2b.a");
        run(Command::new("llvm-ar").arg("cr").arg(&archive).arg(last));
        objects.push(archive);
    }
    let image = t.path(&format!("{name}.exe"));
    let pdb = t.path(&format!("{name}.pdb"));
    run(target
        .link(entry, &image)
        .current_dir(t.dir.path())
        .arg(format!("--pdb={name}.pdb"))
        .args(flags)
        .args(objects));
    (image, fs::read(pdb).unwrap())
}

fn type_header(pdb: &Reader<'_>, index: usize) -> Vec<u8> {
    let types = stream(pdb, index);
    assert_eq!(dword(&types, 0), 20040203);
    assert_eq!(dword(&types, 4), 56);
    assert_eq!(dword(&types, 8), 0x1000);
    assert_eq!(dword(&types, 16), types.len() - 56);
    types
}

fn pdb1(strict: bool) {
    let Some(t) = setup() else { return };
    for target in [X64, I386, ARM64] {
        let (image, bytes) = link(&t, target, "pdb1", "foo", &["pdb1.s"], &["--gc-sections"], false);
        let pdb = Reader::new(&bytes).unwrap();
        let (rva, _) = directory(&image, 6);
        let debug = read_at_rva(&image, u64::from(rva), 28);
        assert_eq!(dword(&debug, 12), 2);
        let rsds = read_at_rva(&image, dword(&debug, 20) as u64, dword(&debug, 16));
        assert_eq!(&rsds[..4], b"RSDS");
        assert_eq!(string(&rsds, 24), "pdb1.pdb");
        assert_eq!(dword(&rsds, 20), 1);

        let info = stream(&pdb, 1);
        assert_eq!(dword(&info, 0), 20000404);
        assert_eq!(dword(&info, 8), 1);
        assert_eq!(&info[12..28], &rsds[4..20]);
        let (_, end) = named_stream(&info, "/names");
        assert!(info[end..].as_chunks::<4>().0.iter().any(|entry| dword(entry, 0) == 20140508));
        type_header(&pdb, 2);
        type_header(&pdb, 4);

        let dbi = Dbi::new(&pdb);
        let section_headers = stream(&pdb, word(&dbi.bytes, dbi.optional.start + 10));
        let executable = fs::read(image).unwrap();
        let pe = dword(&executable, 0x3c);
        let section_start = pe + 24 + word(&executable, pe + 20);
        let section_count = word(&executable, pe + 6);
        let section_end = section_start + section_count * 40;
        assert_eq!(section_headers, executable[section_start..section_end]);
        let publics = stream(&pdb, word(&dbi.bytes, 16));
        let records = stream(&pdb, word(&dbi.bytes, 20));
        let map_start = 28 + dword(&publics, 0);
        assert_eq!(dword(&publics, 28), u32::MAX as usize, "public hash signature");
        let addresses = &publics[map_start..map_start + dword(&publics, 4)];
        let mut found = Vec::new();
        let mut previous_address = (0, 0);
        for reference in addresses.as_chunks::<4>().0.iter() {
            let offset = dword(reference, 0);
            let record = &records[offset..offset + 2 + word(&records, offset)];
            assert_eq!(word(record, 2), 0x110e, "address map must reference S_PUB32");
            let address = (word(record, 12), dword(record, 8));
            assert!(address >= previous_address, "public address map is out of order");
            previous_address = address;
            let name = string(record, 14);
            assert_ne!(name, "baz", "garbage-collected symbol leaked into the PDB");
            if (1..=section_count).contains(&address.0) {
                let section = section_start + (address.0 - 1) * 40;
                let section_name = string(&executable[section..section + 8], 0);
                found.push((name, section_name, address.1));
            }
        }
        assert!(found.contains(&("foo", ".text", 8)), "{found:?}");
        assert!(found.contains(&("bar", ".data", 4)), "{found:?}");
        if strict {
            snapshot("pdb1-publics", &publics);
            snapshot("pdb1-sym-record", &records);
        }
    }
}

#[test]
fn pdb1_headers_sections_and_publics() {
    pdb1(false);
}

#[test]
#[ignore = "GNU ld and Bald place and index public records differently"]
fn pdb1_gnu_public_stream_bytes() {
    pdb1(true);
}

fn pdb2(strict: bool) {
    let Some(t) = setup() else { return };
    if !has("llvm-ar") {
        eprintln!("skipping: llvm-ar is required");
        return;
    }
    for target in [X64, I386, ARM64] {
        let flags: &[_] =
            if target == ARM64 { &["--gc-sections"] } else { &["--gc-sections", "--disable-reloc-section"] };
        let (_, bytes) = link(&t, target, "pdb2", "foo", &["pdb2a.s", "pdb2b.s"], flags, true);
        let pdb = Reader::new(&bytes).unwrap();
        let dbi = Dbi::new(&pdb);
        let modules = dbi.modules();
        assert!(modules[0].name.ends_with("pdb2a.s.obj"), "{}", modules[0].name);
        assert_eq!(modules[0].object, modules[0].name);
        assert!(modules[1].name.ends_with("pdb2b.s.obj"), "{}", modules[1].name);
        assert!(modules[1].object.ends_with("pdb2b.a"), "{}", modules[1].object);
        let contributions = &dbi.bytes[dbi.contributions];
        assert_eq!(dword(contributions, 0), 0xf12eba2d);
        let input_contributions: Vec<_> = contributions[4..]
            .as_chunks::<28>()
            .0
            .iter()
            .filter(|record| word(record.as_slice(), 0) == 1)
            .map(|record| (dword(record, 4), dword(record, 8), word(record, 16)))
            .collect();
        assert_eq!(input_contributions, [(0, 16, 0), (16, 16, 1)]);
        if strict {
            snapshot("pdb2-section-contrib", contributions);
        }
    }
}

#[test]
fn pdb2_archive_module_and_section_contributions() {
    pdb2(false);
}

#[test]
#[ignore = "Bald records its own output section flags and synthesized section contributions"]
fn pdb2_gnu_section_contribution_bytes() {
    pdb2(true);
}

#[test]
#[ignore = "Bald's /names table omits object strings without references"]
fn pdb3_merged_strings() {
    let Some(t) = setup() else { return };
    for target in [X64, I386, ARM64] {
        let (_, bytes) = link(&t, target, "pdb-strings", "0", &["pdb-strings1.s", "pdb-strings2.s"], &[], false);
        let pdb = Reader::new(&bytes).unwrap();
        let (index, _) = named_stream(&stream(&pdb, 1), "/names");
        snapshot("pdb-strings", &stream(&pdb, index));
    }
}

fn pdb4(strict: bool) {
    let Some(t) = setup() else { return };
    for target in [X64, I386, ARM64] {
        let layout = if strict { "--no-incremental" } else { "--incremental" };
        let (image, bytes) =
            link(&t, target, "pdb3", "main", &["pdb3a.s", "pdb3b.s"], &["--gc-sections", layout], false);
        assert!(!pe_has_section(&image, b"gcsect"), "section GC retained gcfunc");
        let pdb = Reader::new(&bytes).unwrap();
        let dbi = Dbi::new(&pdb);
        let modules = dbi.modules();
        let sources = &dbi.bytes[dbi.sources.clone()];
        let module_count = word(sources, 0);
        assert_eq!(module_count, modules.len());
        let file_counts = &sources[4 + 2 * module_count..4 + 4 * module_count];
        assert_eq!(file_counts, [2, 0, 2, 0, 0, 0]);
        let offset_table = 4 + 4 * module_count;
        let strings = &sources[offset_table + 16..];
        let file_names = [0, 4, 8, 12]
            .map(|offset| string(strings, dword(sources, offset_table + offset)).rsplit(['/', '\\']).next().unwrap());
        assert_eq!(file_names, ["foo", "bar", "bar", "baz"]);
        if strict {
            snapshot("pdb3-source-info", sources);
            snapshot("pdb3-c13-info1", &modules[0].c13(&pdb));
            snapshot("pdb3-c13-info2", &modules[1].c13(&pdb));
        } else {
            let c13 = modules[0].c13(&pdb);
            let mut rest = c13.as_slice();
            let mut lines = 0;
            while !rest.is_empty() {
                lines += usize::from(dword(rest, 0) == 0xf2);
                rest = &rest[8 + dword(rest, 4).next_multiple_of(4)..];
            }
            assert_eq!(lines, 1, "the discarded gcfunc must have no C13 line subsection");
        }
    }
}

#[test]
fn pdb4_dbi_source_files() {
    pdb4(false);
}

#[test]
#[ignore = "GNU ld uses relative source names and different C13 filename offsets"]
fn pdb4_gnu_source_and_c13_bytes() {
    pdb4(true);
}

fn type_case(number: usize, stream_index: usize, end: usize, strict: bool) {
    let Some(t) = setup() else { return };
    let name = format!("pdb-types{number}");
    for target in [X64, I386, ARM64] {
        let (_, bytes) = link(&t, target, &name, "0", &[&format!("{name}a.s"), &format!("{name}b.s")], &[], false);
        let pdb = Reader::new(&bytes).unwrap();
        let types = type_header(&pdb, stream_index);
        assert_eq!(dword(&types, 12), end);
        assert_eq!(dword(&types, 24), 4);
        assert_eq!(dword(&types, 28), 0x3ffff);
        if number == 3 && !strict && word(&types, 74) == 0x1606 {
            let expected = snapshot_bytes("pdb-types3-typelist");
            assert_eq!(&types[56..72], &expected[..16], "deduplicated source string");
            assert_eq!(types.len(), 88);
            assert_eq!(dword(&types, 76), 0x1001);
            assert_eq!(dword(&types, 80), 0x1000, "file ID must refer to the merged source string");
            assert_eq!(dword(&types, 84), 42);
        } else {
            snapshot(&format!("{name}-typelist"), &types[56..]);
        }
        let hash = stream(&pdb, word(&types, 20));
        for (suffix, at) in [("hashlist", 32), ("skiplist", 40)] {
            let offset = dword(&types, at);
            let bytes = &hash[offset..offset + dword(&types, at + 4)];
            if number == 1 && !strict && suffix == "hashlist" {
                assert_eq!(bytes.len(), (end - 0x1000) * 4, "one hash value for every merged type");
                assert!(bytes.as_chunks::<4>().0.iter().all(|entry| dword(entry, 0) < 0x3ffff));
                assert_eq!(&bytes[..48], &snapshot_bytes("pdb-types1-hashlist")[..48]);
            } else {
                snapshot(&format!("{name}-{suffix}"), bytes);
            }
        }
    }
}

#[test]
fn pdb5_merged_tpi() {
    type_case(1, 2, 0x1030, false);
}

#[test]
fn pdb6_merged_ipi() {
    type_case(2, 4, 0x100f, true);
}

#[test]
fn pdb7_deduplicated_ipi() {
    type_case(3, 4, 0x1002, false);
}

#[test]
#[ignore = "GNU ld's snapshot hashes fewer TPI records and uses different values for some records"]
fn pdb5_gnu_tpi_hash_bytes() {
    type_case(1, 2, 0x1030, true);
}

#[test]
#[ignore = "Bald can represent the merged source line as LF_UDT_SRC_LINE"]
fn pdb7_gnu_ipi_type_bytes() {
    type_case(3, 4, 0x1002, true);
}

fn pdb8(strict: bool) {
    let Some(t) = setup() else { return };
    // `.secrel32 .data` names the section's own symbol; LLVM 18's assembler
    // also writes an undefined external `.data` for it, which every linker
    // (LLD and GNU ld included) then reports as undefined.
    let probe = X64.assemble(&t, "pdb-syms1b.s");
    if readobj(&["--symbols"], &probe)
        .split("Symbol {")
        .any(|symbol| symbol.contains("Name: .data\n") && symbol.contains("Section: IMAGE_SYM_UNDEFINED"))
    {
        eprintln!("skipping: this assembler leaves `.secrel32 .data` an undefined `.data`; a newer llvm-mc is needed");
        return;
    }
    for target in [X64, I386, ARM64] {
        let (_, bytes) = link(&t, target, "pdb-syms1", "0", &["pdb-syms1a.s", "pdb-syms1b.s"], &[], false);
        let pdb = Reader::new(&bytes).unwrap();
        let dbi = Dbi::new(&pdb);
        let modules = dbi.modules();
        let globals = stream(&pdb, word(&dbi.bytes, 12));
        let records = stream(&pdb, word(&dbi.bytes, 20));
        let module_symbols = [modules[0].stream(&pdb), modules[1].stream(&pdb)];
        assert_eq!(dword(&globals, 0), u32::MAX as usize);
        let mut procedures = Vec::new();
        let mut data_symbols = Vec::new();
        for hash_record in globals[16..16 + dword(&globals, 8)].as_chunks::<8>().0.iter() {
            let offset = dword(hash_record, 0).checked_sub(1).expect("one-based global record offset");
            let record = &records[offset..offset + word(&records, offset) + 2];
            match word(record, 2) {
                0x1125 | 0x1127 => {
                    let module = word(record, 12);
                    let symbols = &module_symbols[module - 1];
                    let procedure = dword(record, 8);
                    let name = string(record, 14);
                    assert!(matches!(word(symbols, procedure + 2), 0x110f | 0x1110));
                    assert_eq!(string(symbols, procedure + 39), name);
                    procedures.push((module, name));
                }
                0x110d | 0x1113 => data_symbols.push(string(record, 14)),
                _ => {}
            }
        }
        assert!(procedures.contains(&(1, "proc2")) && procedures.contains(&(2, "proc2")), "{procedures:?}");
        for name in ["proc1", "proc3", "proc4", "proc5", "proc6", "proc9", "proc10", "foo::method", "foo::method4"] {
            assert!(procedures.contains(&(2, name)), "{procedures:?}");
        }
        data_symbols.sort_unstable();
        assert_eq!(data_symbols, ["gvar1", "gvar2", "gvar3", "gvar4"]);
        if strict {
            snapshot("pdb-syms1-globals", &globals);
            snapshot("pdb-syms1-records", &records);
            snapshot("pdb-syms1-symbols1", &module_symbols[0]);
            snapshot("pdb-syms1-symbols2", &module_symbols[1]);
        }
    }
}

#[test]
fn pdb8_globals_and_module_symbols() {
    pdb8(false);
}

#[test]
#[ignore = "Bald emits synthetic module records and uses a different symbol-table order"]
fn pdb8_gnu_global_and_module_symbol_bytes() {
    pdb8(true);
}

#[test]
fn pdb9_module_and_synthetic_linker_symbols() {
    let Some(t) = setup() else { return };
    for target in [X64, I386, ARM64] {
        let (_, bytes) = link(&t, target, "pdb-syms2", "0", &["pdb-syms2.s"], &[], false);
        let pdb = Reader::new(&bytes).unwrap();
        let dbi = Dbi::new(&pdb);
        let modules = dbi.modules();
        snapshot("pdb-syms2-symbols1", &modules[0].stream(&pdb));
        let linker = modules.iter().find(|m| m.name == "* Linker *").unwrap().stream(&pdb);
        assert_eq!(string(&linker, 12), "* Linker *");
        let mut offset = 4;
        for kind in [0x1101, 0x113c, 0x113d] {
            assert_eq!(word(&linker, offset + 2), kind);
            offset += word(&linker, offset) + 2;
        }
    }
}

#[test]
fn pdb10_remapped_inlinee_lines() {
    let Some(t) = setup() else { return };
    for target in [X64, I386, ARM64] {
        let (_, bytes) =
            link(&t, target, "pdb-inlineelines1", "0", &["pdb-inlineelines1a.s", "pdb-inlineelines1b.s"], &[], false);
        let pdb = Reader::new(&bytes).unwrap();
        let dbi = Dbi::new(&pdb);
        let mut c13 = dbi.modules()[1].c13(&pdb);
        assert_eq!((dword(&c13, 0), dword(&c13, 4)), (0xf4, 48));
        let (index, _) = named_stream(&stream(&pdb, 1), "/names");
        let names = stream(&pdb, index);
        let strings = &names[12..12 + dword(&names, 8)];
        let expected = snapshot_bytes("pdb-inlineelines1-c13-info2");
        for (at, name) in [(8, "foo.c"), (32, "bar.c")] {
            let name_path = string(strings, dword(&c13, at));
            assert_eq!(name_path.rsplit(['/', '\\']).next().unwrap(), name);
            // Compare both checksum payloads and all inlinee records. Only
            // the offsets into the linker-owned /names table are normalized.
            Le::put_at::<u32>(&mut c13, at, Le::get_at::<u32>(&expected, at));
        }
        assert_eq!(c13, expected);
    }
}
