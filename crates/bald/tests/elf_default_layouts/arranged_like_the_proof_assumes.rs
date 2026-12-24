#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! The proof about output sections (verification/aeneas/ArrangeClaims.lean)
//! assumes some facts about the inputs of a link and Bald's sections. Real
//! programs have to meet them, or the proof says nothing about these.

use bald_test_support_host_tools::{gcc_links::GccLinks, have};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::Path;

const NOTE: u32 = 7;
const NOBITS: u32 = 8;
const LOADED: u64 = 2;
const TLS: u64 = 0x400;
const MERGE: u64 = 0x10;
/// The permissions to write and to execute.
const ACCESS: u64 = 5;

/// The entries of `Named.collected` that matter here: the sections in which GNU ld's script collects others, with their usual permissions.
const COLLECTED: [(&str, u64, &[&str], &str); 13] = [
    (".text", 4, &[".text", ".stub"], ".gnu.linkonce.t."),
    (".rodata", 0, &[".rodata"], ".gnu.linkonce.r."),
    (".data.rel.ro", 1, &[".data.rel.ro"], ".gnu.linkonce.d.rel.ro."),
    (".data", 1, &[".data"], ".gnu.linkonce.d."),
    (".bss", 1, &[".bss"], ".gnu.linkonce.b."),
    (".tdata", 1, &[".tdata"], ".gnu.linkonce.td."),
    (".tbss", 1, &[".tbss"], ".gnu.linkonce.tb."),
    (".init_array", 1, &[".init_array", ".ctors"], "?"),
    (".fini_array", 1, &[".fini_array", ".dtors"], "?"),
    (".gcc_except_table", 0, &[".gcc_except_table"], "?"),
    (".ldata", 1, &[".ldata"], ".gnu.linkonce.l."),
    (".lrodata", 0, &[".lrodata"], ".gnu.linkonce.lr."),
    (".lbss", 1, &[".lbss"], ".gnu.linkonce.lb."),
];
/// The other sections of `Named.listed`, which take inputs of any type.
const LISTED: [&str; 4] = [".data1", ".rodata1", ".srodata", ".preinit_array"];

fn collected(name: &str) -> Option<(&'static str, u64)> {
    COLLECTED.iter().find_map(|&(output, usual, names, prefix)| {
        let hit = |n: &&str| name.strip_prefix(*n).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'));
        (names.iter().any(hit) || name.starts_with(prefix)).then_some((output, usual))
    })
}

#[derive(Clone)]
struct Section {
    name: String,
    kind: u32,
    flags: u64,
    address: u64,
    size: u64,
    align: u64,
}

fn number(bytes: &[u8], at: usize, size: usize) -> u64 {
    bytes[at..at + size].iter().rev().fold(0, |n, &b| n << 8 | u64::from(b))
}

fn sections(elf: &[u8]) -> Vec<Section> {
    let row = |i: usize| number(elf, 40, 8) as usize + 64 * i;
    let names = number(elf, row(number(elf, 62, 2) as usize) + 24, 8) as usize;
    (0..number(elf, 60, 2) as usize)
        .map(|i| {
            let at = row(i);
            let name = &elf[names + number(elf, at, 4) as usize..];
            let name = &name[..name.iter().position(|&b| b == 0).unwrap()];
            Section {
                name: String::from_utf8(name.to_vec()).unwrap(),
                kind: number(elf, at + 4, 4) as u32,
                flags: number(elf, at + 8, 8),
                address: number(elf, at + 16, 8),
                size: number(elf, at + 32, 8),
                align: number(elf, at + 48, 8).max(1),
            }
        })
        .collect()
}

/// The members of an archive by name.
fn members(archive: &[u8]) -> HashMap<String, &[u8]> {
    let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).trim().to_owned();
    let (mut found, mut long, mut at) = (HashMap::new(), String::new(), 8);
    while at + 60 <= archive.len() {
        let size: usize = text(&archive[at + 48..at + 58]).parse().unwrap();
        let body = &archive[at + 60..at + 60 + size];
        let name = text(&archive[at..at + 16]);
        if name == "//" {
            long = String::from_utf8(body.to_vec()).unwrap();
        } else if let Some(offset) = name.strip_prefix('/').and_then(|n| n.parse::<usize>().ok()) {
            found.insert(long[offset..].split("/\n").next().unwrap().to_owned(), body);
        } else if name != "/" {
            found.insert(name.trim_end_matches('/').to_owned(), body);
        }
        at += 60 + size + size % 2;
    }
    found
}

/// An input of an output section with its address in the link. COMMON symbols have no header.
struct Input {
    header: Section,
    common: bool,
    address: u64,
    size: u64,
}

/// What each output section holds, from the link map and the headers of the inputs.
fn arranged(dir: &Path, map: &str) -> BTreeMap<String, Vec<Input>> {
    let hex = |word: &str| word.strip_prefix("0x").and_then(|n| u64::from_str_radix(n, 16).ok());
    let mut files: HashMap<String, Vec<u8>> = HashMap::new();
    let mut headers: HashMap<String, Vec<Section>> = HashMap::new();
    let mut outputs: BTreeMap<String, Vec<Input>> = BTreeMap::new();
    let (mut output, mut wrapped) = (String::new(), None);
    for line in map.split_once("Linker script and memory map").unwrap().1.lines() {
        // A long name stands on a line of its own.
        let joined = wrapped.take().map(|name: String| format!("{name} {line}"));
        let line = joined.as_deref().unwrap_or(line);
        let words: Vec<&str> = line.split_whitespace().collect();
        if words.len() == 1 && !line.starts_with("  ") && hex(words[0]).is_none() {
            wrapped = Some(line.to_owned());
            continue;
        }
        let [name, address, size, file @ ..] = &words[..] else { continue };
        let (Some(address), Some(size)) = (hex(address), hex(size)) else { continue };
        if !line.starts_with(' ') {
            output = (*name).to_owned();
            outputs.entry(output.clone()).or_default();
            continue;
        }
        let [file] = file else { continue };
        if *name == "COMMON" {
            let header = Section { name: ".bss".into(), kind: NOBITS, flags: LOADED | 1, address: 0, size, align: 1 };
            outputs.get_mut(&output).unwrap().push(Input { header, common: true, address, size });
            continue;
        }
        let known = headers.entry((*file).to_owned()).or_insert_with(|| {
            let (path, member) = match file.strip_suffix(')').and_then(|f| f.rsplit_once('(')) {
                Some((archive, member)) => (archive, Some(member)),
                None => (*file, None),
            };
            let bytes =
                files.entry(path.to_owned()).or_insert_with(|| std::fs::read(dir.join(path)).unwrap_or_default());
            if bytes.is_empty() {
                return Vec::new();
            }
            sections(member.map_or(&bytes[..], |member| members(bytes)[member]))
        });
        // Sections of one name and size are alike enough. The linker's own sections have no file.
        let found = known.iter().position(|s| s.name == *name && s.size == size);
        let found = found.or_else(|| known.iter().position(|s| s.name == *name));
        if let Some(at) = found {
            let header = known[at].clone();
            outputs.get_mut(&output).unwrap().push(Input { header, common: false, address, size });
        }
    }
    outputs
}

/// The conditions that a link does not meet, by their names in the proof.
fn unmet(image: &[u8], outputs: &BTreeMap<String, Vec<Input>>) -> Vec<String> {
    let mut failed = Vec::new();
    let mut homes: HashMap<_, HashSet<&str>> = HashMap::new();
    let headers = sections(image);
    // Stage 88 lays out the unwind records.
    for (name, inputs) in outputs.iter().filter(|(name, _)| *name != ".eh_frame") {
        let Some(header) = headers.iter().find(|s| s.name == *name) else { continue };
        let loaded: Vec<_> = inputs.iter().filter(|x| x.header.flags & LOADED != 0).collect();
        let mut check = |condition: &str, met: bool| {
            if !met {
                failed.push(format!("{condition} {name}"));
            }
        };
        check("level", loaded.is_empty() || loaded.len() == inputs.len());
        if loaded.is_empty() {
            continue;
        }
        let live: Vec<_> = loaded.iter().filter(|x| x.size != 0).collect();
        check("alone", live.iter().all(|x| x.header.flags & TLS == live[0].header.flags & TLS));
        check("aligned", loaded.iter().all(|x| header.align.is_multiple_of(x.header.align)));
        check("kept type", (header.kind == NOBITS) == loaded.iter().all(|x| x.header.kind == NOBITS));
        // Empty inputs give no permission of their own, and the section has those of the others.
        let usual = collected(name).map_or(0, |(_, usual)| usual);
        let all = |inputs: &[&&Input]| inputs.iter().fold(0, |flags, x| flags | x.header.flags & ACCESS);
        let empty: Vec<_> = loaded.iter().filter(|x| x.size == 0).collect();
        check("spare", live.is_empty() || all(&empty) & !(all(&live) | usual) == 0);
        let given = header.flags & ACCESS;
        check("usual", given == all(&live) | usual || live.iter().all(|x| x.header.flags & ACCESS == given));
        if [".init", ".fini"].contains(&name.as_str()) {
            check("routine", live.iter().all(|x| x.header.name == *name && x.header.flags & 0x407 == 6));
        }
        // Stage 84 lays out merged sections, behind the others.
        let mut packed: Vec<_> = live.iter().filter(|x| x.header.flags & (MERGE | 1) != MERGE).collect();
        packed.sort_by_key(|x| x.address);
        let mut end = header.address;
        let in_order = packed.iter().all(|x| {
            let fits = if x.common { x.address >= end } else { x.address == end.next_multiple_of(x.header.align) };
            end = x.address + x.size;
            fits
        });
        check("room", in_order);
        for x in &loaded {
            let (output, _) = collected(&x.header.name).unwrap_or((&x.header.name, 0));
            let any = LISTED.contains(&output) || COLLECTED.iter().any(|row| row.0 == output);
            let class = (x.header.kind == NOTE, x.header.kind == NOBITS, x.header.flags & 0x8100_0000);
            homes.entry((output, (!any).then_some(class))).or_default().insert(name);
        }
    }
    failed.extend(
        homes.iter().filter(|(_, homes)| homes.len() > 1).map(|(key, homes)| format!("meets {key:?} {homes:?}")),
    );
    failed
}

const PROGRAM: &str = r#"
#include <stdio.h>
__thread int initial = 3;
__thread long zero;
int common;
long commons[3];
static int bss[100];
__attribute__((constructor(200))) static void early(void) { common = 1; }
__attribute__((constructor)) static void late(void) { commons[1] = 2; }
__attribute__((destructor(300))) static void end(void) { puts("end"); }
int main(int count, char **names) {
    printf("%d %ld %d %ld\n", initial, zero, common, commons[1]);
    bss[count] = 1;
    return bss[count] - 1;
}
__asm__(".section .ctors.65000,\"aw\"\n.quad late_too\n.section .init_array.5,\"aw\",@init_array\n.quad late_too\n"
        ".section ro,\"a\"\n.quad 5\n.text\nlate_too: ret\n");
"#;

#[test]
fn static_programs_meet_what_the_proof_of_their_layout_assumes() {
    if !have(&["gcc"]) {
        return;
    }
    let t = GccLinks::new();
    let bald = t.linker_dir("bfd", "ld.bfd", None);
    let program = t.obj("program", PROGRAM, &["-fcommon", "-ffunction-sections", "-fdata-sections"]);
    // An empty section that makes read-only data writable. `Separate.spare` leaves such inputs out.
    let writable = t.obj("writable", "__asm__(\".section ro,\\\"aw\\\"\\n\");", &[]);
    let link = |arguments: &[&str]| {
        t.link(&bald, "bfd", &[&["-static", "-Wl,-Map=map", program.as_str()], arguments].concat(), "program");
        assert_eq!(t.run(t.path("program"), &[]), b"3 0 1 2\nend\n");
        let outputs = arranged(&t.path(""), &std::fs::read_to_string(t.path("map")).unwrap());
        let inputs = || outputs.values().flatten();
        assert!(inputs().count() > 1000, "the map lists the inputs from libc.a");
        assert!(inputs().any(|x| x.header.flags & LOADED == 0) && inputs().any(|x| x.common));
        (unmet(&std::fs::read(t.path("program")).unwrap(), &outputs), inputs().any(|x| x.size == 0))
    };
    let (failed, empty) = link(&["-Wl,--build-id"]);
    assert!(empty && failed.is_empty(), "{failed:#?}");
    assert_eq!(link(&["-Wl,--gc-sections"]).0, [""; 0]);
    assert_eq!(link(&[&writable]).0, ["spare ro", "usual ro"]);
}
