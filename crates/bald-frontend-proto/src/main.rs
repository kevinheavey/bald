//! Front-end prototype: one read of every input's symbols, one name map,
//! archive member selection by a work-stealing graph walk (Wild's model).
//! Go/no-go measurement only; it decides which members load, nothing more.
//!
//!   bald-frontend-proto LINK.json [MEMBERS_OUT]
//!
//! LINK.json holds `{"args": [...]}` as `scripts/bench-synth.py` writes it;
//! relative paths resolve against the file's directory.
#![allow(clippy::print_stderr, clippy::print_stdout, clippy::needless_range_loop, reason = "prototype")]

use bald_elf64_view::{Elf64View, SymbolTable};
use rayon::prelude::*;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::time::Instant;

const SHT_SYMTAB: u32 = 2;
const SHN_UNDEF: u16 = 0;
const STB_WEAK: u8 = 2;
/// Name-map shards; a name's shard is its route hash's low bits.
const BUCKETS: usize = 64;
/// Files per symbol-reading task.
const GROUP: usize = 64;

struct File<'a> {
    name: String,
    data: &'a [u8],
    member: bool,
}

struct Parsed<'a> {
    strtab: &'a [u8],
    symtab: Option<SymbolTable<'a>>,
}

/// A global definition on its way into the name map.
#[derive(Clone, Copy)]
struct Pending {
    confirm: u64,
    len: u32,
    file: u32,
}

/// One name: its first definition in an object (eagerly loaded file) and
/// its first definition in an archive member, both in command-line order.
struct Entry {
    confirm: u64,
    len: u32,
    object: u32,
    member: u32,
}
const NONE: u32 = u32::MAX;

fn archive_members<'a>(path: &str, data: &'a [u8]) -> Vec<File<'a>> {
    let mut out = Vec::new();
    let mut long_names: &[u8] = &[];
    let mut at = 8;
    while at + 60 <= data.len() {
        let header = &data[at..at + 60];
        let size: usize = std::str::from_utf8(&header[48..58]).unwrap().trim().parse().unwrap();
        let body = &data[at + 60..(at + 60 + size).min(data.len())];
        let raw = std::str::from_utf8(&header[..16]).unwrap().trim_end();
        if raw == "/" || raw == "/SYM64/" {
        } else if raw == "//" {
            long_names = body;
        } else {
            let name = if let Some(offset) = raw.strip_prefix('/') {
                let offset: usize = offset.parse().unwrap();
                let rest = &long_names[offset..];
                let end = rest.iter().position(|&b| b == b'\n').unwrap_or(rest.len());
                String::from_utf8_lossy(&rest[..end]).trim_end_matches('/').to_owned()
            } else {
                raw.trim_end_matches('/').to_owned()
            };
            out.push(File { name: format!("{path}({name})"), data: body, member: true });
        }
        at += 60 + size + (size & 1);
    }
    out
}

fn main() {
    let link = std::env::args().nth(1).expect("LINK.json");
    let out = std::env::args().nth(2);
    let text = std::fs::read_to_string(&link).unwrap();
    let dir = std::path::Path::new(&link).parent().unwrap().to_owned();
    // Minimal JSON: every string in the "args" array.
    let args: Vec<String> = text
        .split("\"args\"")
        .nth(1)
        .unwrap()
        .split('"')
        .skip(1)
        .step_by(2)
        .map(str::to_owned)
        .take_while(|s| s != "shared")
        .collect();
    let inputs: Vec<String> = args
        .iter()
        .filter(|a| a.ends_with(".o") || a.ends_with(".a") || a.ends_with(".rlib"))
        .map(|a| if a.starts_with('/') { a.clone() } else { dir.join(a).to_string_lossy().into_owned() })
        .collect();
    let context = bald_input_name::NameHashContext::default();
    let keys = context.keys();

    let t0 = Instant::now();
    let maps: Vec<memmap2::Mmap> = inputs
        .par_iter()
        .map(|path| {
            let file = std::fs::File::open(path).unwrap();
            // SAFETY: inputs are not modified during the link.
            unsafe { memmap2::Mmap::map(&file).unwrap() }
        })
        .collect();
    let t_open = t0.elapsed();

    let per_input: Vec<Vec<File<'_>>> = inputs
        .par_iter()
        .zip(&maps)
        .map(|(path, map)| {
            if map.starts_with(b"!<arch>\n") {
                archive_members(path, map)
            } else {
                vec![File { name: path.clone(), data: map, member: false }]
            }
        })
        .collect();
    let files: Vec<File<'_>> = per_input.into_iter().flatten().collect();
    let t_split = t0.elapsed();

    let parsed: Vec<Parsed<'_>> = files
        .par_iter()
        .map(|file| {
            let Ok(view) = Elf64View::parse(file.data) else { return Parsed { strtab: &[], symtab: None } };
            let Some(symtab_header) = view.sections().find(|s| s.section_type() == SHT_SYMTAB) else {
                return Parsed { strtab: &[], symtab: None };
            };
            let strtab = view
                .section(symtab_header.link() as usize)
                .and_then(|s| s.file_range(file.data.len()))
                .map_or(&[][..], |r| &file.data[r]);
            Parsed { strtab, symtab: SymbolTable::parse(file.data, symtab_header).ok() }
        })
        .collect();
    let t_parse = t0.elapsed();

    // Read symbols: each group of files hashes its global definitions once
    // into per-bucket lists.
    let groups: Vec<Vec<Vec<Pending>>> = (0..files.len().div_ceil(GROUP))
        .into_par_iter()
        .map(|group| {
            let mut buckets: Vec<Vec<Pending>> = (0..BUCKETS).map(|_| Vec::new()).collect();
            for index in group * GROUP..((group + 1) * GROUP).min(files.len()) {
                let Some(symtab) = parsed[index].symtab else { continue };
                for symbol in symtab.globals() {
                    if symbol.section_index() == SHN_UNDEF {
                        continue;
                    }
                    let (name, route, confirm) =
                        bald_input_name::c_str_hash2(keys, parsed[index].strtab, symbol.name_offset());
                    buckets[route as usize % BUCKETS].push(Pending {
                        confirm,
                        len: name.len() as u32,
                        file: index as u32,
                    });
                }
            }
            buckets
        })
        .collect();
    let t_read = t0.elapsed();

    // Populate the map: each bucket inserts every group's list in group
    // order, so the first definition stays first.
    let maps_by_bucket: Vec<hashbrown::HashTable<Entry>> = (0..BUCKETS)
        .into_par_iter()
        .map(|bucket| {
            let count: usize = groups.iter().map(|g| g[bucket].len()).sum();
            let mut table = hashbrown::HashTable::with_capacity(count);
            for group in &groups {
                for p in &group[bucket] {
                    let member = files[p.file as usize].member;
                    let entry = table
                        .entry(p.confirm, |e: &Entry| e.confirm == p.confirm && e.len == p.len, |e: &Entry| e.confirm)
                        .or_insert(Entry { confirm: p.confirm, len: p.len, object: NONE, member: NONE })
                        .into_mut();
                    if member {
                        if entry.member == NONE {
                            entry.member = p.file;
                        }
                    } else if entry.object == NONE {
                        entry.object = p.file;
                    }
                }
            }
            table
        })
        .collect();
    drop(groups);
    let t_map = t0.elapsed();

    // Resolve: walk loaded files' strong undefined references; a name no
    // object defines loads its first defining member.
    let loaded: Vec<AtomicBool> = files.iter().map(|f| AtomicBool::new(!f.member)).collect();
    let roots: Vec<usize> = (0..files.len()).filter(|&i| !files[i].member).collect();
    fn walk<'s>(
        scope: &rayon::Scope<'s>,
        index: usize,
        ctx: &'s (
            &'s [Parsed<'s>],
            &'s [AtomicBool],
            &'s [hashbrown::HashTable<Entry>],
            &'s bald_input_name::NameHashKeys,
        ),
    ) {
        let (parsed, loaded, maps, keys) = *ctx;
        let Some(symtab) = parsed[index].symtab else { return };
        for symbol in symtab.globals() {
            if symbol.section_index() != SHN_UNDEF || symbol.info() >> 4 == STB_WEAK {
                continue;
            }
            let (name, route, confirm) = bald_input_name::c_str_hash2(keys, parsed[index].strtab, symbol.name_offset());
            let Some(entry) =
                maps[route as usize % BUCKETS].find(confirm, |e| e.confirm == confirm && e.len as usize == name.len())
            else {
                continue;
            };
            if entry.object != NONE || entry.member == NONE {
                continue;
            }
            let member = entry.member as usize;
            if !loaded[member].load(Relaxed) && !loaded[member].swap(true, Relaxed) {
                scope.spawn(move |scope| walk(scope, member, ctx));
            }
        }
    }
    let ctx = (&parsed[..], &loaded[..], &maps_by_bucket[..], keys);
    rayon::scope(|scope| {
        for &root in &roots {
            let ctx = &ctx;
            scope.spawn(move |scope| walk(scope, root, ctx));
        }
    });
    let t_resolve = t0.elapsed();

    let members: Vec<&str> =
        (0..files.len()).filter(|&i| files[i].member && loaded[i].load(Relaxed)).map(|i| files[i].name.as_str()).collect();
    let ms = |d: std::time::Duration| d.as_secs_f64() * 1e3;
    println!(
        "files {} loaded members {} | open {:.2} split {:.2} parse {:.2} read {:.2} map {:.2} resolve {:.2} ms (cumulative)",
        files.len(),
        members.len(),
        ms(t_open),
        ms(t_split),
        ms(t_parse),
        ms(t_read),
        ms(t_map),
        ms(t_resolve)
    );
    if let Some(out) = out {
        std::fs::write(out, members.join("\n") + "\n").unwrap();
    }
}
