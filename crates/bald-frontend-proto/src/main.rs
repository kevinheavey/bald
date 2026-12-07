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
    id: u32,
}
/// Per-name resolution facts, merged order-free by file-parallel workers.
struct State {
    first_def: std::sync::atomic::AtomicU64,
    first_strong_ref: std::sync::atomic::AtomicU32,
    defs: std::sync::atomic::AtomicU8,
    flags: std::sync::atomic::AtomicU8,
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
    let row_hashes: Vec<Vec<(u64, u64, u32)>> = parsed
        .par_iter()
        .map(|p| {
            let Some(symtab) = p.symtab else { return Vec::new() };
            symtab
                .globals()
                .map(|symbol| {
                    let (name, route, confirm) = bald_input_name::c_str_hash2(keys, p.strtab, symbol.name_offset());
                    (route, confirm, name.len() as u32)
                })
                .collect()
        })
        .collect();
    let t_hash = t0.elapsed();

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
                        .or_insert_with(|| Entry { confirm: p.confirm, len: p.len, object: NONE, member: NONE, id: 0 })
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
    let mut maps_by_bucket = maps_by_bucket;
    let mut bases = vec![0u32; BUCKETS + 1];
    for (b, table) in maps_by_bucket.iter_mut().enumerate() {
        let mut next = bases[b];
        for entry in table.iter_mut() {
            entry.id = next;
            next += 1;
        }
        bases[b + 1] = next;
    }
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

    // Resolution: one file-parallel pass over every loaded file's globals,
    // each row's id from the map and order-free merges per name.
    let names = bases[BUCKETS] as usize;
    let states: Vec<State> = (0..names)
        .into_par_iter()
        .map(|_| State {
            first_def: std::sync::atomic::AtomicU64::new(u64::MAX),
            first_strong_ref: std::sync::atomic::AtomicU32::new(u32::MAX),
            defs: std::sync::atomic::AtomicU8::new(0),
            flags: std::sync::atomic::AtomicU8::new(0),
        })
        .collect();
    let t_states = t0.elapsed();
    let live: Vec<usize> = (0..files.len()).filter(|&i| loaded[i].load(Relaxed)).collect();
    let rows: usize = live.iter().map(|&i| row_hashes[i].len()).sum();
    let missing = std::sync::atomic::AtomicUsize::new(0);
    let ids: Vec<Vec<u32>> = live
        .par_iter()
        .map(|&index| {
            let Some(symtab) = parsed[index].symtab else { return Vec::new() };
            let mut out = Vec::with_capacity(row_hashes[index].len());
            let mut lost = 0;
            for (row, (symbol, &(route, confirm, len))) in symtab.globals().zip(&row_hashes[index]).enumerate() {
                let Some(entry) = maps_by_bucket[route as usize % BUCKETS]
                    .find(confirm, |e| e.confirm == confirm && e.len == len)
                else {
                    lost += 1;
                    out.push(NONE);
                    continue;
                };
                out.push(entry.id);
                let state = &states[entry.id as usize];
                let visibility = symbol.other() & 3;
                if visibility != 0 {
                    state.flags.fetch_or(visibility, Relaxed);
                }
                if symbol.section_index() == SHN_UNDEF {
                    if symbol.info() >> 4 != STB_WEAK && state.first_strong_ref.load(Relaxed) > index as u32 {
                        state.first_strong_ref.fetch_min(index as u32, Relaxed);
                    }
                    if state.flags.load(Relaxed) & 4 == 0 {
                        state.flags.fetch_or(4, Relaxed);
                    }
                } else {
                    let key = (index as u64) << 32 | row as u64;
                    if state.defs.load(Relaxed) < 2 {
                        state.defs.fetch_add(1, Relaxed);
                    }
                    if state.first_def.load(Relaxed) > key {
                        state.first_def.fetch_min(key, Relaxed);
                    }
                }
            }
            missing.fetch_add(lost, Relaxed);
            out
        })
        .collect();
    let t_merge = t0.elapsed();
    let multi = states.par_iter().filter(|s| s.defs.load(Relaxed) > 1).count();
    let t_final = t0.elapsed();
    println!(
        "names {names} live files {} rows {rows} unmapped rows {} multi-def names {multi} ids {} | hash {:.2} states {:.2} merge {:.2} final {:.2} ms (cumulative)",
        live.len(),
        missing.load(Relaxed),
        ids.len(),
        t_hash.as_secs_f64() * 1e3,
        t_states.as_secs_f64() * 1e3,
        t_merge.as_secs_f64() * 1e3,
        t_final.as_secs_f64() * 1e3
    );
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
