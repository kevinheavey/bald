use std::collections::HashMap;
use std::path::Path;
use std::process::Command;

use crate::loader_memory::{Memory, counted};

fn readelf(image: &Path, arguments: &[&str]) -> String {
    let out = Command::new("readelf").arg("-W").args(arguments).arg(image).output().unwrap();
    assert!(out.status.success(), "readelf {arguments:?} {}", image.display());
    String::from_utf8_lossy(&out.stdout).into_owned()
}

// A forwarded export describes the jump at the old address. Its ordinary
// symbol describes the implementation, whose size a fresh link exports.
fn x86_jump_target(entry: u64, code: &[u8]) -> Option<u64> {
    let next = entry.checked_add(code.len() as u64)?;
    let jump = code.strip_prefix(&[0xf3, 0x0f, 0x1e, 0xfa]).unwrap_or(code);
    let displacement = i32::from_le_bytes(jump.strip_prefix(&[0xe9])?.try_into().ok()?);
    next.checked_add_signed(i64::from(displacement))
}

/// Where a forwarding jump at an entry, given its bytes, goes.
type JumpTarget = fn(u64, &[u8]) -> Option<u64>;

// AArch64's is a `b`, behind a `bti c` where branches need landing pads.
fn aarch64_jump_target(entry: u64, code: &[u8]) -> Option<u64> {
    let jump = code.strip_prefix(&0xd503_245f_u32.to_le_bytes()).unwrap_or(code);
    let at = entry.checked_add((code.len() - jump.len()) as u64)?;
    let word = u32::from_le_bytes(jump.try_into().ok()?);
    (word & 0xfc00_0000 == 0x1400_0000).then_some(())?;
    // The 26-bit word offset, sign-extended.
    let offset = i64::from(((word << 6) as i32) >> 6) * 4;
    at.checked_add_signed(offset)
}

fn symbol_table<'a>(listing: &'a str, name: &str) -> &'a str {
    listing
        .split("Symbol table '")
        .filter_map(|table| table.split_once('\''))
        .find_map(|(key, rows)| (key == name).then_some(rows))
        .unwrap_or_default()
}

fn function_bodies(table: &str) -> HashMap<&str, (u64, &str)> {
    let mut bodies = HashMap::new();
    for line in table.lines() {
        let fields: Vec<_> = line.split_whitespace().collect();
        if let [_, address, size, "FUNC", "GLOBAL" | "WEAK", _, section, name, ..] = fields[..]
            && section.parse::<usize>().is_ok()
        {
            bodies.insert(name, (u64::from_str_radix(address, 16).unwrap(), size));
        }
    }
    bodies
}

/// What the loader, and a tool that reads what an image depends on, see of
/// it: its dynamic symbols with their versions, the versions it requires of
/// each library, its dynamic section's facts, its segments' kinds, what
/// the memory of each section allows, its notes, the names its dynamic
/// relocations bind, and which word of what each fills. Addresses, table
/// sizes and the order of entries are layout, and not here; nor is how an
/// import is bound (a slot the loader fills at once or on the first call),
/// or how many slots it has.
pub fn loader_view(image: &Path) -> Vec<String> {
    view_with_symbols(image, &readelf(image, &["-s"]))
}

fn view_with_symbols(image: &Path, listing: &str) -> Vec<String> {
    let mut view = Vec::new();
    // A RISC-V function is as long as its link's relaxation left its
    // code, which a patch does not relax: its size is layout, as its
    // address is.
    let header = readelf(image, &["-h"]);
    let machine = header.lines().find(|line| line.contains("Machine:")).unwrap_or_default();
    let relaxed = machine.contains("RISC-V");
    let jump: Option<(JumpTarget, [usize; 2])> = if machine.contains("X86-64") {
        Some((x86_jump_target, [5, 9]))
    } else if machine.contains("AArch64") {
        Some((aarch64_jump_target, [4, 8]))
    } else {
        None
    };
    let bodies = if jump.is_some() { function_bodies(symbol_table(listing, ".symtab")) } else { HashMap::new() };
    for line in symbol_table(listing, ".dynsym").lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        if let [index, _, size, kind, binding, visibility, section, name, ..] = fields[..]
            && index.strip_suffix(':').is_some_and(|index| index.parse::<u32>().is_ok_and(|index| index != 0))
        {
            let defined = match section {
                "UND" => "undefined".to_owned(),
                _ if relaxed && kind == "FUNC" => "defined".to_owned(),
                _ if kind == "FUNC"
                    && let Some(&(body, body_size)) = bodies.get(name.split('@').next().unwrap()) =>
                {
                    let entry = u64::from_str_radix(fields[1], 16).unwrap();
                    if entry == body {
                        format!("defined size {size}")
                    } else if let Some((target, sizes)) = jump
                        && let Ok(len) = size.parse()
                        && sizes.contains(&len)
                        && target(entry, &bald_test_support_base::elf_tools::read_at_va(image, entry, len))
                            == Some(body)
                    {
                        format!("defined size {body_size}")
                    } else {
                        format!("invalid forwarding entry at {entry:#x} size {size} for {body:#x}")
                    }
                }
                _ => format!("defined size {size}"),
            };
            // A thread-local's value is where it is in each thread's
            // block, which the loader binds its users to.
            let place = if kind == "TLS" && section != "UND" { format!(" at {}", fields[1]) } else { String::new() };
            view.push(format!("dynamic symbol {name} {kind} {binding} {visibility} {defined}{place}"));
        }
    }
    let mut library = String::new();
    for line in readelf(image, &["-V"]).lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        if let Some(at) = fields.iter().position(|field| *field == "File:") {
            library = fields[at + 1].to_owned();
        } else if let Some(at) = fields.iter().position(|field| *field == "Name:").filter(|_| line.contains("Flags:")) {
            let flags = fields.iter().position(|field| *field == "Flags:").map_or("", |flags| fields[flags + 1]);
            view.push(format!("version {library} {} {flags}", fields[at + 1]));
        }
    }
    // Tags whose value is a fact of the link, and those that are layout:
    // where a table is, how large, or how imports are bound.
    let valued = ["NEEDED", "SONAME", "RPATH", "RUNPATH", "FLAGS", "FLAGS_1", "INIT_ARRAYSZ", "FINI_ARRAYSZ"];
    let layout = ["JMPREL", "PLTRELSZ", "PLTREL", "PLTGOT", "RELACOUNT"];
    for line in readelf(image, &["-d"]).lines() {
        let Some((tag, value)) = line.split_once('(').and_then(|(_, rest)| rest.split_once(')')) else {
            continue;
        };
        if valued.contains(&tag) {
            view.push(format!("dynamic {tag} {}", value.trim()));
        } else if !layout.contains(&tag) {
            view.push(format!("dynamic {tag}"));
        }
    }
    let listed = readelf(image, &["-S"]);
    let memory = Memory::new(&listed, symbol_table(listing, ".symtab"));
    let segments = readelf(image, &["-l"]);
    view.extend(memory.permissions(&segments));
    for line in segments.lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        match fields[..] {
            ["TLS", _, _, _, _, size, _, align] => view.push(format!("segment TLS {size} {align}")),
            [
                kind @ ("GNU_STACK" | "GNU_RELRO" | "INTERP" | "DYNAMIC" | "GNU_PROPERTY" | "GNU_EH_FRAME"),
                ..,
                flags,
                _,
            ] if kind == "GNU_STACK" => {
                view.push(format!("segment {kind} {flags}"));
            }
            [kind @ ("GNU_RELRO" | "INTERP" | "DYNAMIC" | "GNU_PROPERTY" | "GNU_EH_FRAME"), ..] => {
                view.push(format!("segment {kind}"));
            }
            _ if line.contains("Requesting program interpreter") => view.push(line.trim().to_owned()),
            _ => {}
        }
    }
    for line in header.lines().filter(|line| line.trim_start().starts_with("Type:")) {
        view.push(line.split_whitespace().collect::<Vec<_>>().join(" "));
    }
    for line in readelf(image, &["-n"]).lines() {
        if line.contains("Properties:") || line.contains("OS:") {
            view.push(format!("note {}", line.trim()));
        } else if line.contains("NT_GNU_BUILD_ID") {
            view.push("note build ID".to_owned());
        }
    }
    let relocation =
        |kind: &str| ["R_X86_64_", "R_AARCH64_", "R_RISCV_"].iter().any(|machine| kind.starts_with(machine));
    let mut words = Vec::new();
    for line in readelf(image, &["-r"]).lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        if let [word, _, kind, _, name, ref addend @ ..] = fields[..]
            && relocation(kind)
        {
            let copies = if kind.ends_with("_COPY") { " by copy" } else { "" };
            view.push(format!("relocation binds {name}{copies}"));
            let place = memory.place(u64::from_str_radix(word, 16).unwrap());
            let addend = addend.concat();
            // RISC-V has no other relocation for a slot of `.got`.
            let slot = kind.contains("JUMP_SLO")
                || kind.contains("GLOB_DAT")
                || kind == "R_RISCV_64" && addend == "+0" && place == ".got";
            if !slot {
                words.push(format!("relocation {kind} fills {place} with {name}{addend}"));
            }
        } else if let [_, _, "R_X86_64_IRELATIVE" | "R_AARCH64_IRELATIVE" | "R_RISCV_IRELATIVE", ..] = fields[..] {
            view.push("relocation resolves an indirect function".to_owned());
        } else if let [slot, _, kind, addend] = fields[..]
            && relocation(kind)
            && ["DTPMOD", "TPOFF", "TPREL", "TLSDESC"].iter().any(|told| kind.contains(told))
        {
            // What the loader is told of a thread-local the library alone
            // names: its offset in the library's block, or for a module's
            // slot the offset the word after it holds. Each as often as
            // the image has it: a slot nothing reads is one too many.
            let word = || {
                let at = u64::from_str_radix(slot, 16).unwrap_or_default() + 8;
                let bytes = bald_test_support_base::elf_tools::read_at_va(image, at, 8);
                format!("{:x}", u64::from_le_bytes(bytes.try_into().unwrap_or_default()))
            };
            let offset = if kind.contains("DTPMOD") { word() } else { addend.to_owned() };
            let told = format!("relocation tells {kind} of the block's {offset}");
            let again = view.iter().filter(|line| line.starts_with(&told)).count();
            view.push(format!("{told} ({again})"));
        }
    }
    view.extend(counted(words));
    view.sort();
    view.dedup();
    view
}

/// The names `.symtab` gives the image's global symbols, each with its
/// type and binding, and whether it is defined: what `nm` and a debugger
/// go by. Their addresses and sizes are layout. Visibility is left out: a
/// name's is merged from every object's view of it, and a patch that drops
/// one object's hidden view leaves an unchanged definition marked hidden
/// where a full link would mark it default again.
/// Nothing reads that mark but the next patch, which links in full where
/// it would matter.
fn global_symbols(listing: &str) -> Vec<String> {
    let table = symbol_table(listing, ".symtab");
    let mut symbols = Vec::new();
    for line in table.lines() {
        let fields: Vec<&str> = line.split_whitespace().collect();
        if let [_, _, _, kind, binding @ ("GLOBAL" | "WEAK"), _, section, name, ..] = fields[..] {
            let defined = if section == "UND" { "undefined" } else { "defined" };
            symbols.push(format!("symbol {name} {kind} {binding} {defined}"));
        }
    }
    symbols.sort();
    symbols.dedup();
    symbols
}

/// How the two images differ to the loader, if they do, or in a global
/// symbol a full link has. A patch may leave one a full link would have
/// collected with its section, as it leaves the section.
pub fn loads_like(patched: &Path, fresh: &Path) -> Result<(), String> {
    differs::<true>(patched, fresh)
}

/// As [`loads_like`], for a link that folds identical sections. A full
/// link names in `.symtab` only the sections it keeps, and a patch does not
/// fold again: a section folded when the image was linked has no symbol
/// there, where a full link that no longer folds it gives it one.
pub fn loads_like_folded(patched: &Path, fresh: &Path) -> Result<(), String> {
    differs::<false>(patched, fresh)
}

fn differs<const SYMBOLS: bool>(patched: &Path, fresh: &Path) -> Result<(), String> {
    let inspect = |image: &Path| {
        let listing = readelf(image, &["-s"]);
        let globals = if SYMBOLS { global_symbols(&listing) } else { Vec::new() };
        (view_with_symbols(image, &listing), globals)
    };
    let (patched, now) = inspect(patched);
    let (fresh, was) = inspect(fresh);
    let only = |a: &[String], b: &[String]| a.iter().filter(|line| !b.contains(line)).cloned().collect::<Vec<_>>();
    let (more, mut fewer) = (only(&patched, &fresh), only(&fresh, &patched));
    fewer.extend(only(&was, &now));
    if more.is_empty() && fewer.is_empty() {
        return Ok(());
    }
    // One line: the fuzzer reports a finding by its first.
    Err(format!("only the patched image has {more:?}; only a full link has {fewer:?}"))
}

/// A patched image must look to the loader as a full link of the same
/// inputs does.
#[track_caller]
pub fn assert_loads_like(patched: &Path, fresh: &Path) {
    if let Err(difference) = loads_like(patched, fresh) {
        panic!("{difference}");
    }
}

#[test]
fn forwarding_requires_the_exact_jump_extent_and_destination() {
    assert_eq!(x86_jump_target(0x1000, &[0xe9, 3, 0, 0, 0]), Some(0x1008));
    let guarded = [0xf3, 0x0f, 0x1e, 0xfa, 0xe9, 0xe7, 0xff, 0xff, 0xff];
    assert_eq!(x86_jump_target(0x2000, &guarded), Some(0x1ff0));
    assert_eq!(x86_jump_target(0x2000, &guarded[..5]), None);
    assert_eq!(x86_jump_target(0x1000, &[0xe9, 3, 0, 0, 0, 0xcc]), None);
    assert_eq!(x86_jump_target(0x1000, &[0xe8, 3, 0, 0, 0]), None);
}
