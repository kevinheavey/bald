//! Whether a patched PDB holds the records a fresh link's does.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

use bald_test_support_pe::pe::pdb_streams_without_invocation;
use bald_test_support_relink::exec::checked;
use bald_test_support_relink::session::bytes_equal;

/// A PDB records the invocation that wrote it (lld-link's `* Linker *`
/// module), and the live and scratch links write to different directories:
/// their PDBs must agree in every stream but that record.
pub(crate) fn pdb_equal(live: &Path, scratch: &Path) -> Result<(), String> {
    let bytes = bytes_equal(live, scratch);
    if bytes.is_err() {
        let read = |path: &Path| std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()));
        if pdb_streams_without_invocation(&read(live)?) == pdb_streams_without_invocation(&read(scratch)?) {
            return Ok(());
        }
    }
    bytes
}

/// One PDB module's records, normalised: its object, its symbol records
/// and its section contributions, each a sorted list of text.
#[derive(Debug, Default, PartialEq, Clone)]
struct ModuleRecords {
    object: String,
    symbols: Vec<String>,
    contributions: Vec<String>,
}

/// What `llvm-pdbutil dump` shows of a PDB's modules (by name), their
/// symbols and contributions, its globals and its publics' names, with
/// what differs between equivalent layouts masked: addresses, sizes of
/// output sections, stream offsets and type indices. Globals that differ
/// only in the index of an equal type are one.
#[derive(Debug, Default)]
pub(crate) struct PdbSummary {
    modules: BTreeMap<String, ModuleRecords>,
    globals: Vec<String>,
    publics: BTreeSet<String>,
}

/// Each type record of an `llvm-pdbutil dump --types`, by its index, with the
/// types that it refers to written out: a patch appends records rather than
/// share the ones that other modules use, so equal types differ in index.
fn type_texts(dump: &str) -> BTreeMap<String, String> {
    let mut texts: BTreeMap<String, String> = BTreeMap::new();
    let mut open: Option<(String, String)> = None;
    for line in dump.lines().map(str::trim) {
        if let Some((index, rest)) = line.split_once(" | LF_") {
            texts.extend(open.take());
            open = Some((index.to_owned(), written_out(&format!("LF_{rest}"), &texts)));
        } else if let Some((_, text)) = open.as_mut() {
            text.push_str(" | ");
            text.push_str(&written_out(line, &texts));
        }
    }
    texts.extend(open);
    texts
}

/// `line` with each type index replaced by its type's text. Records refer
/// only to earlier ones.
fn written_out(line: &str, texts: &BTreeMap<String, String>) -> String {
    let mut out = String::new();
    let mut rest = line;
    while let Some(at) = rest.find("0x") {
        let end = at + 2 + rest[at + 2..].bytes().take_while(u8::is_ascii_hexdigit).count();
        out.push_str(&rest[..at]);
        match texts.get(&rest[at..end]) {
            Some(text) => out.push_str(&format!("<{text}>")),
            None => out.push_str(&rest[at..end]),
        }
        rest = &rest[end..];
    }
    out + rest
}

/// `line` with addresses (`0001:0040`), hexadecimal numbers (type indices)
/// and the values of layout-dependent fields masked.
fn mask(line: &str) -> String {
    const FIELDS: &[&str] =
        &["end = ", "parent = ", "next = ", "offset = ", "module = ", "length = ", "rva = ", "addr = ", "size = "];
    let bytes = line.as_bytes();
    let mut out = String::new();
    let mut at = 0;
    while at < bytes.len() {
        let rest = &line[at..];
        let digit_run = |from: usize| {
            from + rest[from..]
                .find(|c: char| !(c.is_ascii_hexdigit() || c == 'x' || c == ':'))
                .unwrap_or(rest.len() - from)
        };
        if let Some(field) = FIELDS.iter().find(|f| rest.starts_with(**f))
            && rest[field.len()..].starts_with(|c: char| c.is_ascii_digit())
            && !rest.starts_with("size = ")
        {
            out.push_str(field);
            out.push('_');
            at += digit_run(field.len());
        } else if rest.starts_with("0x") {
            out.push_str("0x_");
            at += digit_run(2);
        } else if rest.len() >= 6
            && rest.as_bytes()[..4].iter().all(u8::is_ascii_digit)
            && rest.as_bytes()[4] == b':'
            && (at == 0 || !bytes[at - 1].is_ascii_alphanumeric())
        {
            out.push_str("S:O");
            at += digit_run(0);
        } else {
            let c = rest.chars().next().unwrap();
            out.push(c);
            at += c.len_utf8();
        }
    }
    out
}

pub(crate) fn pdb_summary(pdb: &Path) -> Result<PdbSummary, String> {
    let text = checked(
        Command::new("llvm-pdbutil")
            .args(["dump", "--modules", "--symbols", "--section-contribs", "--globals", "--publics"])
            .arg(pdb),
        120,
    )?;
    let types = type_texts(&checked(Command::new("llvm-pdbutil").args(["dump", "--types"]).arg(pdb), 120)?);
    let quoted = |line: &str| line.split('`').nth(1).unwrap_or("").to_owned();
    let mut summary = PdbSummary::default();
    let mut names: Vec<String> = Vec::new();
    let mut part = "";
    let mut current = String::new();
    // The record being read: where it goes and its text. A global has no
    // module: in its place is its text unmasked, its type written out.
    let mut record: Option<(u8, String, String)> = None;
    let mut seen = BTreeSet::new();
    let mut flush = |summary: &mut PdbSummary, record: &mut Option<(u8, String, String)>| {
        if let Some((kind, module, text)) = record.take() {
            match kind {
                0 => summary.modules.entry(module).or_default().symbols.push(text),
                1 => summary.modules.entry(module).or_default().contributions.push(text),
                _ if seen.insert(module) => summary.globals.push(text),
                _ => {}
            }
        }
    };
    let module_of = |names: &[String], line: &str| -> String {
        line.trim_start_matches("Mod ")
            .split(' ')
            .next()
            .and_then(|n| n.parse::<usize>().ok())
            .and_then(|n| names.get(n).cloned())
            .unwrap_or_default()
    };
    for line in text.lines() {
        let t = line.trim();
        if t.is_empty() || t.starts_with("====") {
            continue;
        }
        if matches!(t, "Modules" | "Symbols" | "Section Contributions" | "Global Symbols" | "Public Symbols") {
            flush(&mut summary, &mut record);
            part = match t {
                "Modules" => "modules",
                "Symbols" => "symbols",
                "Section Contributions" => "contributions",
                "Global Symbols" => "globals",
                _ => "publics",
            };
            continue;
        }
        let header = t.split_once(" | S_").map(|(_, rest)| format!("S_{rest}"));
        let header = header.map(|h| match h.split_once(" [size = ") {
            Some((kind, rest)) => {
                let rest = rest.split_once("] ").map_or("", |(_, rest)| rest);
                mask(&format!("{kind} {rest}"))
            }
            None => mask(&h),
        });
        match part {
            "modules" if t.starts_with("Mod ") => {
                let mut name = quoted(t);
                while summary.modules.contains_key(&name) {
                    name.push('+');
                }
                summary.modules.insert(name.clone(), ModuleRecords::default());
                names.push(name);
            }
            "modules" if t.starts_with("Obj: ") => {
                if let Some(name) = names.last() {
                    summary.modules.get_mut(name).unwrap().object = quoted(t);
                }
            }
            "symbols" if t.starts_with("Mod ") => {
                flush(&mut summary, &mut record);
                current = module_of(&names, t);
            }
            "symbols" if header.is_some() => {
                flush(&mut summary, &mut record);
                record = Some((0, current.clone(), header.unwrap()));
            }
            "symbols" if t.starts_with("Error loading") => {}
            "contributions" if t.starts_with("SC[") => {
                flush(&mut summary, &mut record);
                let module = t
                    .split("mod = ")
                    .nth(1)
                    .and_then(|m| m.split(',').next())
                    .and_then(|m| m.parse::<usize>().ok())
                    .and_then(|m| names.get(m).cloned())
                    .unwrap_or_default();
                let section = t.split(']').next().unwrap_or("");
                let field = |name: &str| {
                    let value = t.split(name).nth(1).and_then(|s| s.split(',').next());
                    value.unwrap_or("").to_owned()
                };
                // Its size, then the CRC of its section's bytes, which a
                // patch must give a re-placed object's contributions too.
                let (size, crc) = (field("size = "), field("data crc = "));
                record = Some((1, module, format!("{section}] {size} | crc {crc}")));
            }
            "globals" if header.is_some() => {
                flush(&mut summary, &mut record);
                let exact = t.split_once("] ").map_or("", |(_, name)| name);
                record = Some((2, exact.to_owned(), header.unwrap()));
            }
            "publics" if header.is_some() => {
                summary.publics.insert(quoted(t));
            }
            "symbols" | "contributions" | "globals" => {
                if let Some((kind, exact, text)) = record.as_mut() {
                    if *kind == 2 {
                        exact.push_str(&written_out(t, &types));
                    }
                    text.push_str(" | ");
                    text.push_str(&mask(t));
                }
            }
            _ => {}
        }
    }
    flush(&mut summary, &mut record);
    for module in summary.modules.values_mut() {
        module.symbols.sort();
        module.contributions.sort();
    }
    summary.globals.sort();
    Ok(summary)
}

/// Whether a re-placing patch's PDB (`live`) holds the records a fresh
/// link's (`scratch`) does. What patches leave behind may stay, as for the
/// image: publics of definitions nothing uses, import
/// thunks no code calls any more (and their DLLs' modules), the modules of
/// objects that are gone (defining nothing, their contributions empty), and
/// `S_COFFGROUP`s a patch's sections no longer need. Only a patched image has
/// the jumps `S_TRAMPOLINE`s describe. The linker module's
/// contributions describe each image's own layout: the live ones must name
/// every output section the scratch ones do.
pub(crate) fn same_records(live: &PdbSummary, scratch: &PdbSummary) -> Result<(), String> {
    let missing: Vec<&String> = scratch.publics.difference(&live.publics).collect();
    if !missing.is_empty() {
        return Err(format!("publics missing: {missing:?}"));
    }
    if live.globals != scratch.globals {
        let gone: Vec<_> = scratch.globals.iter().filter(|g| !live.globals.contains(g)).collect();
        let extra: Vec<_> = live.globals.iter().filter(|g| !scratch.globals.contains(g)).collect();
        return Err(format!("globals differ: missing {gone:?}, extra {extra:?}"));
    }
    let contains = |big: &[String], small: &[String]| {
        let mut big = big.to_vec();
        small.iter().all(|s| big.iter().position(|b| b == s).map(|i| big.remove(i)).is_some())
    };
    let same = |name: &str, have: &ModuleRecords, want: &ModuleRecords| {
        if have.object != want.object {
            return false;
        }
        if name == "* Linker *" {
            let kept = |m: &ModuleRecords| -> Vec<String> {
                m.symbols
                    .iter()
                    .filter(|s| {
                        !["S_ENVBLOCK", "S_COFFGROUP", "S_SECTION", "S_TRAMPOLINE"].iter().any(|k| s.starts_with(k))
                    })
                    .cloned()
                    .collect()
            };
            // Sections (their numbers aside) and groups: a patched image
            // may keep a section a fresh link no longer needs (a delay-load
            // table no code uses any more).
            let groups = |m: &ModuleRecords| -> Vec<String> {
                let mut g: Vec<String> = m
                    .symbols
                    .iter()
                    .filter(|s| s.starts_with("S_COFFGROUP") || s.starts_with("S_SECTION"))
                    .map(|s| match s.split_once("section # = ") {
                        Some((head, tail)) => {
                            let tail = tail.trim_start_matches(|c: char| c.is_ascii_digit());
                            format!("{head}section # = _{tail}")
                        }
                        None => s.clone(),
                    })
                    .collect();
                g.dedup();
                g
            };
            let sections = |m: &ModuleRecords| -> BTreeSet<String> {
                m.contributions.iter().map(|c| c.split(']').next().unwrap_or("").to_owned()).collect()
            };
            kept(have) == kept(want)
                && contains(&groups(have), &groups(want))
                && sections(want).is_subset(&sections(have))
        } else if name.starts_with("Import:") {
            contains(&have.symbols, &want.symbols)
        } else {
            // Zero-length contributions describe no bytes. A new output
            // section can make a scratch link add one for an unchanged
            // module, just as a retained output can leave one behind.
            // Symbols and all nonempty contributions must still agree.
            let meaningful = |module: &ModuleRecords| ModuleRecords {
                contributions: module
                    .contributions
                    .iter()
                    .filter(|c| c.split_once("] ").is_none_or(|(_, rest)| rest.split(" |").next() != Some("0")))
                    .cloned()
                    .collect(),
                ..module.clone()
            };
            meaningful(have) == meaningful(want)
        }
    };
    // A patch adds a module for an object it re-places under a new path,
    // and the old path's may stay (`name+` for a second module of a name):
    // any live module of the name may be the one a fresh link writes.
    let base = |name: &str| name.trim_end_matches('+').to_owned();
    let mut matched = BTreeSet::new();
    for (name, want) in &scratch.modules {
        let candidates: Vec<(&String, &ModuleRecords)> =
            (live.modules.iter()).filter(|(key, _)| base(key) == base(name) && !matched.contains(*key)).collect();
        let Some(&(_, first)) = candidates.first() else {
            return Err(format!("module {name} missing"));
        };
        let Some(&(key, _)) = candidates.iter().find(|(_, have)| same(name, have, want)) else {
            return Err(format!("module {name} differs:\nlive {first:#?}\nscratch {want:#?}"));
        };
        matched.insert(key.clone());
    }
    for (name, have) in &live.modules {
        if matched.contains(name) {
            continue;
        }
        // A gone object is re-placed as one that defines nothing: its
        // module may keep contributions, all empty.
        let empty = have
            .contributions
            .iter()
            .all(|c| c.split_once("] ").is_some_and(|(_, rest)| rest.split(" |").next() == Some("0")))
            && have.symbols.iter().all(|s| ["S_OBJNAME", "S_COMPILE3", "S_BUILDINFO"].iter().any(|k| s.starts_with(k)));
        let import = name.starts_with("Import:") || live.modules.contains_key(&format!("Import:{name}"));
        if !empty && !import {
            return Err(format!("extra module {name}: {have:#?}"));
        }
    }
    Ok(())
}

#[test]
fn empty_pdb_contributions_do_not_mask_real_record_differences() {
    let summary = |contributions: &[&str]| PdbSummary {
        modules: BTreeMap::from([(
            "unit".into(),
            ModuleRecords {
                object: "unit.obj".into(),
                contributions: contributions.iter().map(|s| (*s).into()).collect(),
                ..Default::default()
            },
        )]),
        ..Default::default()
    };
    let empty = summary(&["SC[.data] 0 | crc 0"]);
    let absent = summary(&[]);
    assert!(same_records(&empty, &absent).is_ok());
    assert!(same_records(&absent, &empty).is_ok());
    let nonempty = summary(&["SC[.data] 4 | crc 1"]);
    assert!(same_records(&nonempty, &empty).is_err());
    assert!(same_records(&empty, &nonempty).is_err());
    assert!(same_records(&nonempty, &summary(&["SC[.data] 4 | crc 2"])).is_err());
}

#[test]
fn equal_types_have_equal_texts() {
    let texts = type_texts(
        "0x1000 | LF_MODIFIER [size = 12]\n  referent = 0x0075 (unsigned), modifiers = const\n\
         0x1001 | LF_POINTER [size = 12]\n  referent = 0x1000, mode = pointer\n\
         0x1002 | LF_MODIFIER [size = 12]\n  referent = 0x0075 (unsigned), modifiers = const\n\
         0x1003 | LF_POINTER [size = 12]\n  referent = 0x1002, mode = pointer\n\
         0x1004 | LF_POINTER [size = 12]\n  referent = 0x0075 (unsigned), mode = pointer\n",
    );
    assert_eq!(texts.len(), 5);
    let global = |index: &str| written_out(&format!("type = {index} (), addr = 0002:0384"), &texts);
    assert_eq!(global("0x1001"), global("0x1003"));
    assert_ne!(global("0x1001"), global("0x1004"));
}
