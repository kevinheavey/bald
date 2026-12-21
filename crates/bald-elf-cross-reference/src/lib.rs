#![forbid(clippy::pub_use)]
use bald_dynamic::{DsoRefKind, SharedObject};
use bald_input_types::FileRef;
use std::collections::BTreeMap;
use std::io::Write;

type Uses = (Vec<Vec<u8>>, Vec<Vec<u8>>);
fn append(side: &mut Vec<Vec<u8>>, file: &[u8]) {
    if side.last().is_none_or(|old| old != file) {
        side.push(file.to_vec());
    }
}

/// Preserve input-symbol tracing and return cref bytes for the chosen sink.
#[cold]
#[expect(clippy::too_many_arguments, reason = "the report's inputs and the Par it runs on")]
pub fn render(
    par: &bald_par::Par,
    files: &[FileRef],
    dsos: &[&SharedObject],
    trace: &[String],
    cref: bool,
    lld: bool,
    demangle: bool,
    wrap: &[String],
) -> Vec<u8> {
    if lld && cref && trace.is_empty() {
        return lld_table(files, dsos, demangle);
    }
    let storage = bald_input_storage::LinkStorage::new();
    let rename = bald_wrap_rename::build_wrap_rename(&storage, wrap);
    let mut winners = rustc_hash::FxHashMap::default();
    let traced: rustc_hash::FxHashSet<&[u8]> = trace.iter().map(|s| s.as_bytes()).collect();
    let mut table: BTreeMap<Vec<u8>, Uses> = BTreeMap::new();
    for (index, obj) in files.iter().enumerate() {
        for symbol in &obj.symbols[obj.first_global..] {
            let name = obj.sym_name(symbol);
            if name.is_empty() {
                continue;
            }
            let defines = !symbol.is_undef();
            let name = if !defines && !lld { rename.get(name).copied().unwrap_or(name) } else { name };
            if defines && cref && !lld {
                select(&mut winners, name, index, symbol.binding(), symbol.st_shndx, symbol.st_size);
            }
            if traced.contains(name) {
                let what = if defines { "definition of" } else { "reference to" };
                let _ = writeln!(std::io::stderr(), "bald: {}: {what} {}", obj.name, String::from_utf8_lossy(name));
            }
            if cref && !lld {
                let entry = table.entry(name.to_vec()).or_default();
                let side = if defines { &mut entry.0 } else { &mut entry.1 };
                append(side, &bald_input_file_name::decode(obj.name));
            }
        }
    }
    if !cref {
        return Vec::new();
    }
    if lld {
        return lld_table(files, dsos, demangle);
    }
    // GNU's kept DSOs also reference other providers; LLD's table is rooted
    // in regular-input uses. DT_NEEDED records are filenames, not symbols.
    if !lld {
        for dso in dsos {
            let file = bald_input_file_name::decode(&dso.name);
            for reference in &dso.refs {
                if reference.kind != DsoRefKind::Needed {
                    append(&mut table.entry(reference.name.to_vec()).or_default().1, &file);
                }
            }
        }
    }
    for dso in dsos {
        let file = bald_input_file_name::decode(&dso.name);
        for (&name, &symbol) in dso.defs.iter(par) {
            let version_node =
                !lld && symbol.is_absolute() && symbol.version == Some(name) && symbol.value == 0 && symbol.size == 0;
            if !table.contains_key(name) && !version_node {
                continue;
            }
            let entry = table.entry(name.to_vec()).or_default();
            if !lld || entry.0.is_empty() {
                append(&mut entry.0, &file);
            }
            if lld || version_node {
                continue;
            }
            let Some(version) = symbol.version else {
                continue;
            };
            let base = name.split(|&byte| byte == b'@').next().unwrap();
            if dso.definition(base).is_some_and(|default| std::ptr::eq(*default, symbol)) {
                // GNU exposes both spellings of a selected default version.
                // Unreferenced exports and compat-only definitions add none.
                for alias in [[base, b"@", version].concat(), [base, b"@@", version].concat()] {
                    append(&mut table.entry(alias).or_default().0, &file);
                }
            }
        }
    }
    let mut out = b"\nCross Reference Table\n\nSymbol                                            File\n".to_vec();
    for (name, (mut definitions, references)) in table {
        if definitions.len() > 1
            && let Some(&(winner, _)) = winners.get(name.as_slice())
        {
            let file = bald_input_file_name::decode(files[winner].name);
            if let Some(at) = definitions.iter().position(|f| **f == *file) {
                definitions[..=at].rotate_right(1);
            }
        }
        let mut first = true;
        for file in definitions.iter().chain(&references) {
            if first {
                let demangled = demangle
                    .then(|| if lld { bald_demangle::llvm(&name) } else { bald_demangle::gnu(&name) })
                    .flatten();
                let display = demangled.as_ref().map_or(name.as_slice(), |s| s.as_bytes());
                out.extend_from_slice(display);
                out.resize(out.len() + 50usize.saturating_sub(display.len()), b' ');
                first = false;
            } else {
                out.extend_from_slice(&[b' '; 50]);
            }
            out.extend_from_slice(file);
            let _ = writeln!(out);
        }
    }
    out
}

type Rank = (bool, bool, u64);
type Winners<'a> = rustc_hash::FxHashMap<&'a [u8], (usize, Rank)>;

fn rank(binding: u8, section: u16, size: u64) -> Rank {
    let common = section == bald_elf_types::SHN_COMMON;
    (binding != bald_elf_types::STB_WEAK, !common, if common { size } else { 0 })
}
fn select<'a>(map: &mut Winners<'a>, name: &'a [u8], index: usize, binding: u8, section: u16, size: u64) {
    let rank = rank(binding, section, size);
    let winner = map.entry(name).or_insert((index, rank));
    if rank > winner.1 {
        *winner = (index, rank);
    }
}

struct Row<'a> {
    name: &'a [u8],
    local: bool,
    definer: Option<(usize, Rank)>,
    first: usize,
    others: Vec<usize>,
}

/// lld's table: symbols in the order the objects name them, each with its
/// definer and then every other object naming it; only definitions that
/// stay global (not hidden or internal), or shared ones.
fn lld_table(files: &[FileRef], dsos: &[&SharedObject], demangle: bool) -> Vec<u8> {
    let mut rows = Vec::new();
    let mut at = rustc_hash::FxHashMap::default();
    for (index, obj) in files.iter().enumerate() {
        for symbol in &obj.symbols[obj.first_global..] {
            let name = obj.sym_name(symbol);
            if name.is_empty() {
                continue;
            }
            let pos = *at.entry(name).or_insert_with(|| {
                rows.push(Row { name, local: false, definer: None, first: index, others: Vec::new() });
                rows.len() - 1
            });
            let row = &mut rows[pos];
            row.local |= matches!(symbol.st_other & 3, 1 | 2);
            if row.local {
                continue;
            }
            if !symbol.is_undef() {
                let rank = rank(symbol.binding(), symbol.st_shndx, symbol.st_size);
                if row.definer.is_none_or(|(_, old)| rank > old) {
                    row.definer = Some((index, rank));
                }
            }
            if index != row.first && row.others.last() != Some(&index) {
                row.others.push(index);
            }
        }
    }
    drop(at);

    // Deduplicate by the actual bytes printed, even for repeated input
    // names or when a DSO and a regular file have the same display name.
    let names: Vec<_> = files
        .iter()
        .map(|file| file.name)
        .chain(dsos.iter().map(|dso| dso.name.as_str()))
        .map(bald_input_file_name::decode)
        .collect();
    let mut by_name = rustc_hash::FxHashMap::default();
    let ids: Vec<_> = names.iter().enumerate().map(|(i, name)| *by_name.entry(&**name).or_insert(i)).collect();
    let mut seen = vec![usize::MAX; names.len()];
    let mut out = b"\nCross Reference Table\n\nSymbol                                            File\n".to_vec();
    for (i, row) in rows.into_iter().enumerate() {
        if row.local {
            continue;
        }
        let name = row.name;
        let definer = match row.definer {
            Some((index, _)) => index,
            None => {
                let Some(dso) = dsos.iter().position(|dso| dso.definition(name).is_some()) else { continue };
                files.len() + dso
            }
        };
        let demangled = demangle.then(|| bald_demangle::llvm(name)).flatten();
        let display = demangled.as_ref().map_or(name, |s| s.as_bytes());
        out.extend_from_slice(display);
        out.resize(out.len() + 50usize.saturating_sub(display.len()), b' ');
        out.extend_from_slice(&names[definer]);
        out.push(b'\n');
        seen[ids[definer]] = i;
        // A per-file row number keeps this linear when every object uses
        // the same symbol. The definer may occur anywhere in that list.
        for user in std::iter::once(row.first).chain(row.others) {
            let file = ids[user];
            if seen[file] != i {
                seen[file] = i;
                out.extend_from_slice(&[b' '; 50]);
                out.extend_from_slice(&names[file]);
                out.push(b'\n');
            }
        }
    }
    out
}
