#![forbid(clippy::pub_use)]
use bald_dynamic::{DsoRefKind, SharedObject};
use bald_input_types::FileRef;
use std::borrow::Cow;
use std::io::Write;

const HEADER: &[u8] = b"\nCross Reference Table\n\nSymbol                                            File\n";

#[derive(Default)]
struct Uses {
    definitions: Vec<usize>,
    references: Vec<usize>,
    winner: Option<(usize, Rank)>,
}

fn append(side: &mut Vec<usize>, file: usize) {
    if side.last() != Some(&file) {
        side.push(file);
    }
}

fn file_names<'a>(files: &'a [FileRef], dsos: &'a [&SharedObject]) -> (Vec<Cow<'a, [u8]>>, Vec<usize>) {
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
    (names, ids)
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
        return lld_table(par, files, dsos, demangle);
    }
    let storage = bald_input_storage::LinkStorage::new();
    let rename = bald_wrap_rename::build_wrap_rename(&storage, wrap);
    let (names, ids) = if cref && !lld { file_names(files, dsos) } else { (Vec::new(), Vec::new()) };
    let traced: rustc_hash::FxHashSet<&[u8]> = trace.iter().map(|s| s.as_bytes()).collect();
    let mut table: rustc_hash::FxHashMap<Cow<'_, [u8]>, Uses> = rustc_hash::FxHashMap::default();
    for (index, obj) in files.iter().enumerate() {
        for symbol in &obj.symbols[obj.first_global..] {
            let name = obj.sym_name(symbol);
            if name.is_empty() {
                continue;
            }
            let defines = !symbol.is_undef();
            let name = if !defines && !lld { rename.get(name).copied().unwrap_or(name) } else { name };
            if traced.contains(name) {
                let what = if defines { "definition of" } else { "reference to" };
                let _ = writeln!(std::io::stderr(), "bald: {}: {what} {}", obj.name, String::from_utf8_lossy(name));
            }
            if cref && !lld {
                let entry = table.entry(Cow::Borrowed(name)).or_default();
                let file = ids[index];
                if defines {
                    let score = rank(symbol.binding(), symbol.st_shndx, symbol.st_size);
                    if entry.winner.is_none_or(|(_, old)| score > old) {
                        entry.winner = Some((file, score));
                    }
                    append(&mut entry.definitions, file);
                } else {
                    append(&mut entry.references, file);
                }
            }
        }
    }
    if !cref {
        return Vec::new();
    }
    if lld {
        return lld_table(par, files, dsos, demangle);
    }
    // GNU's kept DSOs also reference other providers; LLD's table is rooted
    // in regular-input uses. DT_NEEDED records are filenames, not symbols.
    for (&dso, &file) in dsos.iter().zip(&ids[files.len()..]) {
        for reference in &dso.refs {
            if reference.kind != DsoRefKind::Needed {
                append(&mut table.entry(Cow::Borrowed(reference.name)).or_default().references, file);
            }
        }
    }
    for (&dso, &file) in dsos.iter().zip(&ids[files.len()..]) {
        for (&name, &symbol) in dso.defs.iter(par) {
            let version_node =
                symbol.is_absolute() && symbol.version == Some(name) && symbol.value == 0 && symbol.size == 0;
            if !table.contains_key(name) && !version_node {
                continue;
            }
            append(&mut table.entry(Cow::Borrowed(name)).or_default().definitions, file);
            if version_node {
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
                    append(&mut table.entry(Cow::Owned(alias)).or_default().definitions, file);
                }
            }
        }
    }
    let mut out = HEADER.to_vec();
    // Sort by the original symbol bytes before applying GNU demangling.
    let mut rows: Vec<_> = table.into_iter().collect();
    if rows.len() >= 16_384 {
        par.sort_unstable_by(&mut rows, |a, b| a.0.cmp(&b.0));
    } else {
        rows.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    }
    visit_rows(
        par,
        &mut rows,
        demangle,
        |(name, _)| demangle.then(|| bald_demangle::gnu(name)).flatten(),
        |_, (name, Uses { definitions, references, winner }), demangled| {
            if definitions.len() > 1
                && let Some((winner, _)) = *winner
                && let Some(at) = definitions.iter().position(|&i| i == winner)
            {
                definitions[..=at].rotate_right(1);
            }
            for (i, &file) in definitions.iter().chain(references.iter()).enumerate() {
                if i == 0 {
                    let display = demangled.as_ref().map_or(name.as_ref(), |s| s.as_bytes());
                    out.extend_from_slice(display);
                    out.resize(out.len() + 50usize.saturating_sub(display.len()), b' ');
                } else {
                    out.extend_from_slice(&[b' '; 50]);
                }
                out.extend_from_slice(&names[file]);
                out.push(b'\n');
            }
        },
    );
    out
}

type Rank = (bool, bool, u64);
fn rank(binding: u8, section: u16, size: u64) -> Rank {
    let common = section == bald_elf_types::SHN_COMMON;
    (binding != bald_elf_types::STB_WEAK, !common, if common { size } else { 0 })
}

struct Row<'a> {
    /// Where the objects first name the symbol: object, then symbol.
    place: (usize, usize),
    name: &'a [u8],
    local: bool,
    definer: Option<(usize, Rank)>,
    others: Vec<usize>,
}

/// The rows of lld's table, in the order the objects name them.
fn lld_rows<'a>(par: &bald_par::Par, files: &'a [FileRef]) -> Vec<Row<'a>> {
    use rayon::iter::{IndexedParallelIterator, ParallelIterator};
    use std::hash::BuildHasher;
    const SHARDS: usize = 64;
    // Each object's names by shard, so that a shard's rows see every use of
    // their names in input order.
    let split: Vec<Vec<Vec<(u64, u32)>>> = (par.iter(files).with_max_len(8))
        .map(|obj| {
            let mut shards = vec![Vec::new(); SHARDS];
            for (at, symbol) in obj.symbols.iter().enumerate().skip(obj.first_global) {
                let name = obj.sym_name(symbol);
                if !name.is_empty() {
                    let hash = rustc_hash::FxBuildHasher.hash_one(name);
                    shards[(hash >> 32) as usize % SHARDS].push((hash, at as u32));
                }
            }
            shards
        })
        .collect();
    let shards: Vec<usize> = (0..SHARDS).collect();
    let mut rows: Vec<Row> = (par.iter(&shards).with_max_len(1))
        .flat_map_iter(|&shard| {
            let mut rows: Vec<Row> = Vec::new();
            let mut table: hashbrown::HashTable<(u64, usize)> = hashbrown::HashTable::new();
            for (index, (obj, split)) in files.iter().zip(&split).enumerate() {
                for &(hash, at) in &split[shard] {
                    let symbol = &obj.symbols[at as usize];
                    let name = obj.sym_name(symbol);
                    let same = |&(other, row): &(u64, usize)| other == hash && rows[row].name == name;
                    let pos = match table.find(hash, same) {
                        Some(&(_, row)) => row,
                        None => {
                            table.insert_unique(hash, (hash, rows.len()), |&(hash, _)| hash);
                            let place = (index, at as usize);
                            rows.push(Row { place, name, local: false, definer: None, others: Vec::new() });
                            rows.len() - 1
                        }
                    };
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
                    if index != row.place.0 && row.others.last() != Some(&index) {
                        row.others.push(index);
                    }
                }
            }
            rows
        })
        .collect();
    par.sort_unstable_by(&mut rows, |a, b| a.place.cmp(&b.place));
    rows
}

/// lld's table: symbols in the order the objects name them, each with its
/// definer and then every other object naming it; only definitions that
/// stay global (not hidden or internal), or shared ones.
fn lld_table(par: &bald_par::Par, files: &[FileRef], dsos: &[&SharedObject], demangle: bool) -> Vec<u8> {
    use rayon::iter::ParallelIterator;
    let rows = lld_rows(par, files);
    let (names, ids) = file_names(files, dsos);
    let mut parts: Vec<Vec<u8>> = (par.chunks(&rows, 4096))
        .map(|rows| {
            // The last row to print each file.
            let mut seen = vec![usize::MAX; names.len()];
            let mut out = Vec::new();
            for (i, row) in rows.iter().enumerate() {
                let name = row.name;
                if row.local {
                    continue;
                }
                let shared = || dsos.iter().position(|dso| dso.definition(name).is_some());
                let Some(definer) = row.definer.map(|(index, _)| index).or_else(|| Some(files.len() + shared()?))
                else {
                    continue;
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
                for user in std::iter::once(row.place.0).chain(row.others.iter().copied()) {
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
        })
        .collect();
    parts.insert(0, HEADER.to_vec());
    bald_parallel_write::par_flatten(par, parts)
}

/// Keep a bounded batch of demangled names in flight. Emit the rows
/// in order, even when several workers prepare their labels.
fn visit_rows<T: Sync, D: Send>(
    par: &bald_par::Par,
    rows: &mut [T],
    demangle: bool,
    label: impl Fn(&T) -> D + Sync,
    mut emit: impl FnMut(usize, &mut T, D),
) {
    use rayon::iter::{IndexedParallelIterator, ParallelIterator};
    const BATCH: usize = 16_384;
    if !demangle || rows.len() < 2048 || rayon::current_num_threads() < 2 {
        for (i, row) in rows.iter_mut().enumerate() {
            let text = label(row);
            emit(i, row, text);
        }
        return;
    }
    let mut labels = Vec::new();
    for (batch, part) in rows.chunks_mut(BATCH).enumerate() {
        par.iter(&*part).map(&label).collect_into_vec(&mut labels);
        for (i, (row, text)) in part.iter_mut().zip(labels.drain(..)).enumerate() {
            emit(batch * BATCH + i, row, text);
        }
    }
}
