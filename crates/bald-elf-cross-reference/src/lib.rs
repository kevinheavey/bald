#![forbid(clippy::pub_use)]
use bald_dynamic::{DsoRefKind, SharedObject};
use bald_elf_abi::Sym;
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
    let used_name = |symbol: &Sym, name| {
        if symbol.is_undef() && !lld { rename.get(name).copied().unwrap_or(name) } else { name }
    };
    if !trace.is_empty() {
        print_trace(files, trace, used_name);
    }
    if !cref {
        return Vec::new();
    }
    if lld {
        return lld_table(par, files, dsos, demangle);
    }
    let (names, ids) = file_names(files, dsos);
    let mut table = GnuTable(by_shard(par, files, used_name, |uses| {
        let mut table: Shard = rustc_hash::FxHashMap::default();
        for (index, symbol, _, name) in uses {
            let entry = table.entry(Cow::Borrowed(name)).or_default();
            let file = ids[index];
            if symbol.is_undef() {
                append(&mut entry.references, file);
                continue;
            }
            let score = rank(symbol.binding(), symbol.st_shndx, symbol.st_size);
            if entry.winner.is_none_or(|(_, old)| score > old) {
                entry.winner = Some((file, score));
            }
            append(&mut entry.definitions, file);
        }
        vec![table]
    }));
    // GNU's kept DSOs also reference other providers; LLD's table is rooted
    // in regular-input uses. DT_NEEDED records are filenames, not symbols.
    for (&dso, &file) in dsos.iter().zip(&ids[files.len()..]) {
        for reference in &dso.refs {
            if reference.kind != DsoRefKind::Needed {
                append(&mut table.uses(Cow::Borrowed(reference.name)).references, file);
            }
        }
    }
    for (&dso, &file) in dsos.iter().zip(&ids[files.len()..]) {
        for (&name, &symbol) in dso.defs.iter(par) {
            let version_node =
                symbol.is_absolute() && symbol.version == Some(name) && symbol.value == 0 && symbol.size == 0;
            if !table.contains(name) && !version_node {
                continue;
            }
            append(&mut table.uses(Cow::Borrowed(name)).definitions, file);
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
                    append(&mut table.uses(Cow::Owned(alias)).definitions, file);
                }
            }
        }
    }
    let rows = sorted_rows(par, table.0, demangle);
    print_rows(par, &rows, |rows, out| {
        for (name, _, Uses { definitions, references, winner }) in rows {
            // The definition the link kept comes first.
            let kept = winner.and_then(|(file, _)| definitions.iter().position(|&at| at == file)).unwrap_or(0);
            let (before, from) = definitions.split_at(kept);
            let (kept, after) = from.split_at(from.len().min(1));
            let mut users = [kept, before, after, references].into_iter().flatten().copied();
            let Some(first) = users.next() else { continue };
            push_line(out, name, &names[first]);
            for file in users {
                push_line(out, b"", &names[file]);
            }
        }
    })
}

/// Say on stderr which objects define or use a traced symbol.
fn print_trace<'a>(files: &'a [FileRef], trace: &[String], used_name: impl Fn(&Sym, &'a [u8]) -> &'a [u8]) {
    let traced: rustc_hash::FxHashSet<&[u8]> = trace.iter().map(|s| s.as_bytes()).collect();
    for obj in files {
        for symbol in &obj.symbols[obj.first_global..] {
            let name = used_name(symbol, obj.sym_name(symbol));
            if !name.is_empty() && traced.contains(name) {
                let what = if symbol.is_undef() { "reference to" } else { "definition of" };
                let _ = writeln!(std::io::stderr(), "bald: {}: {what} {}", obj.name, String::from_utf8_lossy(name));
            }
        }
    }
}

const SHARDS: usize = 64;

fn shard_of(name: &[u8]) -> usize {
    use std::hash::BuildHasher;
    (rustc_hash::FxBuildHasher.hash_one(name) >> 32) as usize % SHARDS
}

type Shard<'a> = rustc_hash::FxHashMap<Cow<'a, [u8]>, Uses>;

/// GNU ld's table, by the shard of the name.
struct GnuTable<'a>(Vec<Shard<'a>>);

impl<'a> GnuTable<'a> {
    fn uses(&mut self, name: Cow<'a, [u8]>) -> &mut Uses {
        self.0[shard_of(&name)].entry(name).or_default()
    }
    fn contains(&self, name: &[u8]) -> bool {
        self.0[shard_of(name)].contains_key(name)
    }
}

/// One use of a global symbol: its object, itself, its index and its name.
type SymbolUse<'a> = (usize, &'a Sym, usize, &'a [u8]);

/// Give `collect` the uses of each shard's names in input order, and join
/// what it returns in the order of the shards.
fn by_shard<'a, T: Send>(
    par: &bald_par::Par,
    files: &'a [FileRef],
    used_name: impl Fn(&Sym, &'a [u8]) -> &'a [u8] + Sync,
    collect: impl Fn(&mut dyn Iterator<Item = SymbolUse<'a>>) -> Vec<T> + Sync,
) -> Vec<T> {
    use rayon::iter::{IndexedParallelIterator, ParallelIterator};
    // Each object's symbols and their names, by shard.
    let split: Vec<_> = (par.iter(files).with_max_len(8))
        .map(|obj| {
            let mut shards = vec![Vec::<(usize, &[u8])>::new(); SHARDS];
            for (at, symbol) in obj.symbols.iter().enumerate().skip(obj.first_global) {
                let name = used_name(symbol, obj.sym_name(symbol));
                if !name.is_empty() {
                    shards[shard_of(name)].push((at, name));
                }
            }
            shards
        })
        .collect();
    let shards: Vec<usize> = (0..SHARDS).collect();
    (par.iter(&shards).with_max_len(1))
        .flat_map_iter(|&shard| {
            collect(&mut files.iter().zip(&split).enumerate().flat_map(|(index, (obj, split))| {
                split[shard].iter().map(move |&(at, name)| (index, &obj.symbols[at], at, name))
            }))
        })
        .collect()
}

/// The names as the table prints them, any mangled spelling, and their uses.
type ShownRow<'a> = (Cow<'a, [u8]>, Option<Cow<'a, [u8]>>, Uses);

/// GNU ld sorts by the names it prints, which it demangles first.
fn sorted_rows<'a>(par: &bald_par::Par, shards: Vec<Shard<'a>>, demangle: bool) -> Vec<ShownRow<'a>> {
    use rayon::iter::ParallelIterator;
    fn shown<'a>(demangle: bool, (name, uses): (Cow<'a, [u8]>, Uses)) -> ShownRow<'a> {
        match demangle.then(|| bald_demangle::gnu(&name)).flatten() {
            Some(demangled) => (Cow::Owned(demangled.into_bytes()), Some(name), uses),
            None => (name, None, uses),
        }
    }
    let mut rows: Vec<ShownRow<'a>> = par
        .into_iter(shards)
        .flat_map_iter(|shard| shard.into_iter().map(move |entry| shown(demangle, entry)))
        .collect();
    par.sort_unstable_by(&mut rows, |a, b| (&a.0, &a.1).cmp(&(&b.0, &b.1)));
    rows
}

/// Print runs of rows in parallel, below the table's heading.
fn print_rows<T: Sync>(par: &bald_par::Par, rows: &[T], print: impl Fn(&[T], &mut Vec<u8>) + Sync) -> Vec<u8> {
    use rayon::iter::ParallelIterator;
    let mut parts: Vec<Vec<u8>> = (par.chunks(rows, 4096))
        .map(|rows| {
            let mut out = Vec::new();
            print(rows, &mut out);
            out
        })
        .collect();
    parts.insert(0, HEADER.to_vec());
    bald_parallel_write::par_flatten(par, parts)
}

/// Both linkers pad the symbol to 50 columns, with a space at least.
fn push_line(out: &mut Vec<u8>, symbol: &[u8], file: &[u8]) {
    out.extend_from_slice(symbol);
    out.resize(out.len() + 50usize.saturating_sub(symbol.len()).max(1), b' ');
    out.extend_from_slice(file);
    out.push(b'\n');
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
    let mut rows = by_shard(
        par,
        files,
        |_, name| name,
        |uses| {
            let mut rows: Vec<Row> = Vec::new();
            let mut table = rustc_hash::FxHashMap::default();
            for (index, symbol, at, name) in uses {
                let pos = *table.entry(name).or_insert_with(|| {
                    rows.push(Row { place: (index, at), name, local: false, definer: None, others: Vec::new() });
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
                if index != row.place.0 && row.others.last() != Some(&index) {
                    row.others.push(index);
                }
            }
            rows
        },
    );
    par.sort_unstable_by(&mut rows, |a, b| a.place.cmp(&b.place));
    rows
}

/// lld's table: symbols in the order the objects name them, each with its
/// definer and then every other object naming it; only definitions that
/// stay global (not hidden or internal), or shared ones.
fn lld_table(par: &bald_par::Par, files: &[FileRef], dsos: &[&SharedObject], demangle: bool) -> Vec<u8> {
    let rows = lld_rows(par, files);
    let (names, ids) = file_names(files, dsos);
    print_rows(par, &rows, |rows, out| {
        // The last row to print each file.
        let mut seen = vec![usize::MAX; names.len()];
        for (i, row) in rows.iter().enumerate() {
            let name = row.name;
            if row.local {
                continue;
            }
            let shared = || dsos.iter().position(|dso| dso.definition(name).is_some());
            let Some(definer) = row.definer.map(|(index, _)| index).or_else(|| Some(files.len() + shared()?)) else {
                continue;
            };
            let demangled = demangle.then(|| bald_demangle::llvm(name)).flatten();
            push_line(out, demangled.as_ref().map_or(name, |s| s.as_bytes()), &names[definer]);
            seen[ids[definer]] = i;
            // A per-file row number keeps this linear when every object uses
            // the same symbol. The definer may occur anywhere in that list.
            for user in std::iter::once(row.place.0).chain(row.others.iter().copied()) {
                let file = ids[user];
                if seen[file] != i {
                    seen[file] = i;
                    push_line(out, b"", &names[file]);
                }
            }
        }
    })
}
