//! The checking build's comparison: every named global row's canonical
//! definition against the definition today's resolution chose for it.
use crate::{NONE, SymbolDb};
use bald_input_types::{FileRef, InputSymbolId};
use bald_resolve_types::{Definition, RANK_UNDEF};

/// What today's resolution chose for one row.
pub struct Chosen {
    pub def: Definition,
    pub rank: u8,
}

/// The rows whose canonical definition differs from `chosen`'s, each as a
/// line naming the row, the expected and the found definition.
pub fn mismatches(
    db: &SymbolDb,
    files: &[FileRef<'_>],
    chosen: impl Fn(usize, usize) -> Option<Chosen>,
    limit: usize,
) -> (usize, usize, Vec<String>) {
    let (mut checked, mut wrong, mut lines) = (0usize, 0usize, Vec::new());
    for (file_idx, file) in files.iter().enumerate() {
        let base = db.bases[file_idx] as usize;
        for (row, m) in file.gsym_meta_all().iter().enumerate() {
            if m.len == 0 {
                continue;
            }
            let Some(today) = chosen(file_idx, row) else {
                continue;
            };
            checked += 1;
            let found = db.canonical[base + row];
            let agrees = match found {
                NONE => false,
                id if db.is_undefined(id) => today.rank == RANK_UNDEF,
                id => {
                    let (winner_file, winner_row) = db.locate(id);
                    let winner = &files[winner_file];
                    let symbol = winner.first_global + winner_row;
                    if winner.symbols[symbol].is_common() {
                        matches!(today.def, Definition::Common { .. })
                    } else {
                        today.rank != RANK_UNDEF
                            && matches!(today.def, Definition::Section(section)
                                if section == InputSymbolId::from_usize_unchecked(winner_file, symbol))
                    }
                }
            };
            if agrees {
                continue;
            }
            wrong += 1;
            if lines.len() < limit {
                let symbol = &file.symbols[file.first_global + row];
                let start = symbol.st_name as usize;
                let name = file.strtab.get(start..start + m.len as usize).unwrap_or(b"?");
                let found = match found {
                    NONE => "none".to_string(),
                    id if db.is_undefined(id) => "undefined".to_string(),
                    id => {
                        let (f, r) = db.locate(id);
                        format!("{}#{}", files[f].name, files[f].first_global + r)
                    }
                };
                let today = match today.def {
                    _ if today.rank == RANK_UNDEF => "undefined".to_string(),
                    Definition::Section(section) => {
                        format!("{}#{}", files[section.file.index()].name, section.sym.index())
                    }
                    other @ (Definition::Common { .. }
                    | Definition::LinkerDefined
                    | Definition::Absolute { .. }
                    | Definition::WeakUndef
                    | Definition::DeferredUndef
                    | Definition::Dynamic { .. }
                    | Definition::DiscardedCommon { .. }) => format!("{other:?}"),
                };
                lines.push(format!(
                    "{} in {}#{}: today {today}, symbol db {found}",
                    String::from_utf8_lossy(name),
                    file.name,
                    file.first_global + row
                ));
            }
        }
    }
    (checked, wrong, lines)
}

/// Resolve again with the symbol db and panic, naming the first rows, if
/// any canonical definition differs from `mid`'s.
pub fn verify(
    files: &[FileRef<'_>],
    discarded: &[Option<Vec<bool>>],
    mid: &bald_resolve_shards::ResolveMid<'_>,
    policy: crate::Policy,
) {
    let started = std::time::Instant::now();
    let db = crate::build(files, discarded, policy);
    let took = started.elapsed();
    let (checked, wrong, lines) = mismatches(
        &db,
        files,
        |file, row| {
            let global = &mid.globals[mid.file_globals[file].get(row)?.index()];
            Some(Chosen { def: global.def(), rank: global.rank() })
        },
        20,
    );
    assert!(wrong == 0, "symbol db differs from resolution on {wrong} of {checked} rows:\n{}", lines.join("\n"));
    // The db names rows as the walk does: one canonical row per global.
    let mut by_global: std::collections::HashMap<u32, u32> = std::collections::HashMap::new();
    let mut by_canonical: std::collections::HashMap<u32, u32> = std::collections::HashMap::new();
    for (file_idx, file) in files.iter().enumerate() {
        let base = db.bases[file_idx] as usize;
        for (row, m) in file.gsym_meta_all().iter().enumerate() {
            let Some(global) = mid.file_globals[file_idx].get(row).filter(|_| m.len != 0) else { continue };
            let (global, found) = (global.get(), db.canonical[base + row]);
            let paired = *by_global.entry(global).or_insert(found);
            let back = *by_canonical.entry(found).or_insert(global);
            assert!(
                paired == found && back == global,
                "symbol db names {}#{} apart from resolution: global {global} has rows {paired} and {found}, row {found} globals {back} and {global}",
                file.name,
                file.first_global + row
            );
        }
    }
    eprintln!(
        "bald: symbol db: built in {took:?}, {} global rows, {} names, {checked} named rows checked, {} with alternatives, {} undefined, {} flagged",
        db.canonical.len(),
        mid.globals.len(),
        db.alternatives,
        db.undefined_names,
        db.flagged.iter().map(|bits| bits.count_ones() as usize).sum::<usize>()
    );
}
