//! `-why_live`: for each named symbol dead stripping kept, the chain of
//! references from a root that kept it, one indented line per step, as
//! Apple `ld` prints it.

use bald_macho_ids::AtomId;
use bald_macho_input::MachoObject;
use bald_macho_live_state::LiveSections;
use std::io::{Read as _, Write};

/// An object's path, and the name each of its atoms is known by.
type Described<'a> = (String, Vec<Option<&'a [u8]>>);

/// Write the report for `wanted` to `out`, given liveness that recorded
/// parents. A name nothing defines, or whose definition is dead, reports
/// nothing. A glob can match every symbol of a large program, so no part of
/// the report is kept.
pub fn report(
    objects: &[MachoObject],
    live: &LiveSections,
    wanted: &[String],
    out: &mut impl Write,
) -> std::io::Result<()> {
    // A chain cannot be longer than there are atoms; the bound guards
    // against a cycle in a malformed parent table.
    let atoms: usize = objects.iter().map(|object| object.sections.len()).sum();
    // Each `-why_live` value is a glob, as in LLD's `SymbolPatterns`; every
    // live symbol it matches is reported once, in pattern then input order.
    let mut reported = std::collections::HashSet::new();
    // Each object's path and atom names, from its first line on.
    let mut described: Vec<Option<Described>> = vec![None; objects.len()];
    for pattern in wanted {
        for (mut atom, name) in definitions(objects, live, pattern.as_bytes()) {
            if !reported.insert((atom, name)) {
                continue;
            }
            let mut depth = 0;
            loop {
                let index = atom.object().index();
                let (path, names) = described[index]
                    .get_or_insert_with(|| (display_path(&objects[index].name), atom_names(&objects[index])));
                let label = if depth == 0 { name } else { names[atom.section().index()].unwrap_or(name) };
                // A format width tops out at u16::MAX; a chain can go deeper.
                std::io::copy(&mut std::io::repeat(b' ').take(depth as u64 * 2), out)?;
                writeln!(out, "{} from {path}", String::from_utf8_lossy(label))?;
                depth += 1;
                match live.parent(atom) {
                    Some(parent) if depth <= atoms => atom = parent,
                    _ => break,
                }
            }
        }
    }
    Ok(())
}

/// The live atoms of the section symbols `pattern` matches, with their names.
fn definitions<'a>(objects: &'a [MachoObject], live: &LiveSections, pattern: &[u8]) -> Vec<(AtomId, &'a [u8])> {
    let mut found = Vec::new();
    for (object_index, object) in objects.iter().enumerate() {
        for (index, symbol) in object.symbols.iter().enumerate() {
            let defined = !symbol.is_stab() && symbol.is_defined_sect();
            let name = object.sym_name(symbol);
            if !defined || !(name == pattern || bald_symbol_pattern::matches_glob_bytes(pattern, name)) {
                continue;
            }
            let atom = AtomId::from_indices_unchecked(object_index, object.sym_sect[index].index());
            if live.get(atom).unwrap_or(false) {
                found.push((atom, name));
            }
        }
    }
    found
}

/// The name each atom is known by: its first external symbol, else its
/// first named one.
fn atom_names<'a>(object: &'a MachoObject) -> Vec<Option<&'a [u8]>> {
    let mut names = vec![None; object.sections.len()];
    for external in [true, false] {
        for (symbol, section) in object.symbols.iter().zip(&object.sym_sect) {
            let name = object.sym_name(symbol);
            if !symbol.is_stab()
                && symbol.is_defined_sect()
                && symbol.is_ext() == external
                && !name.is_empty()
                && let Some(known) = names.get_mut(section.index())
            {
                known.get_or_insert(name);
            }
        }
    }
    names
}

/// A plain file's absolute path, as Apple `ld` prints it; an archive member
/// as Bald names it.
fn display_path(name: &str) -> String {
    std::fs::canonicalize(name).map_or_else(|_| name.to_string(), |path| path.display().to_string())
}
