//! Passes over a script that only repeat what the pass before them did,
//! but for a few assignments.
use crate::{
    Evaluated,
    environment::{Environment, Value},
};
use bald_script_sections::{Command, SecCommand, Sections};
use rustc_hash::FxHashMap;
use std::collections::BTreeSet;

/// Bring `values` to where whole passes over the script would, for as many
/// passes as this returns, at most `limit`. Each of them changes a value, so
/// whole passes must go on from there to find that the script has settled.
///
/// `evaluated` is what the last pass did, in order. `env` is the environment
/// of the script: its `defined` holds the names that are not the script's
/// and its `values` are those from before the last pass.
///
/// A pass evaluates an assignment to what the pass before it did if the
/// names that it reads did not change since. So only assignments that read a
/// changed name are evaluated: in the same pass, if they come after the
/// assignment to it, else in the next one.
pub fn advance(
    env: &Environment<'_, '_>,
    evaluated: &[Evaluated<'_>],
    values: &mut FxHashMap<Vec<u8>, Value>,
    limit: usize,
    evaluate: impl Fn(&Evaluated<'_>, &Environment<'_, '_>) -> Option<Value>,
) -> usize {
    let name = |index: usize| evaluated[index].assign.name.as_bytes();
    let mut writers = FxHashMap::default();
    if (0..evaluated.len()).any(|index| writers.insert(name(index), index).is_some()) {
        return 0;
    }
    // A `--defsym` alias reads other names than its own.
    let aliased = |name: &[u8]| env.prepared.symbols.alternate_by_source.contains_key(name);
    // Every pass places the sections alike while no name that this depends on changes.
    let mut places = vec![false; evaluated.len()];
    for name in layout_reads(env.script) {
        if aliased(name) {
            return 0;
        }
        if let Some(&writer) = writers.get(name) {
            if env.values.get(name) != values.get(name) {
                return 0;
            }
            places[writer] = true;
        }
    }
    let mut reads = Vec::with_capacity(evaluated.len());
    let mut readers = vec![Vec::new(); evaluated.len()];
    for (reader, evaluated) in evaluated.iter().enumerate() {
        let mut names = vec![evaluated.assign.name.as_bytes()];
        evaluated.assign.expr.symbol_refs(&mut names);
        if names.iter().any(|name| aliased(name)) {
            return 0;
        }
        let mut read: Vec<usize> = names[1..].iter().filter_map(|name| writers.get(name).copied()).collect();
        read.sort_unstable();
        read.dedup();
        for &writer in &read {
            readers[writer].push(reader);
        }
        reads.push(read);
    }
    let mut succeeded: Vec<bool> = evaluated.iter().map(|evaluated| evaluated.succeeded).collect();
    let mut defined = env.defined.clone();
    let mut pending = BTreeSet::new();
    for (writer, readers) in readers.iter().enumerate() {
        if env.values.get(name(writer)) != values.get(name(writer)) {
            pending.extend(readers.iter().filter(|&&reader| reader <= writer));
        }
    }
    for pass in 0..limit {
        let mut next = BTreeSet::new();
        let mut changes = Vec::new();
        while let Some(index) = pending.pop_first() {
            for &writer in &reads[index] {
                if env.defined.contains(name(writer)) {
                } else if writer < index && succeeded[writer] {
                    defined.insert(name(writer).to_vec());
                } else {
                    defined.remove(name(writer));
                }
            }
            let Evaluated { dot, current, .. } = evaluated[index];
            let value = evaluate(&evaluated[index], &Environment { defined: &defined, values, dot, current, ..*env });
            let old = values.get(name(index)).copied();
            let changed = value.is_some() && value != old;
            if !changed && value.is_some() == succeeded[index] {
                continue;
            }
            if places[index] {
                for (index, old) in changes {
                    match old {
                        Some(old) => values.insert(name(index).to_vec(), old),
                        None => values.remove(name(index)),
                    };
                }
                return pass;
            }
            succeeded[index] = value.is_some();
            if let Some(value) = value.filter(|_| changed) {
                changes.push((index, old));
                values.insert(name(index).to_vec(), value);
            }
            for &reader in &readers[index] {
                if reader > index {
                    pending.insert(reader);
                } else if changed {
                    next.insert(reader);
                }
            }
        }
        if changes.is_empty() {
            return pass;
        }
        pending = next;
    }
    limit
}

/// The names that decide where a pass places sections and moves `.` to.
fn layout_reads(script: &Sections) -> Vec<&[u8]> {
    let mut names = Vec::new();
    for command in script.commands().iter() {
        match command {
            Command::Assign(assign) if assign.is_dot() => assign.expr.symbol_refs(&mut names),
            Command::Output(output) => {
                for expr in output.addr.iter().chain(&output.align).chain(&output.subalign) {
                    expr.symbol_refs(&mut names);
                }
                for body in &output.body {
                    if let SecCommand::Assign(assign) = body
                        && assign.is_dot()
                    {
                        assign.expr.symbol_refs(&mut names);
                    }
                }
            }
            Command::Assign(_) | Command::Assert(..) | Command::Discard(_) => {}
        }
    }
    names
}
