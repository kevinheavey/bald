//! Canonical alias definitions before GC, exports and resolution consume them.
use anyhow::Result;
use rustc_hash::{FxHashMap, FxHashSet};

/// Whether `name` is weak, through the aliases it names: `Some(false)` once
/// any source is strong, `None` on a cycle with no definition. Iterative,
/// as an alias chain from an object's N_INDR symbols or `-alias_list` can
/// be tens of thousands deep.
fn weak<'a>(
    name: &'a str,
    edges: &FxHashMap<&'a str, Vec<&'a str>>,
    definition: &impl Fn(&str) -> Option<bool>,
    memo: &mut FxHashMap<&'a str, bool>,
    active: &mut FxHashSet<&'a str>,
) -> Option<bool> {
    // Settles `name` at once, or opens a frame starting from its own definition.
    let enter = |name: &'a str,
                 memo: &mut FxHashMap<&'a str, bool>,
                 active: &mut FxHashSet<&'a str>|
     -> Result<Option<bool>, Option<bool>> {
        if let Some(&value) = memo.get(name) {
            return Ok(Some(value));
        }
        let original = definition(name);
        if original == Some(false) {
            memo.insert(name, false);
            return Ok(Some(false));
        }
        if !active.insert(name) {
            return Ok(None);
        }
        Err(original)
    };
    // A source's answer folded into its alias's frame: (name, answer, next source).
    let fold = |frame: &mut (&'a str, Option<bool>, usize), answer: Option<bool>| match answer {
        Some(false) => (frame.1, frame.2) = (Some(false), usize::MAX),
        Some(true) => {
            frame.1.get_or_insert(true);
        }
        None => {}
    };
    let mut stack = match enter(name, memo, active) {
        Ok(answer) => return answer,
        Err(original) => vec![(name, original, 0)],
    };
    loop {
        let frame = stack.last_mut().expect("an open frame");
        if let Some(&source) = edges.get(frame.0).and_then(|sources| sources.get(frame.2)) {
            frame.2 += 1;
            match enter(source, memo, active) {
                Ok(answer) => fold(frame, answer),
                Err(original) => stack.push((source, original, 0)),
            }
            continue;
        }
        let (name, answer, _) = stack.pop().expect("an open frame");
        active.remove(name);
        if let Some(value) = answer {
            memo.insert(name, value);
        }
        match stack.last_mut() {
            Some(parent) => fold(parent, answer),
            None => return answer,
        }
    }
}

/// Weak definitions coalesce in encounter order; a strong definition replaces
/// a weak one. Keep one edge for every alias, so all downstream consumers agree.
pub fn select(
    aliases: &[(String, String)],
    positions: &[usize],
    definition: impl Fn(&str) -> Option<(bool, usize)>,
    demangle: bool,
) -> Result<Vec<usize>> {
    let mut edges: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
    for (real, alias) in aliases {
        edges.entry(alias).or_default().push(real);
    }
    let mut memo = FxHashMap::default();
    let mut active = FxHashSet::default();
    let mut chosen: FxHashMap<&str, (usize, bool)> = FxHashMap::default();
    let strength = |name: &str| definition(name).map(|(weak, _)| weak);
    for (index, (real, alias)) in aliases.iter().enumerate() {
        let incoming = weak(real, &edges, &strength, &mut memo, &mut active).unwrap_or(false);
        if let Some(&(_, old)) = chosen.get(alias.as_str()) {
            if !old && !incoming {
                return Err(bald_error::resolution(format!(
                    "duplicate symbol: {}",
                    bald_macho_names::diagnostic_symbol(alias.as_bytes(), demangle)
                )));
            }
            if incoming {
                continue;
            }
        } else if let Some((old, position)) = definition(alias) {
            if !old && !incoming {
                return Err(bald_error::resolution(format!(
                    "duplicate symbol: {}",
                    bald_macho_names::diagnostic_symbol(alias.as_bytes(), demangle)
                )));
            }
            if !old || incoming && position <= positions[index] {
                continue;
            }
        }
        chosen.insert(alias, (index, incoming));
    }
    let mut result: Vec<_> = chosen.into_values().map(|(index, _)| index).collect();
    result.sort_unstable();
    Ok(result)
}
