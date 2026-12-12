//! Retain winner coordinates, not symbol geometry or unrelated type tables.
use bald_relink_reuse::{Key, Session};
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_object::object::Object;
use bald_wasm_options::Options;
use bald_wasm_resolution::link::same_function_type;
use std::collections::BTreeMap;
type Ref = (usize, usize);
type Rows = (Vec<Ref>, Vec<(Ref, Ref)>);
struct Proof<'batch, 'a> {
    objects: &'batch [Object<'a>],
    key: [u8; 16],
    symbols: Vec<Vec<usize>>,
}
impl Proof<'_, '_> {
    fn current(&self, (object, ordinal): Ref) -> Option<Ref> {
        Some((object, *self.symbols.get(object)?.get(ordinal)?))
    }
    fn ordinal(&self, (object, symbol): Ref) -> Option<Ref> {
        Some((object, self.symbols.get(object)?.binary_search(&symbol).ok()?))
    }
}
fn proof<'batch, 'a>(
    objects: &'batch [Object<'a>],
    active: &[bool],
    opts: &Options,
    generated: &[usize],
    bitcode: impl Iterator<Item = impl AsRef<str>>,
) -> Option<Proof<'batch, 'a>> {
    if objects.len() != active.len() {
        return None;
    }
    let mut key = Key::with_capacity(192);
    key.bytes(b"wasm-definition-winners");
    for flag in [opts.allow_multiple_definition, opts.no_inhibit_exec, opts.relocatable()] {
        key.word(flag as u64);
    }
    key.word(generated.len() as u64);
    for &object in generated {
        key.word(object as u64);
    }
    let mut bitcode: Vec<_> = bitcode.map(|name| name.as_ref().to_owned()).collect();
    bitcode.sort();
    key.word(bitcode.len() as u64);
    for name in bitcode {
        key.compact_bytes(name.as_bytes());
    }
    key.word(objects.len() as u64);
    let mut symbols = Vec::with_capacity(objects.len());
    for (object, &active) in objects.iter().zip(active) {
        key.word(active as u64);
        let selected: Vec<_> = object
            .symbols
            .iter()
            .enumerate()
            .filter(|(_, s)| active && !s.undefined() && !s.local() && s.kind != 3 && !object.discarded(s))
            .map(|(index, _)| index)
            .collect();
        key.word(selected.len() as u64);
        for &index in &selected {
            let symbol = &object.symbols[index];
            key.compact_bytes(symbol.name.as_bytes());
            key.word(u64::from(symbol.kind) | (u64::from(symbol.flags & 3) << 8));
        }
        symbols.push(selected);
    }
    Some(Proof { objects, key: key.finish(), symbols })
}
fn load<'a>(session: &Session, proof: &Proof<'_, 'a>) -> Option<Definitions<'a>> {
    let objects = proof.objects;
    let bytes = session.probe_plan(bald_relink_reuse::PlanPhase::Definitions, proof.key)?;
    let (winners, comparisons): Rows = serde_json::from_slice(&bytes).ok()?;
    // A successful ordinary selection compared only colliding function names.
    // Recheck those relations against current recursive types. Unique and local
    // function signatures are not dependencies of definition precedence.
    for (a, b) in comparisons {
        if !same_function_type(objects, proof.current(a)?, proof.current(b)?).ok()? {
            return None;
        }
    }
    let mut defs = Definitions::with_capacity(winners.len());
    for reference in winners {
        let current = proof.current(reference)?;
        let symbol = objects.get(current.0)?.symbols.get(current.1)?;
        if defs.insert(symbol.name, current).is_some() {
            return None;
        }
    }
    session.accept_plan(bald_relink_reuse::PlanPhase::Definitions, proof.key, bytes);
    Some(defs)
}
fn record(session: &Session, proof: &Proof<'_, '_>, defs: &Definitions<'_>) {
    let objects = proof.objects;
    let mut winners = Vec::new();
    let mut comparisons = Vec::new();
    for (oi, symbols) in proof.symbols.iter().enumerate() {
        for (ordinal, &si) in symbols.iter().enumerate() {
            let symbol = &objects[oi].symbols[si];
            let Some(&winner) = defs.get(symbol.name) else {
                return;
            };
            if winner == (oi, si) {
                winners.push((oi, ordinal));
            } else if symbol.kind == 0 {
                let Some(winner) = proof.ordinal(winner) else {
                    return;
                };
                comparisons.push(((oi, ordinal), winner));
            }
        }
    }
    if let Ok(bytes) = serde_json::to_vec(&(winners, comparisons)) {
        session.record(proof.key, &bytes);
    }
}

type Selection<'a, V> = (Definitions<'a>, BTreeMap<String, V>);

/// Replay uses the exact objects fingerprinted by the proof. Only a fresh
/// selection with no new diagnostics or variants may populate this cache.
#[inline]
pub fn select<'a, V, E>(
    objects: &[Object<'a>],
    active: &[bool],
    opts: &Options,
    generated: &[usize],
    bitcode: impl Iterator<Item = impl AsRef<str>>,
    warnings: &mut Vec<String>,
    fresh: impl FnOnce(&[Object<'a>], &mut Vec<String>) -> Result<Selection<'a, V>, E>,
) -> Result<Selection<'a, V>, E> {
    let Some(session) = opts.replan.as_deref() else {
        return fresh(objects, warnings);
    };
    let Some(proof) = proof(objects, active, opts, generated, bitcode) else {
        return fresh(objects, warnings);
    };
    if let Some(defs) = load(session, &proof) {
        return Ok((defs, BTreeMap::new()));
    }
    let before = warnings.len();
    let result = fresh(proof.objects, warnings)?;
    if replayable(before, warnings, &result.1) {
        record(session, &proof, &result.0);
    }
    Ok(result)
}

#[inline]
fn replayable<V>(before: usize, warnings: &[String], variants: &BTreeMap<String, V>) -> bool {
    variants.is_empty() && warnings.len() == before
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_wasm_object::object::Symbol;
    #[test]
    fn warning_and_variant_results_must_be_recomputed() {
        let mut warnings = vec![String::from("preexisting")];
        let mut variants = BTreeMap::new();
        assert!(replayable(1, &warnings, &variants));
        warnings.push("new".into());
        assert!(!replayable(1, &warnings, &variants));
        variants.insert("winner".into(), ());
        assert!(!replayable(2, &warnings, &variants));
    }
    #[test]
    fn a_proof_keeps_its_own_ordered_slice_and_selected_symbol_ordinals() {
        let object = |name| {
            let mut object = Object::default();
            let mut s = Symbol { kind: 1, flags: 2, index: 0, offset: 0, size: 0, alignment: 0, name };
            object.symbols.push(s.clone());
            s.flags = 0;
            object.symbols.push(s);
            object
        };
        let a = [object("x"), object("y")];
        let b = [object("y"), object("x")];
        let opts = Options::default();
        let key = |batch| proof(batch, &[true, true], &opts, &[], std::iter::empty::<&str>()).unwrap();
        let x = key(&a);
        let y = key(&b);
        assert_ne!(x.key, y.key);
        assert!(std::ptr::eq(x.objects, &a[..]));
        assert_eq!(x.current((0, 0)), Some((0, 1)));
        assert_eq!(x.current((0, 1)), None);
        assert_eq!(x.ordinal((0, 0)), None);
        assert_eq!(x.ordinal((0, 1)), Some((0, 0)));
    }
}
