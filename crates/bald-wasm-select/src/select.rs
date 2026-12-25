use crate::{
    Options,
    object::{Object, Symbol},
};
use anyhow::{Result, ensure};
use bald_input_archive::display_name as member;
use bald_wasm_binary::Ref;
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_object::object::ComdatKind;
use bald_wasm_resolution::link::same_function_type;
use hashbrown::{HashMap, HashSet};
use std::collections::BTreeMap;
use std::ops::ControlFlow;

/// The bitcode file behind each symbol of a compiled object: the first that
/// refers to an undefined one, or the only one that defines it.
pub fn origins<'a>(lto: &bald_wasm_lto::lto::Lto<'_>, object: &Object<'a>) -> HashMap<&'a str, String> {
    let symbols = object.symbols.iter().filter(|s| !s.local() && s.kind != 3);
    let mut found: HashMap<&[u8], (bool, Option<&str>)> =
        symbols.clone().map(|s| (s.name.as_bytes(), (s.undefined(), None))).collect();
    for (file, names) in lto.named_inputs() {
        for (name, flags) in names {
            if let Some((undefined, first)) = found.get_mut(name.as_ref())
                && *undefined == matches!(flags & 0x700, 0x400 | 0x500)
            {
                // Several definitions, of which LTO kept one: name none.
                *first = Some(if first.is_some() && !*undefined { "" } else { first.unwrap_or(file) });
            }
        }
    }
    symbols
        .filter_map(|s| Some((s.name, found[s.name.as_bytes()].1.filter(|file| !file.is_empty())?.to_owned())))
        .collect()
}

/// Revisit only groups whose selection changed in the archive replay.
pub fn reselect_comdats(
    objects: &mut [Object<'_>],
    active: &[bool],
    parse: &bald_wasm_load_order_types::ParseOrder,
) -> bool {
    // Select COMDATs in wasm-ld's parse order. Only objects whose selection
    // changes are revisited; a selected group's first entry is kept.
    let mut selected = HashSet::new();
    let mut changed = false;
    for &index in parse.comdats() {
        let o = &objects[index];
        if !active[index] {
            continue;
        }
        let mut discarded = HashSet::new();
        let mut differs = false;
        for group in &o.comdats {
            let discard = o.rejected_comdats.contains(group.name) || !selected.insert(group.name);
            if discard {
                discarded.insert(group.name);
            }
            differs |= o.comdat_discarded(group).is_some_and(|old| old != discard);
        }
        if differs {
            select_comdats(&mut objects[index..=index], &active[index..=index], &mut discarded);
            changed = true;
        }
    }
    changed
}

pub fn select_comdats<'a>(objects: &mut [Object<'a>], active: &[bool], selected: &mut HashSet<&'a str>) {
    for (o, _) in objects.iter_mut().zip(active).filter(|(_, active)| **active) {
        if o.comdats.is_empty() {
            continue;
        }
        for c in o
            .code
            .iter_mut()
            .chain(o.data.iter_mut())
            .chain(o.defined_globals.iter_mut())
            .chain(o.custom.iter_mut().map(|custom| &mut custom.chunk))
        {
            c.discarded = false;
        }
        o.discarded_tags.fill(false);
        for group in &o.comdats {
            let discard = o.rejected_comdats.contains(group.name) || !selected.insert(group.name);
            for &(kind, index) in &group.entries {
                let chunk = match kind {
                    ComdatKind::Data => &mut o.data[index as usize],
                    ComdatKind::Function => &mut o.code[index as usize - o.imports.len()],
                    ComdatKind::Global => &mut o.defined_globals[index as usize - o.globals.len()],
                    ComdatKind::Tag => {
                        o.discarded_tags[index as usize - o.tag_imports.len()] = discard;
                        continue;
                    }
                    // Linker metadata sections (name, producers, ...) are not
                    // input chunks and have nothing to discard.
                    ComdatKind::Custom => match o.custom_at(index as usize) {
                        Some(at) => &mut o.custom[at].chunk,
                        None => continue,
                    },
                };
                (chunk.grouped, chunk.discarded) = (true, discard);
            }
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn definitions<'a>(
    par: &bald_par::Par,
    objects: &[Object<'a>],
    active: &[bool],
    opts: &Options,
    warnings: &mut Vec<String>,
    lto: &crate::lto::Lto,
    pool: Option<&rayon::ThreadPool>,
    suspensions: &[(usize, usize, usize)],
    bitcode_positions: &[(usize, usize)],
    replayed: bald_wasm_ir_positions::Replayed<'_>,
) -> Result<(Definitions<'a>, BTreeMap<String, crate::variants::Resolution>)> {
    // Empty unless LTO compiled a definition of another type than a native
    // reference (see `variants::ir_mismatches`).
    let wrapped_ir = crate::variants::ir_mismatches(objects, active, &lto.generated)?;
    if let Some(pool) = pool.filter(|pool| {
        wrapped_ir.is_empty()
            && pool.current_num_threads() > 1
            && !opts.relocatable()
            && objects.iter().map(|o| o.symbols.len()).sum::<usize>() >= 16 * 1024
    }) && let Some(defs) =
        { parallel_definitions(par, objects, active, opts, (&lto.winning_bitcode, &lto.generated), pool) }
    {
        return Ok((defs, BTreeMap::new()));
    }
    // Ordinary definitions can be selected while proving that their function
    // signatures agree. Avoid building another full name table just to find
    // that there are no variants. Exceptional inputs retain the variant pass
    // first, including its precedence over ordinary duplicate diagnostics.
    if wrapped_ir.is_empty()
        && let ControlFlow::Continue(defs) =
            select_definitions(objects, active, opts, warnings, lto, Pass::Ordinary(()))?
    {
        return Ok((defs, BTreeMap::new()));
    }
    // wasm-ld meets a prevailing IR definition where its bitcode file is,
    // past what earlier symbols of that file extracted.
    let ir = bald_wasm_ir_positions::IrPositions::new(lto, bitcode_positions, replayed);
    let variants = crate::variants::analyze(
        objects,
        active,
        opts,
        warnings,
        suspensions,
        crate::variants::Bitcode {
            position: &|name| ir.position(name),
            holder: &|name| ir.holder(name),
            reference: &|name| ir.reference(name),
            generated: &lto.generated,
        },
        &wrapped_ir,
    )?;
    let pass = Pass::<std::convert::Infallible>::Resolved(&variants);
    let defs = match select_definitions(objects, active, opts, warnings, lto, pass)? {
        ControlFlow::Continue(defs) => defs,
        ControlFlow::Break(never) => match never {},
    };
    Ok((defs, variants))
}

// Ordinary selection has no diagnostic side effects. Exceptional conflicts
// retry the ordered variant/diagnostic pass after all workers finish.
fn ordinary_winner(
    objects: &[Object<'_>],
    opts: &Options,
    bitcode: (&HashSet<String>, &[usize]),
    old: Ref,
    new: Ref,
) -> Option<Ref> {
    let prev = &objects[old.0].symbols[old.1];
    let symbol = &objects[new.0].symbols[new.1];
    if prev.kind != symbol.kind || (symbol.kind == 0 && !same_function_type(objects, old, new).unwrap_or(false)) {
        return None;
    }
    if bitcode.0.contains(symbol.name) {
        let new_lto = bitcode.1.contains(&new.0);
        let old_lto = bitcode.1.contains(&old.0);
        if new_lto != old_lto {
            return Some(if new_lto { new } else { old });
        }
    }
    if !prev.weak() && !symbol.weak() && !prev.common() && !symbol.common() && !opts.allow_multiple_definition {
        return None;
    }
    Some(if rank(symbol) > rank(prev) { new } else { old })
}

/// As in wasm-ld, a definition met first keeps its name against an equally
/// strong one listed before it: one in a member that its own object, still
/// being parsed, extracted (see load_order::Order::first_definitions).
pub fn keep_first_definitions<'a>(
    objects: &[Object<'a>],
    lto: &crate::lto::Lto,
    defs: &mut Definitions<'a>,
    first: &[Ref],
) {
    for &r in first {
        let symbol = &objects[r.0].symbols[r.1];
        let Some(&current) = defs.get(symbol.name) else {
            continue;
        };
        let other = &objects[current.0].symbols[current.1];
        if current != r
            && other.kind == symbol.kind
            && rank(symbol) >= rank(other)
            && !objects[r.0].discarded(symbol)
            && !lto.winning_bitcode.contains(symbol.name)
            && (symbol.kind != 0 || same_function_type(objects, r, current).unwrap_or(false))
        {
            defs.insert(symbol.name, r);
        }
    }
}

/// Definition strength: weak < common < strong.
fn rank(s: &Symbol) -> u8 {
    if s.weak() {
        0
    } else if s.common() {
        1
    } else {
        2
    }
}

// Archive closure supplies the same definitions in input order as the final
// selection pass. Reuse its name IDs, but defer all exceptional diagnostics to
// the full pass so signature conflicts keep their diagnostic precedence.
pub fn record_definition<'a>(
    slots: &mut Vec<Option<(&'a str, Ref)>>,
    id: usize,
    objects: &[Object<'a>],
    opts: &Options,
    lto: &crate::lto::Lto,
    new: Ref,
) -> Option<()> {
    if objects[new.0].discarded(&objects[new.0].symbols[new.1]) {
        return Some(());
    }
    if slots.len() <= id {
        slots.resize(id + 1, None);
    }
    match &mut slots[id] {
        Some((_, old)) => {
            *old = ordinary_winner(objects, opts, (&lto.winning_bitcode, &lto.generated), *old, new)?;
        }
        slot @ None => *slot = Some((objects[new.0].symbols[new.1].name, new)),
    }
    Some(())
}

fn parallel_definitions<'a>(
    par: &bald_par::Par,
    objects: &[Object<'a>],
    active: &[bool],
    opts: &Options,
    bitcode: (&HashSet<String>, &[usize]),
    pool: &rayon::ThreadPool,
) -> Option<Definitions<'a>> {
    use rayon::prelude::*;
    use std::hash::BuildHasher;
    let hasher = hashbrown::DefaultHashBuilder::default();
    let count = pool.current_num_threads().next_power_of_two().min(32) * 2;
    let shards = crate::definitions::ShardCount::new(count)?;
    let jobs: Vec<_> = objects
        .iter()
        .enumerate()
        .filter(|(oi, _)| active[*oi])
        .flat_map(|(oi, object)| {
            object.symbols.chunks(8192).enumerate().map(move |(chunk, symbols)| (oi, chunk * 8192, symbols))
        })
        .collect();
    // Amortize hash buckets across adjacent small objects. One bucket set
    // per object otherwise creates thousands of tiny allocations. Keep each
    // group's input order, so canonical keys and duplicate winners are stable.
    let mut groups = Vec::new();
    let mut begin = 0;
    let mut size = 0;
    for (index, (_, _, symbols)) in jobs.iter().enumerate() {
        size += symbols.len();
        if size >= 4096 {
            groups.push(&jobs[begin..=index]);
            begin = index + 1;
            size = 0;
        }
    }
    if begin != jobs.len() {
        groups.push(&jobs[begin..]);
    }
    par.install_in(pool, |par| {
        let pending: Vec<Vec<Vec<(u64, Ref)>>> = par
            .into_iter(groups)
            .map(|group| {
                let size: usize = group.iter().map(|(_, _, symbols)| symbols.len()).sum();
                let mut buckets: Vec<_> = (0..count).map(|_| Vec::with_capacity(size.div_ceil(count) + 16)).collect();
                for &(oi, start, symbols) in group {
                    for (offset, symbol) in symbols.iter().enumerate() {
                        if symbol.undefined() || symbol.local() || symbol.kind == 3 || objects[oi].discarded(symbol) {
                            continue;
                        }
                        let hash = hasher.hash_one(symbol.name);
                        buckets[shards.bucket(hash)].push((hash, (oi, start + offset)));
                    }
                }
                buckets
            })
            .collect();
        let tables: Vec<_> = par
            .into_iter(0..count)
            .map(|bucket| {
                let capacity = pending.iter().map(|job| job[bucket].len()).sum();
                let mut table = HashMap::with_capacity_and_hasher(capacity, hasher);
                for job in &pending {
                    for &(hash, r) in &job[bucket] {
                        let name = objects[r.0].symbols[r.1].name;
                        match table.raw_entry_mut().from_key_hashed_nocheck(hash, name) {
                            hashbrown::hash_map::RawEntryMut::Occupied(mut entry) => {
                                let winner = ordinary_winner(objects, opts, bitcode, *entry.get(), r)?;
                                entry.insert(winner);
                            }
                            hashbrown::hash_map::RawEntryMut::Vacant(entry) => {
                                entry.insert_hashed_nocheck(hash, name, r);
                            }
                        }
                    }
                }
                Some(table)
            })
            .collect();
        let tables = tables.into_iter().collect::<Option<Vec<_>>>()?;
        shards.finish(hasher, tables)
    })
}

// Only the ordinary pass carries a token authorizing a retry.
#[derive(Clone, Copy)]
enum Pass<'v, Retry> {
    Ordinary(Retry),
    Resolved(&'v BTreeMap<String, crate::variants::Resolution>),
}

fn select_definitions<'a, Retry: Copy>(
    objects: &[Object<'a>],
    active: &[bool],
    opts: &Options,
    warnings: &mut Vec<String>,
    lto: &crate::lto::Lto,
    pass: Pass<'_, Retry>,
) -> Result<ControlFlow<Retry, Definitions<'a>>> {
    // Large tables otherwise repeatedly rehash long names while growing.
    // Count eligible definitions, not all symbols (Rust has many locals and
    // declarations). Small inputs retain the single-pass allocation policy.
    let mut defs = if objects.iter().map(|o| o.symbols.len()).sum::<usize>() >= 16 * 1024 {
        let count = objects
            .iter()
            .enumerate()
            .filter(|(i, _)| active[*i])
            .map(|(_, o)| {
                o.symbols.iter().filter(|s| !s.undefined() && !s.local() && s.kind != 3 && !o.discarded(s)).count()
            })
            .sum();
        Definitions::with_capacity(count)
    } else {
        Definitions::new()
    };
    let mut duplicates = Vec::new();
    for (oi, o) in objects.iter().enumerate().filter(|(i, _)| active[*i]) {
        for (si, s) in
            o.symbols.iter().enumerate().filter(|(_, s)| !s.undefined() && !s.local() && s.kind != 3 && !o.discarded(s))
        {
            let variant = match pass {
                Pass::Resolved(variants) if s.kind == 0 => variants.get(s.name),
                Pass::Ordinary(_) | Pass::Resolved(_) => None,
            };
            let mut entry = match defs.entry(s.name) {
                hashbrown::hash_map::Entry::Occupied(entry) => entry,
                hashbrown::hash_map::Entry::Vacant(entry) => {
                    entry.insert(variant.map_or((oi, si), |v| v.selected));
                    continue;
                }
            };
            let (pi, ps) = *entry.get();
            let prev = &objects[pi].symbols[ps];
            if let Pass::Ordinary(retry) = pass {
                let Some(winner) =
                    ordinary_winner(objects, opts, (&lto.winning_bitcode, &lto.generated), (pi, ps), (oi, si))
                else {
                    return Ok(ControlFlow::Break(retry));
                };
                entry.insert(winner);
                continue;
            }
            if prev.kind != s.kind {
                return Err(bald_wasm_resolution::link::kind_mismatch(objects, (pi, ps), (oi, si)));
            }
            if let Some(variant) = variant {
                entry.insert(variant.selected);
                continue;
            }
            if lto.winning_bitcode.contains(s.name) {
                let new_lto = lto.generated.contains(&oi);
                let old_lto = lto.generated.contains(&pi);
                if new_lto != old_lto {
                    if new_lto {
                        entry.insert((oi, si));
                    }
                    continue;
                }
            }
            let duplicate = !prev.weak() && !s.weak() && !prev.common() && !s.common();
            if duplicate && !opts.allow_multiple_definition {
                // Like wasm-ld, name the symbol demangled unless --no-demangle.
                let message = format!(
                    "duplicate symbol {} in {} and {}",
                    bald_args_diagnostics::symbol_name(s.name.as_bytes(), opts.diagnostics.demangle, true),
                    member(&objects[pi].name),
                    member(&o.name)
                );
                if opts.no_inhibit_exec { &mut *warnings } else { &mut duplicates }.push(message);
            }
            if rank(s) > rank(prev) || (duplicate && opts.no_inhibit_exec && !opts.allow_multiple_definition) {
                entry.insert((oi, si));
            }
        }
    }
    if !duplicates.is_empty() {
        let shown = bald_wasm_output_kind::limit_errors(duplicates.into_iter(), opts.diagnostics.error_limit);
        return Err(bald_error::resolution(shown.collect::<Vec<_>>().join("\n\n")));
    }
    Ok(ControlFlow::Continue(defs))
}

/// A promoted missing-export warning consumes the same error budget as a hard error.
pub fn missing_export(
    opts: &Options,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    name: &str,
    errors: &mut Vec<String>,
) {
    if opts.errors_unresolved()
        || (opts.warns_unresolved() && diagnostics.warnings_are_errors() && !diagnostics.silenced())
    {
        // One extra report is enough to distinguish an exact limit from truncation.
        if opts.diagnostics.error_limit == 0 || errors.len() <= opts.diagnostics.error_limit {
            errors.push(format!("symbol exported via --export not found: {name}"));
        }
    } else if opts.warns_unresolved() {
        diagnostics.warn(format_args!("symbol exported via --export not found: {name}"));
    }
}

pub fn add_export(exports: &mut BTreeMap<String, Ref>, name: String, target: Ref) -> Result<()> {
    if let Some(previous) = exports.insert(name.clone(), target) {
        ensure!(previous == target, "conflicting export name: {name}");
    }
    Ok(())
}

/// Export a resolved function body. Aliases of the same input function may
/// independently nominate its explicit name, but unrelated bodies conflict.
pub fn add_function_export(
    exports: &mut BTreeMap<String, Ref>,
    objects: &[Object<'_>],
    name: String,
    target: Ref,
) -> Result<()> {
    match exports.entry(name) {
        std::collections::btree_map::Entry::Vacant(entry) => {
            entry.insert(target);
        }
        std::collections::btree_map::Entry::Occupied(entry) => {
            let previous = *entry.get();
            let same_body = previous.0 == target.0
                && objects[previous.0].symbols[previous.1].kind == 0
                && objects[target.0].symbols[target.1].kind == 0
                && objects[previous.0].symbols[previous.1].index == objects[target.0].symbols[target.1].index;
            ensure!(previous == target || same_body, "conflicting export name: {}", entry.key());
        }
    }
    Ok(())
}

pub fn align(n: u64, power: u32) -> Result<u64> {
    checked_align(n, power).map_err(anyhow::Error::msg)
}

#[inline]
pub fn checked_align(n: u64, power: u32) -> Result<u64, &'static str> {
    let alignment = 1u64.checked_shl(power).ok_or("alignment overflow")?;
    bald_arithmetic::checked_align_up_pow2(n, alignment).ok_or("linear memory overflow")
}

#[cfg(test)]
mod tests;
