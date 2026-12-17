use crate::{
    Options,
    object::{Chunk, Object, Symbol, TRAP_BODY},
};
use anyhow::{Result, ensure};
use bald_input_archive::display_name as member;
use bald_wasm_binary::Ref;
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_object::object::ComdatKind;
use bald_wasm_resolution::link::{encounter, function_type_index, resolve, same_function_type, signature_mismatch};
use hashbrown::{HashMap, HashSet};
use std::collections::BTreeMap;
use std::ops::ControlFlow;

/// Revisit only groups whose selection changed in the archive replay.
pub fn reselect_comdats(
    objects: &mut [Object<'_>],
    active: &[bool],
    parse: &bald_wasm_load_order::load_order::ParseOrder,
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
                match kind {
                    ComdatKind::Data => o.data[index as usize].discarded = discard,
                    ComdatKind::Function => o.code[index as usize - o.imports.len()].discarded = discard,
                    ComdatKind::Global => o.defined_globals[index as usize - o.globals.len()].discarded = discard,
                    ComdatKind::Tag => o.discarded_tags[index as usize - o.tag_imports.len()] = discard,
                    // Linker metadata sections (name, producers, ...) are not
                    // input chunks and have nothing to discard.
                    ComdatKind::Custom => {
                        for custom in o.custom.iter_mut().filter(|c| c.section == index as usize) {
                            custom.chunk.discarded = discard;
                        }
                    }
                }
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
            ensure!(prev.kind == s.kind, "symbol kind mismatch for {}", s.name);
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
                if !opts.no_inhibit_exec {
                    return Err(bald_error::resolution(message));
                }
                warnings.push(message);
            }
            if rank(s) > rank(prev) || (duplicate && opts.no_inhibit_exec && !opts.allow_multiple_definition) {
                entry.insert((oi, si));
            }
        }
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

pub fn function_signature_is(objects: &[Object<'_>], r: Ref, params: &[u32]) -> Result<bool> {
    let ty = objects[r.0].type_info.function(function_type_index(objects, r)?)?;
    Ok(ty.params() == params && ty.results().is_empty())
}
// An unresolved function's direct calls determine its import signature.
// Address-only declarations can use that signature too, without changing the
// independent call_indirect types at their use sites. Normalize the input import
// types so final and partial output share the existing import/resolution paths.
pub fn normalize_import_signatures(objects: &mut [Object<'_>], active: &[bool], defs: &Definitions<'_>) -> Result<()> {
    let mut groups = HashMap::<&str, Vec<Ref>>::new();
    for (oi, object) in objects.iter_mut().enumerate().filter(|(i, _)| active[*i]) {
        crate::discarded::normalize(object, defs, |name, si| groups.entry(name).or_default().push((oi, si)));
    }
    let mut changes = Vec::new();
    let mut respelled = Vec::new();
    for refs in groups.values_mut() {
        if refs.iter().all(|&r| same_function_type(objects, r, refs[0]).unwrap_or(false)) {
            continue;
        }
        // wasm-ld meets references in its encounter order, not the listed
        // one: a member extracted mid-parse is listed before its extractor.
        refs.sort_by_cached_key(|&r| encounter(objects, r));
        // wasm-ld meets an IR reference as a call: LTO's code, which comes
        // last, cannot retype what native declarations typed.
        let ir = refs.iter().any(|&(oi, _)| objects[oi].name.starts_with("<LTO object "));
        let native = |&&(oi, _): &&Ref| !ir || !objects[oi].name.starts_with("<LTO object ");
        let call = refs.iter().filter(native).copied().find(|&(oi, si)| objects[oi].is_called_directly(si));
        let selected = call.or_else(|| refs.iter().find(native).copied()).unwrap_or(refs[0]);
        // As in wasm-ld, a direct call of another type replaces an undefined
        // function only named by address so far, import name and module too.
        if !same_function_type(objects, refs[0], selected)? && !ir {
            respelled.extend(refs.iter().take_while(|&&r| r != selected).map(|&r| (r, selected)));
        }
        for &r in refs.iter() {
            if !objects[r.0].is_called_directly(r.1) && !same_function_type(objects, r, selected)? {
                changes.push((r, selected));
            }
        }
    }
    drop(groups);
    // replaceSym builds a new UndefinedFunction from the call's flags: its
    // binding, visibility and explicit name replace those of the
    // declarations met before it, as its import spelling does.
    const REPLACED: u32 = 0x01 | 0x04 | 0x40;
    for ((oi, si), (so, ss)) in respelled {
        let source = &objects[so].symbols[ss];
        let (flags, import) = (source.flags & REPLACED, objects[so].imports[source.index as usize].clone());
        let symbol = &mut objects[oi].symbols[si];
        symbol.flags = symbol.flags & !REPLACED | flags;
        let index = symbol.index as usize;
        let target = &mut objects[oi].imports[index];
        (target.module, target.name) = (import.module, import.name);
    }
    for ((oi, si), selected) in changes {
        let source = &objects[selected.0];
        let import = &source.imports[source.symbols[selected.1].index as usize];
        let source_ty = import.ty;
        let existing = (0..objects[oi].type_info.len())
            .find(|&i| objects[oi].type_info.equivalent(i as u32, &source.type_info, source_ty));
        let ty = if let Some(ty) = existing {
            ty
        } else {
            let base = objects[oi].type_info.len();
            let bytes = source.type_info.shifted_section(base as u32)?;
            objects[oi].type_info.read(&bytes)?;
            base + source_ty as usize
        };
        let object = &mut objects[oi];
        object.imports[object.symbols[si].index as usize].ty = ty as u32;
    }
    Ok(())
}
pub fn recover_signature_mismatches<'a>(
    objects: &mut [Object<'a>],
    active: &[bool],
    defs: &Definitions<'_>,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    storage: &'a bald_input_storage::LinkStorage,
    // The resolution cache to update, and the explicitly resolved aliases.
    (cache, aliases): (Option<&crate::values::ResolutionCache>, Option<&[Ref]>),
    ir_references: &HashMap<String, usize>,
) -> Result<HashSet<Ref>> {
    let mut mismatched_declarations = Vec::new();
    // Names IR refers to with an address-only reference of another type than
    // their definition: IR's untyped call may have left that reference on a
    // trapping symbol.
    let mut ir_retyped = Vec::new();
    // wasm-ld warns once for each signature the name is called with, naming
    // the first object that calls it so.
    let mut warned: Vec<Ref> = Vec::new();
    // Parallel prefill already identified every nonidentity resolution.
    // Use separate iteration paths so small/serial links keep their direct
    // object/symbol scan without a chained optional iterator on each symbol.
    let mut inspect = |i: usize, si: usize, o: &Object<'_>, s: &Symbol<'_>| -> Result<()> {
        let compute = || resolve(objects, defs, (i, si));
        let target = cache.map_or_else(compute, |cache| cache.resolve((i, si), compute));
        // A definition resolved to itself cannot have a different
        // signature. Input parsing already checked its type/index.
        if target == (i, si) {
            return Ok(());
        }
        let other = &objects[target.0].symbols[target.1];
        ensure!(s.kind == other.kind, "symbol kind mismatch for {}", s.name);
        bald_wasm_resolution::link::check_data_tls(objects, (i, si), target)?;
        if s.kind == 0 && !same_function_type(objects, (i, si), target)? {
            // --wrap renames the wrapped definition, whose body its __real_
            // alias keeps, after the wrapper; its signature can differ. Its
            // own object's direct calls, now to the wrapper, get a trapping
            // stub like any other mismatched call, where wasm-ld writes a
            // call that does not validate (LLD #242316).
            let wrapped = !s.undefined() && s.name.starts_with("__wrap_");
            // A copy in a losing COMDAT group is, as in wasm-ld, a reference
            // to the kept copy: C++ does not mangle return types, so inline
            // functions from skewed headers can disagree. Its direct calls
            // get the usual trapping stub.
            let reference = s.undefined() || o.discarded(s);
            // An address-only reference takes the type of the import it
            // binds to, as in wasm-ld (a missing --wrap wrapper, say).
            let called = o.is_called_directly(si);
            ensure!(
                wrapped || (reference && (!other.undefined() || (s.undefined() && !called))),
                "function signature mismatch for {}",
                s.name
            );
            if !called {
                if s.undefined() && !ir_references.is_empty() && ir_references.contains_key(s.name) {
                    ir_retyped.push((i, si));
                }
                return Ok(());
            }
            if !(warned.iter()).any(|&r| {
                objects[r.0].symbols[r.1].name == s.name && same_function_type(objects, r, (i, si)).unwrap_or(false)
            }) {
                warned.push((i, si));
                let message = signature_mismatch(objects, s.name, (i, si), target)?;
                diagnostics.warn(format_args!("{message}"));
            }
            mismatched_declarations.push((i, si));
        }
        Ok(())
    };
    match aliases {
        Some(aliases) => {
            for &(i, si) in aliases {
                let object = &objects[i];
                let symbol = &object.symbols[si];
                if !symbol.local() {
                    inspect(i, si, object, symbol)?;
                }
            }
        }
        None => {
            for (i, object) in objects.iter().enumerate().filter(|(i, _)| active[*i]) {
                for (si, symbol) in object.symbols.iter().enumerate().filter(|(_, symbol)| !symbol.local()) {
                    inspect(i, si, object, symbol)?;
                }
            }
        }
    }
    // wasm-ld binds a reference to the symbol its name has when it meets the
    // reference. Before a definition that is the undefined symbol, typed by
    // the first reference and retyped by a direct call of another type while
    // nothing has called it (SymbolTable.cpp addUndefinedFunction). IR's
    // references, met where their bitcode is, call it without typing it. A
    // definition of another type than a called symbol becomes a new variant,
    // and the references already met, address-only ones too, keep the
    // trapping one (addDefinedFunction, handleSymbolVariants).
    let names: HashSet<&str> =
        (mismatched_declarations.iter().chain(&ir_retyped)).map(|&(i, si)| objects[i].symbols[si].name).collect();
    for name in names {
        let ir = ir_references.get(name).map(|&p| (p, std::cmp::Reverse(usize::MAX), 0));
        let (mut definition, mut refs, mut compiled) = (None, Vec::new(), false);
        for (i, o) in objects.iter().enumerate().filter(|(i, _)| active[*i]) {
            for (si, s) in o.symbols.iter().enumerate().filter(|(_, s)| s.kind == 0 && !s.local() && s.name == name) {
                let key = encounter(objects, (i, si));
                if !s.undefined() && !o.discarded(s) {
                    compiled |= o.name.starts_with("<LTO object ");
                    definition = definition.min(Some((key, (i, si)))).or(Some((key, (i, si))));
                } else if s.undefined() && !(ir.is_some() && o.name.starts_with("<LTO object ")) {
                    refs.push((key, (i, si)));
                }
            }
        }
        // A compiled definition is the IR one that prevailed, met where its
        // bitcode is, not where LTO's object is: native definitions met after
        // it bound to it whatever their type, and the variant pass (see
        // `variants::ir_mismatches`) already bound every native reference.
        let Some((first, d)) = definition.filter(|_| !compiled) else { continue };
        refs.sort_unstable();
        let (mut ty, mut called) = (None::<Ref>, false);
        for &(key, r) in refs.iter().take_while(|(key, _)| *key < first) {
            called |= ir.is_some_and(|ir| ir < key);
            // The reference that extracted the definition met a lazy symbol:
            // it neither types nor calls it.
            if objects[r.0].suspensions.iter().any(|&(trigger, _)| trigger == r.1) {
                continue;
            }
            let direct = objects[r.0].is_called_directly(r.1);
            match ty {
                Some(t) if !(direct && !called && !same_function_type(objects, t, r)?) => {}
                _ => ty = Some(r),
            }
            called |= direct;
        }
        called |= ir.is_some_and(|ir| ir < first);
        let Some(ty) = ty.filter(|_| called) else { continue };
        if !same_function_type(objects, ty, d)? {
            for &(_, r) in refs.iter().take_while(|(key, _)| *key < first) {
                if !objects[r.0].is_called_directly(r.1) {
                    mismatched_declarations.push(r);
                }
            }
        }
    }
    mismatched_declarations.sort_unstable();
    mismatched_declarations.dedup();
    // Keep each declaration's type and symbol index, replacing its resolution
    // with a local function. Existing GC, tables, GOT, compression and relocation
    // handling then treat the stub like any other defined function.
    let signature_stubs: HashSet<_> = mismatched_declarations.iter().copied().collect();
    for r in mismatched_declarations {
        make_signature_stub(objects, r, storage)?;
        if let Some(cache) = cache {
            cache.set(r, r);
        }
    }
    Ok(signature_stubs)
}

/// A definition met while an IR definition held the name untyped binds to it
/// whatever its type, as in wasm-ld: one of another type becomes a reference.
pub fn declare_absorbed_definitions(objects: &mut [Object<'_>], selected: Ref, refs: &[Ref]) -> Result<()> {
    let mut absorbed: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for &(oi, si) in refs {
        let s = &objects[oi].symbols[si];
        if (oi, si) != selected && !s.undefined() && !same_function_type(objects, (oi, si), selected)? {
            absorbed.entry(oi).or_default().push(si);
        }
    }
    for (oi, symbols) in absorbed {
        crate::discarded::declare(&mut objects[oi], &symbols);
    }
    Ok(())
}

/// wasm-ld's --wrap moves only the references bound to the symbol that holds
/// the name when the wraps are added (Driver.cpp addWrappedSymbols and
/// wrapSymbols). A direct call of another type than the definition met that
/// symbol as a variant of its own (SymbolTable.cpp addUndefinedFunction and
/// addDefinedFunction, getFunctionVariant), which handleSymbolVariants made a
/// trap before the wrap: it reaches neither the wrapper nor an import of it.
/// Only a call that met the name lazy (the reference that extracted the
/// definition, or a weak one before it) was bound to the definition unchecked
/// and moves; with no wrapper defined to take it, wasm-ld writes a call that
/// does not validate, so it traps here as such calls do elsewhere.
pub fn stub_unwrapped_variants<'a>(
    objects: &mut [Object<'a>],
    active: &[bool],
    defs: &Definitions<'a>,
    wrapped: &[&str],
    diagnostics: &bald_args_diagnostics::Diagnostics,
    storage: &'a bald_input_storage::LinkStorage,
    definition_stubs: &mut HashSet<Ref>,
) -> Result<()> {
    // Each wrapped function name's definition, and whether a wrapper is defined.
    let mut definitions = HashMap::new();
    for &name in wrapped {
        let Some(&definition) = defs.get(name) else { continue };
        let d = &objects[definition.0].symbols[definition.1];
        if d.kind == 0 && !d.undefined() {
            let wrapper = defs.get(&format!("__wrap_{name}")).copied();
            let wrapper_defined = wrapper.is_some_and(|(o, s)| !objects[o].symbols[s].undefined());
            definitions.insert(name, (definition, encounter(objects, definition), wrapper_defined));
        }
    }
    if definitions.is_empty() {
        return Ok(());
    }
    let mut stubs = Vec::new();
    for (oi, o) in objects.iter().enumerate().filter(|(oi, _)| active[*oi]) {
        for (si, s) in o.symbols.iter().enumerate() {
            if s.kind != 0 || !s.undefined() || s.local() || !o.is_called_directly(si) {
                continue;
            }
            let Some(&(definition, defined_at, wrapper_defined)) = definitions.get(s.name) else { continue };
            if same_function_type(objects, (oi, si), definition)? {
                continue;
            }
            let lazy = encounter(objects, (oi, si)) < defined_at
                && (s.weak() || o.suspensions.iter().any(|&(trigger, _)| trigger == si));
            if !(lazy && wrapper_defined) {
                stubs.push(((oi, si), definition));
            }
        }
    }
    // wasm-ld warns once for each variant, that is each name and signature.
    // Stubs keep their type but not their name, so the warned keep theirs.
    let mut warned: Vec<(&str, Ref)> = Vec::new();
    for (r, definition) in stubs {
        let name = objects[r.0].symbols[r.1].name;
        if !(warned.iter()).any(|&(n, w)| n == name && same_function_type(objects, w, r).unwrap_or(false)) {
            warned.push((name, r));
            let message = signature_mismatch(objects, name, r, definition)?;
            diagnostics.warn(format_args!("{message}"));
        }
        objects[r.0].import_constraints.retain(|&si| si != r.1);
        make_signature_stub(objects, r, storage)?;
        definition_stubs.insert(r);
    }
    Ok(())
}
pub fn make_signature_stub<'a>(
    objects: &mut [Object<'a>],
    (oi, si): Ref,
    storage: &'a bald_input_storage::LinkStorage,
) -> Result<()> {
    let object = &mut objects[oi];
    let old_index = object.symbols[si].index;
    let initializer = object.global_refs.iter().flatten().any(|reference| {
        reference.kind == 0 && reference.index == old_index && object.initializer_symbol(reference).ok() == Some(si)
    });
    object.initializer_symbols.take();
    let symbol = &mut object.symbols[si];
    let ty = if (symbol.index as usize) < object.imports.len() {
        object.imports[symbol.index as usize].ty
    } else {
        object.functions[symbol.index as usize - object.imports.len()]
    };
    symbol.index = (object.imports.len() + object.code.len()).try_into()?;
    if initializer {
        for reference in object.global_refs.iter_mut().flatten() {
            if reference.kind == 0 && reference.index == old_index {
                reference.index = symbol.index;
            }
        }
    }
    symbol.flags = (symbol.flags & !(0x10 | 0x20 | 3)) | 2 | 4;
    symbol.name = storage.retain(format!("signature_mismatch:{}", symbol.name));
    object.functions.push(ty);
    object.code.push(Chunk::new(TRAP_BODY, 0));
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
mod tests {
    include!("../tests/unit/select.rs");
}
