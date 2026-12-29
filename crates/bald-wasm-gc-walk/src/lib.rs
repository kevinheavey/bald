#![forbid(unsafe_code)]
mod reach;
mod roots;
mod table;
use anyhow::{Result, ensure};
use bald_wasm_binary::Ref;
use bald_wasm_object::object::{Object, Symbol};
use bald_wasm_values::reachable::Reachable;
use std::collections::{BTreeSet, HashSet};

use bald_wasm_gc_types::{Live, Prepared, SelectionState};
use bald_wasm_reachability::reachability;
use bald_wasm_resolution::link::function_type_index;
use bald_wasm_select::select::{add_export, add_function_export};
use reach::Marks;
use roots::{Names, Policy};

#[derive(Clone, Copy)]
enum ExportSymbol {
    Empty,
    First(usize),
    RetainedAlias(usize),
    Nominated(usize),
    /// A body only a local symbol names (see the LLD #44867 note in walk).
    Local(usize),
}
const _: () = assert!(std::mem::size_of::<ExportSymbol>() == std::mem::size_of::<Option<usize>>());

/// Undefine the live section bounds of sections without a live segment.
/// Returns whether any was undefined.
fn unbound_sections(selection: &mut SelectionState<'_>, live_symbols: &Reachable, live_data: &Reachable) -> bool {
    let synthetic = selection.synthetic_object;
    let mut live_bounds: Vec<(&str, &str)> = (selection.section_bounds.iter())
        .filter(|(name, _)| {
            selection.defs.get(name.as_str()).is_some_and(|&r| r.0 == synthetic && live_symbols.contains(&r))
        })
        .map(|(name, &section)| (name.as_str(), section))
        .collect();
    if live_bounds.is_empty() {
        return false;
    }
    let live_sections: HashSet<&str> =
        (live_data.iter()).map(|(oi, di)| selection.objects[oi].data_names[di]).collect();
    live_bounds.retain(|(_, section)| !live_sections.contains(section));
    if live_bounds.is_empty() {
        return false;
    }
    let names: HashSet<String> = live_bounds.iter().map(|(name, _)| (*name).to_owned()).collect();
    for name in &names {
        selection.defs.remove(name);
        selection.section_bounds.remove(name);
        selection.linker_names.remove(name);
    }
    for (oi, object) in selection.objects.iter_mut().enumerate() {
        for (si, symbol) in object.symbols.iter_mut().enumerate() {
            if symbol.local() || !names.contains(symbol.name) {
                continue;
            }
            if oi == synthetic {
                // A weak hidden reference neither binds nor makes others strong.
                symbol.flags = 0x15;
            }
            selection.resolution_cache.set((oi, si), (oi, si));
        }
    }
    true
}

/// Answers questions about names from what selection decided.
struct Lookup<'x, 'a> {
    selection: &'x SelectionState<'a>,
    opts: &'x bald_wasm_options::Options,
}

impl Names for Lookup<'_, '_> {
    #[inline]
    fn resolve(&self, at: Ref) -> Ref {
        let selection = self.selection;
        (selection.resolution_cache)
            .resolve(at, || bald_wasm_resolution::link::resolve(&selection.objects, &selection.defs, at))
    }

    /// Wrapping redirects references, while object exports keep the original body.
    #[inline]
    fn original(&self, at: Ref) -> Option<Ref> {
        if self.opts.wrap.is_empty() {
            return None;
        }
        let selection = self.selection;
        let s = &selection.objects[at.0].symbols[at.1];
        s.name
            .strip_prefix("__wrap_")
            .filter(|name| self.opts.wrap.contains(name))
            .and_then(|name| selection.defs.get(format!("__real_{name}").as_str()).copied())
            .filter(|&alias| {
                !s.undefined() && alias.0 == at.0 && selection.objects[alias.0].symbols[alias.1].index == s.index
            })
    }

    /// PIC output defines only __dso_handle, __wasm_first_page_end and
    /// the section bounds of the linker's data symbols, and a PIE
    /// __data_end and the __rodata_* bounds too.
    #[inline]
    fn internal(&self, at: Ref, s: &Symbol<'_>) -> bool {
        self.opts.pic()
            && at.0 == self.selection.synthetic_object
            && !(matches!(s.name, "__dso_handle" | "__wasm_first_page_end")
                || s.name.starts_with("__start_")
                || s.name.starts_with("__stop_")
                || (matches!(s.name, "__data_end" | "__rodata_start" | "__rodata_end") && !self.opts.shared()))
    }

    #[inline]
    fn suppressed(&self, s: &Symbol<'_>) -> bool {
        !self.selection.suppressed_exports.is_empty() && self.selection.suppressed_exports.contains(s.name)
    }

    fn stays(&self, object: &Object<'_>, s: &Symbol<'_>) -> bool {
        bald_wasm_wrap::wrap::keeps_missing(self.opts, object, s.name)
    }

    /// Another file's definition that lost to the wrapped one, or an input's
    /// own __real_ function, which stands for the original.
    #[inline]
    fn unwrapped(&self, s: &Symbol<'_>, r: Ref) -> bool {
        if self.opts.wrap.is_empty() {
            return false;
        }
        let owner = &self.selection.objects[r.0];
        bald_wasm_wrap::wrap::is_missing_wrapper(owner)
            || (owner.symbols[r.1].undefined() && bald_wasm_wrap::wrap::output_name(self.opts, s.name) != s.name)
    }
}

pub fn walk<'ctx, 'a>(par: &bald_par::Par, prepared: Prepared<'ctx, 'a>) -> Result<Live<'a>> {
    let Prepared { mut selection, mut queue, opts, diagnostics, timer } = prepared;
    // Links that may define section bounds keep their roots, to walk again
    // without the bounds of sections no live segment is in.
    let retry = (!selection.section_bounds.is_empty()).then(|| (queue.clone(), selection.exports.clone()));
    // Archive extraction, LTO, and synthetic object creation are complete: the
    // object/item indices remain stable throughout reachability.
    let mut exports = std::mem::take(&mut selection.exports);
    let names = Lookup { selection: &selection, opts };
    // Static output orders functions, symbols and data independently of GC
    // discovery. Keep the ordered representation for PIC diagnostics/GOTs and
    // small links, whose sparse lists are cheaper than scanning all slots.
    let dense_reachability =
        !opts.pic() && selection.objects.iter().map(|object| object.symbols.len()).sum::<usize>() >= 16 * 1024;
    let mut marks = Marks {
        symbols: Reachable::new(selection.objects.iter().map(|object| object.symbols.len()), dense_reachability),
        code: Reachable::new(selection.objects.iter().map(|object| object.code.len()), dense_reachability),
        data: Reachable::new(selection.objects.iter().map(|object| object.data.len()), dense_reachability),
        globals: BTreeSet::new(),
        tags: BTreeSet::new(),
    };
    let policy =
        Policy { gc: opts.module.gc.enabled(), export_all: opts.export_all, export_dynamic: opts.export_dynamic };
    let exported = roots::symbols(&mut queue, &names, policy, &selection.objects, &selection.active);
    let mut exported = &exported[..];
    // Export names of bodies only local symbols name, offered once every
    // global symbol has claimed its export name.
    let mut local_exports = Vec::new();
    for (i, o) in selection.objects.iter().enumerate().filter(|(i, _)| selection.active[*i]) {
        // Explicit export indices include imported functions. Preserve the
        // first matching alias, including symbols skipped by the root scan.
        let mut export_symbols = Vec::new();
        if !o.exports.is_empty() {
            export_symbols.resize(o.imports.len() + o.functions.len(), ExportSymbol::Empty);
            for (si, symbol) in o.symbols.iter().enumerate().filter(|(_, s)| s.kind == 0 && !s.local()) {
                if let Some(slot) = export_symbols.get_mut(symbol.index as usize) {
                    match slot {
                        ExportSymbol::Empty => *slot = ExportSymbol::First(si),
                        ExportSymbol::First(first)
                            if o.symbols[*first].flags & 0x20 == 0
                                && !symbol.undefined()
                                && !o.discarded(symbol)
                                && (names.original((i, si)).is_some() || names.resolve((i, si)) == (i, si)) =>
                        {
                            *slot = ExportSymbol::RetainedAlias(si);
                        }
                        ExportSymbol::First(_)
                        | ExportSymbol::RetainedAlias(_)
                        | ExportSymbol::Nominated(_)
                        | ExportSymbol::Local(_) => {}
                    }
                }
            }
            // A body only a local symbol names (a `static` function with
            // `export_name`) is still exported under that name: the object
            // asks for the export whatever the symbol's binding (LLD #44867).
            // It yields the name to a body a global symbol exports, as LLVM
            // copies `export_name` onto the local `.L<f>_bitcast*` wrapper of
            // a function called with another signature; wasm-ld 23 exports
            // only the global one.
            for (si, symbol) in o.symbols.iter().enumerate().filter(|(_, s)| s.kind == 0 && s.local()) {
                if let Some(slot @ ExportSymbol::Empty) = export_symbols.get_mut(symbol.index as usize)
                    && !symbol.undefined()
                    && !o.discarded(symbol)
                {
                    *slot = ExportSymbol::Local(si);
                }
            }
        }
        let own = exported.iter().take_while(|(at, _)| at.0 == i).count();
        let (own, rest) = exported.split_at(own);
        exported = rest;
        for &((_, si), r) in own {
            // A nominated alias exports its own resolved body under that
            // body's explicit name, even if the original named symbol lost.
            let owner = &selection.objects[r.0];
            let winner = &owner.symbols[r.1];
            if winner.kind == 0
                && let Some(body_name) = owner.export_name(winner.index)
            {
                if r.0 == i
                    && let Some(slot) = export_symbols.get_mut(winner.index as usize)
                {
                    // Coalesce all nominations of this body before touching
                    // the output map. Large --export-all links often name
                    // several aliases of each explicitly named function.
                    if !matches!(slot, ExportSymbol::Nominated(_)) {
                        *slot = ExportSymbol::Nominated(r.1);
                    }
                } else {
                    add_function_export(&mut exports, &selection.objects, body_name.to_string(), r)?;
                }
            } else {
                let name = if names.original((i, si)).is_some() { winner.name } else { o.symbols[si].name };
                add_export(&mut exports, bald_wasm_wrap::wrap::output_name(opts, name).into(), r)?;
            }
        }
        for (name, index) in &o.exports {
            let (si, retained_alias) = match export_symbols.get(*index as usize) {
                Some(ExportSymbol::Local(si)) => {
                    local_exports.push(((*name).to_owned(), (i, *si)));
                    continue;
                }
                Some(ExportSymbol::First(si)) => (*si, false),
                Some(ExportSymbol::RetainedAlias(si) | ExportSymbol::Nominated(si)) => (*si, true),
                // Signature recovery may remove this body and its old index.
                _ => continue,
            };
            let original = names.original((i, si));
            let r = original.unwrap_or_else(|| names.resolve((i, si)));
            // A losing definition contributes no name unless another alias
            // retains its body and the first alias did not itself own the
            // explicit export. A losing export_name definition never lends
            // its name to a different prevailing alias.
            if !retained_alias && original.is_none() && !o.symbols[si].undefined() && r != (i, si) {
                continue;
            }
            add_function_export(&mut exports, &selection.objects, (*name).to_owned(), r)?;
            queue.push(r);
        }
        for (_, element) in o.runtime_elements() {
            for value in &element.values {
                for &(_, si) in &value.symbols {
                    queue.push((i, si as usize));
                }
            }
        }
    }
    for (name, r) in local_exports {
        if !exports.contains_key(&name) {
            add_function_export(&mut exports, &selection.objects, name, r)?;
            queue.push(r);
        }
    }
    let pending = roots::files(
        &mut queue,
        &mut marks,
        policy.gc,
        &selection.objects,
        &selection.active,
        |name| selection.defs.get(name).copied(),
        // DWARF describes discarded COMDAT locals too. It does not
        // retain those definitions; emission writes their tombstones.
        |name| name.starts_with(".debug_") || !opts.keep_custom(name),
    )?;
    selection.exports = exports;
    if let Some(pool) = selection
        .archive_pool
        .as_deref()
        .filter(|pool| opts.module.gc.enabled() && dense_reachability && pool.current_num_threads() > 1)
    {
        // Parallel prefill has resolved every selected symbol. Freeze the
        // entries while workers share them, then retain the cache for layout.
        let frozen = selection.resolution_cache.freeze();
        let complete = reachability::mark(
            par,
            &selection.objects,
            &selection.defs,
            &frozen,
            &queue,
            pool,
            &mut marks.symbols,
            &mut marks.code,
            &mut marks.data,
            &mut marks.globals,
            &mut marks.tags,
        );
        selection.resolution_cache = frozen.thaw();
        if complete {
            queue.clear();
        }
    }
    // Failed proofs leave the roots and memberships intact, so the ordered
    // walk still reports the first diagnostic deterministically.
    let resolve = |r| {
        selection
            .resolution_cache
            .resolve(r, || bald_wasm_resolution::link::resolve(&selection.objects, &selection.defs, r))
    };
    let mut members = reach::members(&marks, &selection.objects, &pending);
    reach::reach(&mut queue, &mut marks, &mut members, &selection.objects, resolve, |name| {
        selection.defs.get(name).copied()
    })?;
    let promoted = members.promoted;
    let Marks { symbols: mut live_symbols, code: live_code, data: live_data, globals: live_globals, tags: live_tags } =
        marks;
    // As in wasm-ld, __start_SEC and __stop_SEC keep no segment alive: they
    // bound the live segments named SEC, and with none they are undefined.
    if let Some((mut queue, mut exports)) = retry
        && unbound_sections(&mut selection, &live_symbols, &live_data)
    {
        // Collected bounds are now missing symbols, including when an
        // explicit export originally found their provisional definition.
        // Real input references are rediscovered in the retained code.
        let collected_bound = |r: (usize, usize)| {
            let symbol = &selection.objects[r.0].symbols[r.1];
            r.0 == selection.synthetic_object
                && symbol.undefined()
                && (symbol.name.starts_with("__start_") || symbol.name.starts_with("__stop_"))
        };
        for &r in exports.values().filter(|&&r| collected_bound(r)) {
            let name = selection.objects[r.0].symbols[r.1].name;
            ensure!(
                opts.module.entry.as_deref() != Some(name),
                "entry symbol not defined (pass --no-entry to suppress): {name}"
            );
            if opts.exports.iter().any(|export| export == name) {
                ensure!(!opts.errors_unresolved(), "symbol exported via --export not found: {name}");
                if opts.reports_unresolved() {
                    diagnostics.warn(format_args!("symbol exported via --export not found: {name}"));
                }
            }
        }
        queue.retain(|&r| !collected_bound(r));
        exports.retain(|_, r| !collected_bound(*r));
        selection.exports = exports;
        return walk(par, Prepared { selection, queue, opts, diagnostics, timer });
    }
    let resolve = |r| {
        selection
            .resolution_cache
            .resolve(r, || bald_wasm_resolution::link::resolve(&selection.objects, &selection.defs, r))
    };
    let files = (selection.objects.iter().enumerate())
        .filter(|&(i, _)| selection.active[i])
        .map(|(i, o)| (i, &o.constructors[..]));
    let constructors = bald_wasm_linker_code::constructors(files, |(i, si)| {
        let o = &selection.objects[i];
        let symbol = &o.symbols[si];
        let r = match o.discarded(symbol) {
            true if symbol.local() => return Ok(None),
            true => match selection.defs.get(symbol.name) {
                Some(&kept) => kept,
                None => return Ok(None),
            },
            false => resolve((i, si)),
        };
        // As in wasm-ld, an archive member that is not live keeps no constructor, but
        // runs those that stay for another reason, such as an inline function that
        // it shares with a live file.
        if opts.module.gc.enabled() && o.lazy && !promoted[i] {
            let kept = &selection.objects[r.0];
            let function = &kept.symbols[r.1];
            if function.undefined() || !live_code.contains(&(r.0, function.index as usize - kept.imports.len())) {
                return Ok(None);
            }
        }
        // wasm-ld drops a constructor's results but cannot pass arguments.
        ensure!(
            selection.objects[r.0].type_info.function(function_type_index(&selection.objects, r)?)?.params().is_empty(),
            "constructor functions cannot take arguments: {}",
            selection.objects[r.0].symbols[r.1].name
        );
        Ok(Some(r))
    })?;
    if opts.shared() {
        // Live public weak definitions must remain available to the loader,
        // including when symbolic binding removes their GOT imports.
        for (oi, object) in selection.objects.iter().enumerate().filter(|(i, _)| selection.active[*i]) {
            for (si, symbol) in object.symbols.iter().enumerate() {
                let r = (oi, si);
                if symbol.undefined()
                    || !symbol.weak()
                    || symbol.flags & 4 != 0
                    || object.discarded(symbol)
                    || resolve(r) != r
                    || (symbol.kind == 0 && object.export_name(symbol.index).is_some())
                    || (symbol.kind == 0 && selection.suppressed_exports.contains(symbol.name))
                {
                    continue;
                }
                let live = live_symbols.contains(&r)
                    || match symbol.kind {
                        0 => live_code.contains(&(oi, symbol.index as usize - object.imports.len())),
                        1 if !symbol.common() && !symbol.absolute() => live_data.contains(&(oi, symbol.index as usize)),
                        2 => live_globals.contains(&(oi, symbol.index as usize - object.globals.len())),
                        4 => live_tags.contains(&(oi, symbol.index as usize - object.tag_imports.len())),
                        _ => false,
                    };
                if live {
                    live_symbols.insert(r);
                    add_export(
                        &mut selection.exports,
                        bald_wasm_wrap::wrap::output_name(opts, symbol.name).to_owned(),
                        r,
                    )?;
                }
            }
        }
    }
    let mut types = bald_wasm_types::types::Types::default();
    let mut selection = selection.number(&mut types)?;
    let void_type = types.intern(&[0x60, 0, 0])?;
    let tls_type = if opts.multithreaded() { types.intern(&[0x60, 1, selection.pointer_type, 0])? } else { void_type };
    let get_tls_base_type =
        if opts.cooperative_threading() { Some(types.intern(&[0x60, 0, 1, selection.pointer_type])?) } else { None };
    timer.phase("wasm-gc");

    if selection.memory64 {
        selection.table64 =
            table::wide(selection.objects.view().objects(), selection.objects.view().active(), &live_code)?;
    }
    Ok(Live {
        selection,
        constructors,
        live_code,
        live_data,
        live_globals,
        live_symbols,
        live_tags,
        tls_type,
        get_tls_base_type,
        types: types.finish(),
        void_type,
    })
}
