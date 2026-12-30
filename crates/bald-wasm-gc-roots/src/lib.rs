#![forbid(unsafe_code)]
mod made;
mod names;
use anyhow::{Result, ensure};
use bald_input_archive::display_name as member;
use bald_wasm_binary::binary::{blob, name, section, uint};
use bald_wasm_object::object::Object;
use hashbrown::{HashMap, HashSet};
use std::collections::{BTreeMap, BTreeSet};

use bald_wasm_binary::Ref;
use bald_wasm_definitions::definitions::Definitions;
use bald_wasm_gc_types::{LiveInputs, Prepared, SelectionState};
use bald_wasm_options::{RuntimeExport, SyntheticGlobal};
use bald_wasm_resolution::link::{kind_mismatch, resolve, type_mismatch};
use bald_wasm_select::select::{add_export, add_function_export};
use bald_wasm_signature_stubs::{function_signature_is, recover_signature_mismatches};
use bald_wasm_types::table_type::INDIRECT;
use names::{Asker, Naming};

/// Report the stub-library dependencies nothing defines, in the libraries'
/// order, each with its library and a symbol this link uses that needs it.
#[cold]
pub fn missing_dependencies(
    mut missing: BTreeSet<String>,
    requirements: &[(String, String, Vec<String>)],
    objects: &[Object<'_>],
) -> Vec<String> {
    let requirements: Vec<_> =
        requirements.iter().filter(|(.., names)| names.iter().any(|name| missing.contains(name))).collect();
    let requiring: HashSet<&str> = requirements.iter().map(|(_, symbol, _)| symbol.as_str()).collect();
    // Those that an object refers to.
    let mut used: HashSet<&str> = HashSet::new();
    for object in objects {
        let undefined = object.symbols.iter().filter(|s| s.undefined()).map(|s| s.name);
        used.extend(undefined.chain(object.imports.iter().map(|i| i.name)).filter(|name| requiring.contains(name)));
    }
    let mut errors = Vec::new();
    let mut named = BTreeSet::new();
    for (file, symbol, dependencies) in requirements {
        if !used.contains(symbol.as_str()) && !missing.contains(symbol) {
            continue;
        }
        for name in dependencies.iter().filter(|name| missing.contains(*name)) {
            errors.push(format!("{file}: undefined symbol: {name}. Required by {symbol}"));
            named.insert(name);
        }
    }
    missing.retain(|name| !named.contains(name));
    errors.extend(missing.iter().map(|name| format!("undefined symbol: {name}. Required by a stub library symbol")));
    errors
}

/// The error of a link with missing `--export` names: them, then what stopped it `later`. wasm-ld too goes on to look
/// for undefined symbols.
#[cold]
pub fn missing_exports(
    opts: &bald_wasm_options::Options,
    mut errors: Vec<String>,
    later: Option<anyhow::Error>,
) -> anyhow::Error {
    errors.extend(later.iter().flat_map(|e| format!("{e:#}").split("\n\n").map(str::to_owned).collect::<Vec<_>>()));
    let shown = bald_wasm_output_kind::limit_errors(errors.into_iter(), opts.diagnostics.error_limit);
    bald_error::resolution(shown.collect::<Vec<_>>().join("\n\n"))
}

/// The exports that options ask for.
struct Exporting<'x, 'a> {
    opts: &'x bald_wasm_options::Options,
    defs: &'x Definitions<'a>,
    objects: &'x [Object<'a>],
    active: &'x [bool],
    libraries: &'x [bald_wasm_dso::dso::Library],
    suppressed_exports: &'x HashSet<String>,
    diagnostics: &'x bald_args_diagnostics::Diagnostics,
    runtime: [RuntimeExport; 4],
    /// For `--export-if-defined`, which may find nothing.
    optional: bool,
    entry_exported: bool,
    found: Found,
    /// Built at the first missing export.
    absences: Option<Absences<'x>>,
}

struct Absences<'x> {
    /// The names in --export.
    requested: HashSet<&'x str>,
    /// Whether each undefined name has only weak references to a function.
    weak_functions: HashMap<&'x str, bool>,
}

struct Found {
    runtime_exports: BTreeSet<RuntimeExport>,
    exports: BTreeMap<String, Ref>,
    want_ctors: bool,
    missing_stubs: BTreeSet<String>,
    errors: Vec<String>,
}

impl<'x> Exporting<'x, '_> {
    /// Undefined runtime entry points are synthesized instead of exported.
    fn synthesized(&mut self, name: &str) -> bool {
        let opts = self.opts;
        if self.defs.contains_key(name) {
            return false;
        }
        if name == "__wasm_call_ctors" {
            self.found.want_ctors = true;
            return true;
        }
        let export = if opts.multithreaded()
            && let Some(export) = self.runtime.iter().find(|e| e.name() == name)
        {
            *export
        } else if name == "__tls_base" && !opts.relocatable() && !opts.cooperative_threading() {
            RuntimeExport::Global(SyntheticGlobal::TlsBase)
        } else if !opts.pic() {
            match name {
                INDIRECT if !opts.table.imported() => RuntimeExport::IndirectTable,
                "__memory_base" => RuntimeExport::Global(SyntheticGlobal::MemoryBase),
                "__table_base" => RuntimeExport::Global(SyntheticGlobal::TableBase),
                n if n == opts.stack_pointer_name() => RuntimeExport::Global(opts.stack_pointer()),
                _ => return false,
            }
        } else {
            return false;
        };
        self.found.runtime_exports.insert(export);
        true
    }

    /// A --wrap'ed name looks up its wrapper, which wasm-ld does not find
    /// when no input defines it.
    fn defined(&self, (object, symbol): Ref) -> bool {
        !self.objects[object].symbols[symbol].undefined()
    }

    fn absences(&mut self) -> &Absences<'x> {
        self.absences.get_or_insert_with(|| {
            let mut weak_functions = HashMap::new();
            for (o, _) in self.objects.iter().zip(self.active).filter(|(_, active)| **active) {
                for s in o.symbols.iter().filter(|s| s.undefined()) {
                    *weak_functions.entry(s.name).or_insert(true) &= s.kind == 0 && s.weak();
                }
            }
            Absences { requested: self.opts.exports.iter().map(String::as_str).collect(), weak_functions }
        })
    }

    fn is_entry(&self, name: &str) -> bool {
        self.opts.module.entry.as_deref() == Some(name)
    }
}

impl Naming for Exporting<'_, '_> {
    fn settled(&mut self, name: &str) -> bool {
        let requested = |name: &str| self.opts.exports.iter().any(|export| export == name);
        if self.optional {
            return self.suppressed_exports.contains(name) || self.synthesized(name);
        }
        if name == "__wasm_call_dtors" && !requested(name) && !self.is_entry(name) {
            return true;
        }
        self.synthesized(name)
            || self.entry_exported && self.is_entry(name) && self.opts.wrap.contains(name) && !requested(name)
    }

    fn definition(&self, name: &str) -> Option<(Ref, String)> {
        let (key, export) = bald_wasm_wrap::wrap::exported(self.opts, name);
        let r = self.defs.get(key.as_str()).copied().filter(|&r| self.defined(r))?;
        Some((r, export))
    }

    fn export(&mut self, r: Ref, export: String) -> Result<()> {
        // Export naming belongs to the resolved body, even when its original
        // symbol lost and an explicitly requested alias still defines that body.
        let object = &self.objects[r.0];
        let symbol = &object.symbols[r.1];
        if symbol.kind == 0
            && let Some(body_name) = object.export_name(symbol.index)
        {
            add_function_export(&mut self.found.exports, self.objects, body_name.to_owned(), r)
        } else if self.optional {
            add_export(&mut self.found.exports, export, r)
        } else {
            self.found.exports.insert(export, r);
            Ok(())
        }
    }

    fn optional(&self) -> bool {
        self.optional
    }

    /// --export and --entry find what a shared library exports, and export
    /// nothing, the name staying an import.
    fn shared(&self, name: &str) -> bool {
        self.libraries.iter().any(|lib| lib.exports.contains_key(name))
    }

    fn asker(&mut self, name: &str) -> Asker {
        if self.is_entry(name) && !self.entry_exported {
            Asker::Entry
        } else if self.absences().requested.contains(name) {
            Asker::Export
        } else {
            Asker::Library
        }
    }

    /// wasm-ld 18 defines a weak undefined function in a final non-PIC
    /// link as a hidden stub, which --export finds but cannot export.
    fn weak(&mut self, name: &str) -> bool {
        let opts = self.opts;
        !opts.pic()
            && !opts.relocatable()
            && self.absences().weak_functions.get(name) == Some(&true)
            // Weak only as a call to a lazy function --wrap left unwrapped.
            && !name.strip_prefix("__real_").is_some_and(|w| opts.wrap.contains(w) && !self.defs.contains_key(w))
    }

    fn stub(&mut self, name: &str) {
        self.found.missing_stubs.insert(name.to_owned());
    }

    fn no_entry(&self, name: &str) -> anyhow::Error {
        anyhow::anyhow!("entry symbol not defined (pass --no-entry to suppress): {name}")
    }

    /// wasm-ld 18 holds a missing --export (not the entry) to the
    /// unresolved-symbol policy: ignored, imported or warned about.
    fn no_export(&mut self, name: &str) {
        bald_wasm_select::select::missing_export(self.opts, self.diagnostics, name, &mut self.found.errors);
    }
}

/// The roots, the output's features, and an error for each missing `--export`, which the caller reports with those
/// it finds later ([`missing_exports`]).
pub fn prepare<'ctx, 'a>(
    par: &bald_par::Par,
    input: LiveInputs<'ctx, 'a>,
) -> Result<(Prepared<'ctx, 'a>, BTreeSet<String>, Vec<String>)> {
    let LiveInputs {
        mut active,
        archive_pool,
        definition_stubs,
        mut defs,
        diagnostics,
        libraries,
        mut objects,
        opts,
        roots,
        storage,
        suppressed_exports,
        timer,
        ir_references,
        stub_requirements,
    } = input;
    let memory64 = opts.memory64.unwrap_or(false);
    for (_, object) in objects.iter().enumerate().filter(|(i, _)| active[*i]) {
        ensure!(
            !object.memory64 || opts.memory64.is_some(),
            "{}: must specify -mwasm64 to process wasm64 object files",
            member(&object.name)
        );
        ensure!(object.memory64 == memory64, "memory width mismatch in {}", member(&object.name));
    }
    // The final table ABI is selected after dead code is removed.
    let table64 = memory64;
    for library in &libraries {
        ensure!(library.memory64 == memory64, "memory width mismatch in shared library {}", library.name);
    }
    let pointer_type = if memory64 { 0x7e } else { 0x7f };
    if !opts.relocatable() {
        for (name, kind) in [(opts.stack_pointer_name(), 2), ("__memory_base", 2), ("__table_base", 2), (INDIRECT, 5)] {
            let synthesized = if name == INDIRECT {
                objects
                    .iter()
                    .enumerate()
                    .any(|(i, o)| active[i] && o.tables.iter().any(|table| table.name == INDIRECT))
            } else if matches!(name, "__memory_base" | "__table_base") {
                opts.pic()
                    || objects
                        .iter()
                        .enumerate()
                        .any(|(i, o)| active[i] && o.symbols.iter().any(|s| s.name == name && s.kind == 2))
            } else {
                true
            };
            if synthesized && let Some(&(oi, si)) = defs.get(name) {
                ensure!(
                    objects[oi].symbols[si].kind == kind,
                    "{}: symbol type mismatch: {name} (input definition conflicts with <internal>)",
                    member(&objects[oi].name)
                );
            }
        }
    }
    let runtime = [
        RuntimeExport::InitTls,
        RuntimeExport::Global(opts.tls_base()),
        RuntimeExport::Global(SyntheticGlobal::TlsSize),
        RuntimeExport::Global(SyntheticGlobal::TlsAlign),
    ];
    let runtime_names = runtime.map(RuntimeExport::name);
    if opts.multithreaded() && !opts.relocatable() {
        // As in wasm-ld, the linker defines these in every link with threads. wasm-ld ignores weak definitions
        // of a program, which are refused here as well.
        for (name, kind) in runtime_names.into_iter().zip([0, 2, 2, 2]) {
            if let Some(&(oi, si)) = defs.get(name) {
                let (symbol, file) = (&objects[oi].symbols[si], member(&objects[oi].name));
                ensure!(
                    symbol.kind == kind,
                    "{file}: symbol type mismatch: {name} (input definition conflicts with <internal>)"
                );
                if !symbol.undefined() {
                    return Err(bald_error::resolution(format!("duplicate symbol: {name} in {file} and <internal>")));
                }
            }
        }
    }
    let address_limit = if memory64 { u64::MAX } else { u64::from(u32::MAX) };
    use bald_wasm_options::LinkerSymbol as L;
    let mut linker_names: BTreeSet<String> = [
        L::HeapBase,
        L::HeapEnd,
        L::DataEnd,
        L::GlobalBase,
        L::StackLow,
        L::StackHigh,
        L::DsoHandle,
        L::FirstPageEnd,
        L::RodataStart,
        L::RodataEnd,
    ]
    .into_iter()
    .filter(|&symbol| made::defines(symbol, opts.pic(), opts.shared()))
    .map(|symbol| symbol.name().to_owned())
    .collect();
    let mut section_bounds = HashMap::new();
    for section in made::bounded(&objects, &active) {
        for prefix in ["__start_", "__stop_"] {
            let symbol = format!("{prefix}{section}");
            linker_names.insert(symbol.clone());
            section_bounds.insert(symbol, section);
        }
    }
    linker_names.retain(|name| !defs.contains_key(name.as_str()));
    let synthetic_object = objects.len();
    if !linker_names.is_empty() {
        let mut symbols = Vec::new();
        uint(&mut symbols, linker_names.len() as u32);
        for name_ in &linker_names {
            symbols.push(1);
            uint(&mut symbols, 0x204);
            name(&mut symbols, name_);
            uint(&mut symbols, 0);
            uint(&mut symbols, 0);
            uint(&mut symbols, 0);
        }
        let mut metadata = Vec::new();
        name(&mut metadata, "linking");
        uint(&mut metadata, 2);
        metadata.push(8);
        blob(&mut metadata, &symbols);
        let mut bytes = b"\0asm\x01\0\0\0".to_vec();
        section(&mut bytes, 0, &metadata);
        objects.push(bald_wasm_reports::reports::parse(
            opts,
            "<linker-defined symbols>".into(),
            storage.retain(bytes),
        )?);
        active.push(true);
        for (si, symbol) in objects[synthetic_object].symbols.iter().enumerate() {
            defs.insert(symbol.name, (synthetic_object, si));
        }
    }
    let mut resolution_cache = bald_wasm_values::values::ResolutionCache::new(
        objects.iter().enumerate().map(|(i, o)| if active[i] { o.symbols.len() } else { 0 }),
    );
    // Selection already proves that each winning definition resolves to
    // itself. Reuse that proof instead of hashing its spelling again. Wrapped
    // aliases may retain a key that differs from the target's current name.
    for (&name, &r) in defs.iter() {
        let symbol = &objects[r.0].symbols[r.1];
        if opts.wrap.is_empty() || symbol.local() || symbol.name == name {
            resolution_cache.set(r, r);
        }
    }
    let resolved_aliases = archive_pool
        .as_deref()
        .filter(|pool| {
            pool.current_num_threads() > 1 && objects.iter().map(|o| o.symbols.len()).sum::<usize>() >= 16 * 1024
        })
        .map(|pool| resolution_cache.prefill(par, pool, |r| resolve(&objects, &defs, r)));
    // Remember references before section GC, even in functions it removes.
    let mut heap_referenced = false;
    // To wasm-ld, `-u` is the same as input code naming the symbol.
    let mut ctors_used = opts.undefined.iter().any(|name| name == "__wasm_call_ctors");
    for (i, o) in objects.iter().enumerate().filter(|(i, _)| active[*i]) {
        for (si, s) in o.symbols.iter().enumerate() {
            if s.kind == 1 && s.undefined() && s.name == "__heap_base" {
                heap_referenced = true;
            }
            // The link makes these a global, a function and a table: data
            // naming one would read address 0 (wasm-ld: a type mismatch).
            if s.kind == 1
                && s.undefined()
                && (s.name == opts.stack_pointer_name() || matches!(s.name, "__wasm_call_ctors" | INDIRECT))
                && !opts.relocatable()
            {
                let (oi, ti) = resolve(&objects, &defs, (i, si));
                let target = &objects[oi].symbols[ti];
                if target.kind != 1 {
                    return Err(kind_mismatch(&objects, (i, si), (oi, ti)));
                }
                ensure!(!target.undefined(), "{}: symbol kind mismatch for {}", member(o.origin(s.name)), s.name);
            }
            if !s.local() && s.name == "__wasm_call_ctors" {
                if !(s.undefined() || s.weak() || opts.allow_multiple_definition) {
                    return Err(bald_error::resolution(format!(
                        "duplicate symbol: __wasm_call_ctors in {} and <internal>",
                        member(&o.name)
                    )));
                }
                ctors_used = true;
            }
            // wasm-ld marks __wasm_call_ctors used by references --wrap then moves.
            let wrapped = || s.undefined() && opts.wrap.contains("__wasm_call_ctors");
            ctors_used |= !s.local() && s.name == "__wrap___wasm_call_ctors" && wrapped();
            if s.local() || !matches!(s.kind, 2 | 4 | 5) {
                continue;
            }
            let target = resolution_cache.resolve((i, si), || resolve(&objects, &defs, (i, si)));
            let other = &objects[target.0].symbols[target.1];
            if s.kind != other.kind {
                return Err(kind_mismatch(&objects, (i, si), target));
            }
            let mismatch = |what| type_mismatch(&objects, what, (i, si), target);
            if s.kind == 5 {
                let table = &objects[target.0].table_types[other.index as usize];
                let types = &objects[target.0].type_info;
                if !o.table_types[s.index as usize].compatible(table, s.name, &o.type_info, types) {
                    return Err(mismatch("table type"));
                }
            }
            if s.kind == 4 {
                let ty = |object: &Object, index: usize| {
                    if index < object.tag_imports.len() {
                        object.tag_imports[index].ty
                    } else {
                        object.tags[index - object.tag_imports.len()]
                    }
                };
                if !o.type_info.equivalent(
                    ty(o, s.index as usize),
                    &objects[target.0].type_info,
                    ty(&objects[target.0], other.index as usize),
                ) {
                    return Err(mismatch("tag type"));
                }
            }
            if s.kind == 2 {
                let ty = |object: &Object, index: usize| {
                    if index < object.globals.len() {
                        object.globals[index].ty
                    } else {
                        object.global_types[index - object.globals.len()]
                    }
                };
                if !bald_wasm_types::types::same_value(
                    ty(o, s.index as usize),
                    &o.type_info,
                    ty(&objects[target.0], other.index as usize),
                    &objects[target.0].type_info,
                ) {
                    return Err(mismatch("global type"));
                }
            }
        }
    }
    // wasm-ld checks import spellings of references met before a definition
    // even when that definition's type turns them into trapping stubs.
    bald_wasm_import_names::check_before_stubs(&objects, &active, &defs, |name| defs.contains_key(name))?;
    let mut signature_stubs = recover_signature_mismatches(
        &mut objects,
        &active,
        &defs,
        diagnostics,
        storage,
        (Some(&resolution_cache), resolved_aliases.as_deref()),
        ir_references,
    )?;
    drop(resolved_aliases);
    signature_stubs.extend(definition_stubs);
    let mut queue: Vec<Ref> = Vec::new();
    let (found, features) = {
        let mut naming = Exporting {
            opts,
            defs: &defs,
            objects: &objects,
            active: &active,
            libraries: &libraries,
            suppressed_exports: &suppressed_exports,
            diagnostics,
            runtime,
            optional: false,
            entry_exported: false,
            absences: None,
            found: Found {
                runtime_exports: BTreeSet::new(),
                exports: BTreeMap::new(),
                // --export-all exports __wasm_call_ctors, which wasm-ld always defines.
                want_ctors: opts.pic() || opts.export_all || ctors_used,
                missing_stubs: BTreeSet::new(),
                errors: Vec::new(),
            },
        };
        // The entry's definition before any --wrap.
        let entry_name = |name: &str| {
            if opts.wrap.contains(name) && defs.contains_key(format!("__real_{name}").as_str()) {
                format!("__real_{name}")
            } else {
                name.to_owned()
            }
        };
        // wasm-ld stops at a missing entry before it checks the exports.
        if let Some(entry) = opts.module.entry.as_deref().filter(|entry| roots.iter().any(|n| n == entry)) {
            ensure!(
                ((entry == "__wasm_call_ctors"
                    || entry == opts.stack_pointer_name()
                    || (opts.multithreaded() && runtime_names.contains(&entry)))
                    && naming.synthesized(entry))
                    || defs.get(&entry_name(entry)).is_some_and(|&r| r.0 != synthetic_object && naming.defined(r))
                    || naming.shared(entry),
                "entry symbol not defined (pass --no-entry to suppress): {entry}"
            );
        }
        // wasm-ld exports the entry it found before wrapping: the wrapped
        // definition under its own name. It keeps the wrapper, which the name
        // now finds, too, and an --export of the name exports the wrapper.
        if let Some(entry) = opts.module.entry.as_deref().filter(|entry| opts.wrap.contains(entry))
            && roots.iter().any(|n| n == entry)
            && let Some(&r) = defs.get(entry_name(entry).as_str())
        {
            naming.found.exports.insert(entry.to_owned(), r);
            naming.entry_exported = true;
            queue.push(r);
            let (key, _) = bald_wasm_wrap::wrap::exported(opts, entry);
            queue.extend(defs.get(key.as_str()).copied().filter(|&r| naming.defined(r)));
        }
        names::export_names(&mut naming, &roots, &mut queue)?;
        let inputs = &objects[..synthetic_object];
        let features = bald_wasm_features::features::collect(opts, inputs, &active).or_else(|_| {
            bald_wasm_features::features::collect_after(opts, inputs, &active, std::mem::take(&mut naming.found.errors))
        })?;
        naming.optional = true;
        names::export_names(&mut naming, &opts.export_if_defined, &mut queue)?;
        (naming.found, features)
    };
    let Found { mut runtime_exports, exports, want_ctors, missing_stubs, errors: mut export_errors } = found;
    if !missing_stubs.is_empty() {
        export_errors.extend(missing_dependencies(missing_stubs, stub_requirements, &objects));
        let errors = export_errors;
        return Err(bald_error::resolution(diagnostics.apply_error_limit(errors).join("\n\n")));
    }
    if opts.multithreaded() && opts.export_all {
        runtime_exports.extend(runtime);
    }
    // Without shared memory, wasm-ld defines an immutable __tls_base, the
    // start of the TLS block, when it is used or --export-all asks for it.
    if opts.export_all && !opts.relocatable() && !opts.cooperative_threading() && !defs.contains_key("__tls_base") {
        runtime_exports.insert(RuntimeExport::Global(SyntheticGlobal::TlsBase));
    }
    // wasm-ld 23 defines a non-PIC __memory_base and __table_base, as
    // immutable globals, for --export-all, for an export naming them (above),
    // or for a reference to them (see bald-wasm-imports).
    if !opts.pic() && !opts.relocatable() && opts.export_all {
        for base in [SyntheticGlobal::MemoryBase, SyntheticGlobal::TableBase] {
            if !defs.contains_key(base.name()) {
                runtime_exports.insert(RuntimeExport::Global(base));
            }
        }
    }
    // Current wasm-ld's non-PIC __stack_pointer has default visibility, so
    // --export-dynamic exports it as --export-all does (when the inputs allow
    // mutable globals; see bald-wasm-image-sections).
    if !opts.pic()
        && !opts.relocatable()
        && (opts.export_all || opts.export_dynamic)
        && !defs.contains_key(opts.stack_pointer_name())
    {
        runtime_exports.insert(RuntimeExport::Global(opts.stack_pointer()));
    }
    // As in wasm-ld, -u only extracts archive members: it does not keep the
    // symbol alive for garbage collection.
    if !opts.trace_symbols.is_empty() {
        for library in &libraries {
            for name in library.exports.keys().filter(|name| opts.trace_symbols.contains(*name)) {
                opts.trace_line(format!("{}: definition of {name}", library.name));
            }
        }
        for name in linker_names.iter().filter(|name| opts.trace_symbols.contains(*name)) {
            if exports.contains_key(name)
                || objects[..synthetic_object]
                    .iter()
                    .zip(&active)
                    .any(|(object, &on)| on && object.symbols.iter().any(|s| s.undefined() && s.name == name))
            {
                opts.trace_line(format!("<internal>: definition of {name}"));
            }
        }
    }
    let heap_referenced = heap_referenced && linker_names.contains("__heap_base");
    let destructors = defs.get("__wasm_call_dtors").copied();
    let dtors = destructors.filter(|_| opts.command_dtors(ctors_used));
    if let Some(r) = dtors {
        ensure!(function_signature_is(&objects, r, &[])?, "destructor dispatcher must have type () -> ()");
        queue.push(r);
    } else if roots.iter().any(|root| root == "__wasm_call_dtors") {
        // wasm-ld looks for the destructors before it loads the member with them. If only that member mentions
        // the constructors, it stays, though commands don't call it.
        queue.extend(destructors.filter(|&(object, symbol)| !objects[object].symbols[symbol].undefined()));
    }
    // As in wasm-ld, cooperative threading keeps the definitions of the
    // functions its startup code calls to set and find the TLS block.
    if opts.cooperative_threading() && !opts.relocatable() {
        for name in ["__wasm_set_tls_base", "__wasm_get_tls_base"] {
            queue.extend(
                defs.get(name).copied().filter(|&(object, symbol)| !objects[object].symbols[symbol].undefined()),
            );
        }
    }
    timer.phase("wasm-roots");
    let prepared = Prepared {
        selection: SelectionState {
            linker_names,
            active,
            address_limit,
            archive_pool,
            defs,
            dtors,
            exports,
            libraries,
            memory64,
            objects,
            pointer_type,
            resolution_cache,
            runtime_exports,
            section_bounds,
            signature_stubs,
            suppressed_exports,
            heap_referenced,
            synthetic_object,
            table64,
            want_ctors,
        },
        queue,
        opts,
        diagnostics,
        timer,
    };
    Ok((prepared, features, export_errors))
}
