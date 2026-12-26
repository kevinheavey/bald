use crate::{
    Options,
    object::{Import, Stub, Symbol},
};
use anyhow::{Result, bail, ensure};
use bald_input_archive::display_name as member;
use bald_wasm_dso::dso::ExportType;
use bald_wasm_got_module::GotModule;
use bald_wasm_import_names::synthetic::synthetic_global;
use bald_wasm_import_names::{
    check_tls_signature, import_names_from_libraries, reached_absolutely, signature_conflicts, spelling,
    undefined_function_traits,
};
use bald_wasm_metadata::metadata::display_name;
use bald_wasm_object::object::Object;
use bald_wasm_options::{RuntimeExport, SyntheticGlobal};
use bald_wasm_resolution::link::{function_type_index, import_mismatch, symbol_ref};
use bald_wasm_select::select::add_export;
use bald_wasm_signature_stubs::function_signature_is;
use bald_wasm_wrap::wrap::{import_spelling, output_name};
use hashbrown::{HashMap, HashSet};
use std::collections::{BTreeMap, BTreeSet};
pub struct ImportsInputs<'ctx, 'a> {
    pub selection: &'ctx mut bald_wasm_gc_types::NumberedSelection<'a>,
    pub lazy_data: HashSet<&'a str>,
    pub diagnostics: &'ctx bald_args_diagnostics::Diagnostics,
    pub live_code: &'ctx bald_wasm_values::reachable::Reachable,
    pub live_data: &'ctx bald_wasm_values::reachable::Reachable,
    pub live_globals: &'ctx BTreeSet<(usize, usize)>,
    pub live_symbols: bald_wasm_values::reachable::Reachable,
    pub opts: &'ctx Options,
    pub shared_definitions: hashbrown::HashMap<String, usize>,
    pub timer: &'ctx mut bald_timing::Timer,
    /// The types of `__wasm_set_tls_base` and, with cooperative threading,
    /// `__wasm_get_tls_base`.
    pub tls_type: u32,
    pub get_tls_base_type: Option<u32>,
    pub stubs: hashbrown::HashMap<String, Vec<String>>,
    /// The constructors `__wasm_call_ctors` calls, by priority.
    pub constructors: &'ctx [(u32, (usize, usize))],
    /// Where wasm-ld first meets each name IR refers to without defining it.
    pub ir_references: &'ctx hashbrown::HashMap<String, usize>,
}
pub struct Imports<'a> {
    /// Collected TLS synthetics, named as in wasm-ld's --print-gc-sections.
    pub collected_tls: bald_wasm_options::CollectedTls,
    pub dynamic_got: BTreeMap<(usize, usize), u32>,
    pub global_imports: Vec<bald_wasm_object::object::Import<'a>>,
    pub imports: Vec<(bald_wasm_object::object::Import<'a>, u32)>,
    pub init_tls: bool,
    pub symbols: Vec<(usize, usize)>,
    pub synthetic_global_ids: hashbrown::HashMap<SyntheticGlobal, u32>,
    pub synthetic_globals: Vec<(SyntheticGlobal, bool)>,
    pub tag_imports: Vec<(bald_wasm_object::object::Import<'a>, u32)>,
    pub values: bald_wasm_values::values::SymbolValues,
    pub weak_functions: Vec<Stub>,
    /// Missing functions that share another's stub, with its position.
    pub stub_aliases: Vec<(&'a str, u32)>,
}
pub fn run<'ctx, 'a>(input: ImportsInputs<'ctx, 'a>) -> Result<Imports<'a>> {
    let ImportsInputs {
        selection,
        lazy_data,
        diagnostics,
        live_code,
        live_data,
        live_globals,
        live_symbols,
        opts,
        shared_definitions,
        timer,
        tls_type,
        get_tls_base_type,
        stubs,
        constructors,
        ir_references,
    } = input;
    let inputs = selection.objects.view();
    let objects = inputs.objects();
    let type_maps = inputs.rows();
    let active = selection.objects.view().active();
    let defs = &selection.defs;
    let libraries = &selection.libraries;
    let resolution_cache = &selection.resolution_cache;
    let exports = &mut selection.exports;
    let memory64 = selection.memory64;
    let pointer_type = selection.pointer_type;
    let resolve = |r| resolution_cache.resolve(r, || bald_wasm_resolution::link::resolve(objects, defs, r));
    let mut imports = Vec::<(Import, u32)>::new();
    let mut import_ids = HashMap::new();
    let mut symbols = live_symbols.into_sorted_positions();
    let mut import_symbols = bald_wasm_import_identities::FunctionImports::new(&symbols);
    let import_names = import_names_from_libraries(objects, active, defs, |name| {
        shared_definitions.contains_key(output_name(opts, name))
    })?;
    let mut tls_base_functions = HashSet::new();
    if let Some(get_type) = get_tls_base_type.filter(|_| !opts.relocatable()) {
        for (name, ty) in [("__wasm_set_tls_base", tls_type), ("__wasm_get_tls_base", get_type)] {
            if let Some(&r) = defs.get(name).filter(|&&(o, s)| !objects[o].symbols[s].undefined()) {
                check_tls_signature(objects, r, memory64, name)?;
                continue;
            }
            let index = imports.len() as u32;
            import_ids.insert(("env", name, ty), index);
            import_symbols.insert(name, (index, ty), None);
            imports.push((Import { module: "env", name, ty: 0 }, ty));
            tls_base_functions.insert(name);
        }
        for o in (objects.iter().zip(active)).filter(|(_, a)| **a).map(|(o, _)| o) {
            let uses_global = o.symbols.iter().any(|s| {
                s.kind == 2
                    && s.undefined()
                    && s.name == "__stack_pointer"
                    && o.globals.get(s.index as usize).is_some_and(|g| g.module == "env")
            });
            ensure!(
                !uses_global,
                "{}: object file uses globals for thread context, but \
                 --cooperative-threading was specified",
                member(&o.name)
            );
        }
    }
    // PIC address-only references use GOT.func; calls need a function import.
    let called_directly = std::cell::OnceCell::new();
    let exported_functions = std::cell::OnceCell::new();
    let called_directly = || {
        called_directly.get_or_init(|| {
            bald_wasm_import_names::direct_calls(
                objects,
                active,
                live_code.iter(),
                live_data.iter(),
                live_globals,
                resolve,
            )
        })
    };
    // Cache lazily: a strong reference wins even in collected code, as in wasm-ld.
    let strong_names = std::cell::OnceCell::new();
    let weak = |s: &Symbol| {
        s.weak()
            && !strong_names
                .get_or_init(|| {
                    let weakly_referenced: HashSet<&str> = (symbols.iter())
                        .map(|r| &objects[r.0].symbols[r.1])
                        .filter(|s| s.undefined() && s.weak())
                        .map(|s| s.name)
                        .collect();
                    (objects.iter().zip(active))
                        .filter(|(_, active)| **active)
                        .flat_map(|(o, _)| &o.symbols)
                        .filter(|s| s.undefined() && !s.weak() && !s.local())
                        .filter(|s| weakly_referenced.contains(s.name))
                        .map(|s| s.name)
                        .collect::<HashSet<_>>()
                })
                .contains(s.name)
    };
    let mut address_only = hashbrown::HashSet::new();
    let mut hidden_undefined = HashSet::new(); // Zero, never imported.
    // A hidden unresolved function needs no GOT.func; one IR refers to is called.
    // To wasm-ld, a name that an archive still offers is not hidden.
    let traits_cell = std::cell::OnceCell::new();
    let traits = |i: usize, s: &bald_wasm_object::object::Symbol<'_>| {
        s.kind == 0
            && s.undefined()
            && traits_cell.get_or_init(|| undefined_function_traits(objects, active, ir_references))[i].contains(s.name)
    };
    // A library's definition replaces the reference and its visibility.
    let hidden = |s: &bald_wasm_object::object::Symbol<'_>| {
        traits(0, s) && !lazy_data.contains(s.name) && !shared_definitions.contains_key(output_name(opts, s.name))
    };
    let absolute = std::cell::OnceCell::new();
    let mut values = crate::values::SymbolValues::for_sorted_keys(objects.len(), &symbols);
    let mut synthetic_globals = Vec::new();
    let mut synthetic_global_ids = HashMap::new();
    let mut weak_functions = Vec::new();
    let mut init_tls = false;
    // References that share an import but not its type, reported after
    // signature conflicts, which wasm-ld words as such.
    let mut import_mismatches = Vec::new();
    let mut tag_imports = Vec::<(Import, u32)>::new();
    let mut tag_import_ids = HashMap::new();
    let mut tag_symbols = HashMap::<&str, u32>::new();
    let mut global_imports = Vec::<Import>::new();
    let mut global_import_ids = HashMap::new();
    let mut global_symbol_ids = HashMap::new();
    let mut global_symbols = HashMap::<&str, u32>::new();
    let mut dynamic_got = BTreeMap::new();
    let mut synthetic_refs = Vec::new();
    // Like wasm-ld, the stack pointer is imported only when code uses it,
    // or always without garbage collection, which keeps every synthetic.
    let stack_pointer = || {
        !opts.module.gc.enabled()
            || symbols.iter().any(|r| {
                let s = &objects[r.0].symbols[r.1];
                s.kind == 2 && s.undefined() && s.name == opts.stack_pointer_name()
            })
    };
    if opts.pic() {
        // With cooperative threading the stack pointer is the immutable value
        // each thread starts from.
        for (name, mutable) in [
            (opts.stack_pointer_name(), !opts.cooperative_threading()),
            ("__memory_base", false),
            ("__table_base", false),
            ("__table_base32", false),
        ] {
            if name == "__table_base32" && !(memory64 && !selection.table64) {
                continue;
            }
            if name == opts.stack_pointer_name() && !stack_pointer() {
                continue;
            }
            global_import_ids.insert(("env", name), global_imports.len() as u32);
            global_imports.push(Import {
                module: "env",
                name,
                ty: u32::from(if name == "__table_base32" { 0x7f } else { pointer_type }) | (u32::from(mutable) << 8),
            });
        }
    }
    // PIC/import-dynamic policy permits imports; a library also supplies its
    // own definitions without relaxing the policy for other undefined names.
    let dynamic = opts.import_dynamic() || opts.pic();
    let report_dynamic = opts.pic() && opts.reports_unresolved();
    let mut dynamic_unresolved = Vec::new();
    // The objects whose live code or data call each missing --wrap wrapper.
    let wrapper_callers = std::cell::LazyCell::new(|| {
        let mut callers: HashMap<(usize, usize), BTreeSet<usize>> = HashMap::new();
        let code = live_code.iter().map(|(oi, ci)| (oi, &objects[oi].code[ci]));
        for (oi, chunk) in code.chain(live_data.iter().map(|(oi, di)| (oi, &objects[oi].data[di]))) {
            for i in objects[oi].relocs(chunk).iter().filter_map(|rel| rel.symbol_index()) {
                let r = resolve(symbol_ref(oi, i));
                if bald_wasm_wrap::wrap::is_missing_wrapper(&objects[r.0]) {
                    callers.entry(r).or_default().insert(oi);
                }
            }
        }
        callers
    });
    // A missing --wrap wrapper is undefined in the object that wrapping adds
    // for it, so name the objects that call it instead.
    let undefined = |r: (usize, usize)| {
        let name = display_name(
            bald_wasm_wrap::wrap::output_name(opts, objects[r.0].symbols[r.1].name),
            opts.diagnostics.demangle,
        );
        let mut referrers = BTreeSet::from([r.0]);
        if bald_wasm_wrap::wrap::is_missing_wrapper(&objects[r.0])
            && let Some(callers) = wrapper_callers.get(&r)
        {
            referrers.clone_from(callers);
        }
        (referrers.into_iter())
            .map(|oi| {
                let file = objects[oi].origin(objects[r.0].symbols[r.1].name);
                let note = bald_wasm_import_names::lto_note(file);
                let message = format!("{}: undefined symbol: {name}{note}", member(file));
                ((oi, r.1), message) // In reference order, as wasm-ld reports them.
            })
            .collect::<Vec<_>>()
    };
    let mut check_dynamic = |symbol: &Symbol<'a>, r, allowed: bool| {
        if report_dynamic && !allowed && !weak(symbol) {
            dynamic_unresolved.extend(undefined(r));
        }
    };
    let warn_unresolved = opts.warns_unresolved() && !opts.pic();
    let mut warned = BTreeSet::new();
    let mut warn = |symbol: &Symbol, r| {
        if warn_unresolved && !weak(symbol) {
            for (_, message) in undefined(r) {
                if warned.insert(message.clone()) {
                    diagnostics.warn(format_args!("{message}"));
                }
            }
        }
    };
    let mut unresolved_errors = BTreeSet::new();
    // --import-undefined imports only functions; as in wasm-ld, other
    // undefined symbols are imported only when the policy does not make them
    // errors (--allow-undefined, ignore-all, or with a warning).
    let allow_undefined_other = opts.unresolved.import_undefined && (opts.ignore_undefined() || warn_unresolved);
    for (position, r) in symbols.iter().enumerate() {
        let o = &objects[r.0];
        let s = &o.symbols[r.1];
        if !s.undefined() {
            continue;
        }
        let file = std::fmt::from_fn(|f| f.write_str(&member(o.origin(s.name))));
        let clash = |what: &str| import_mismatch(objects, what, &symbols, *r);
        let explicit_name = bald_wasm_import_names::explicit_name(&import_names, s);
        let external = output_name(opts, s.name);
        // As in wasm-ld, a stub or archive `.imports` name may stay undefined, whatever its kind.
        let allowed = || opts.allowed_undefined.contains(external) || (s.kind != 0 && stubs.contains_key(external));
        let shared = shared_definitions.get(external);
        let dynamic = dynamic || shared.is_some();
        if let Some(&index) = shared {
            let library = &libraries[index];
            let export = &library.exports[external];
            let tls = export.flags & 0x100 != 0;
            let declared_tls =
                s.flags & 0x100 != 0 || (s.kind == 1 && tls && bald_wasm_resolution::link::may_be_tls(objects, *r));
            ensure!(s.kind != 1 || declared_tls == tls, "TLS attribute mismatch for {} in {}", s.name, library.name);
            ensure!(
                !tls || (opts.shared_memory() && s.kind == 1 && declared_tls),
                "dynamic TLS import {} requires a TLS declaration and --shared-memory",
                s.name
            );
            let compatible = match (s.kind, export.kind) {
                (0, ExportType::Function(index)) => {
                    !opts.diagnostics.check_shared_signatures
                        || library.types.equivalent(index, &o.type_info, function_type_index(objects, *r)?)
                }
                (1, ExportType::Global(ty)) => ty == u32::from(pointer_type),
                (2, ExportType::Global(ty)) => {
                    crate::types::same_value(ty, &library.types, o.globals[s.index as usize].ty, &o.type_info)
                }
                (4, ExportType::Tag(index)) => {
                    library.types.equivalent(index, &o.type_info, o.tag_imports[s.index as usize].ty)
                }
                _ => false,
            };
            ensure!(compatible, "shared-library symbol type mismatch for {} in {}", s.name, library.name);
        }
        match (s.kind, s.name) {
            (0, "__wasm_call_ctors") => {
                ensure!(function_signature_is(objects, *r, &[])?, "{file}: invalid __wasm_call_ctors signature");
                selection.want_ctors = true;
            }
            (0, name) if tls_base_functions.contains(name) => {
                let (index, _) = import_symbols.get(name, position).unwrap();
                // Clang 23's wasm64-wasip3 objects declare these with i32
                // values; wasm-ld then writes an invalid module.
                check_tls_signature(objects, *r, memory64, name)?;
                values.insert(*r, u64::from(index));
            }
            (2, name @ ("__memory_base" | "__table_base" | "__stack_pointer" | "__init_stack_pointer"))
                if opts.pic() && global_import_ids.contains_key(&("env", name)) =>
            {
                // LLVM objects may declare base globals mutable. The PIC ABI
                // supplies immutable bases; the stack pointer remains mutable.
                let index = global_import_ids[&("env", name)];
                ensure!(
                    o.globals[s.index as usize].ty & 0xff == u32::from(pointer_type)
                        && (name != "__stack_pointer" || o.globals[s.index as usize].ty & 0x100 != 0)
                        && (name != "__init_stack_pointer" || o.globals[s.index as usize].ty & 0x100 == 0),
                    "invalid PIC global type for {name} in {}: {:#x}, expected {:#x}",
                    member(&o.name),
                    o.globals[s.index as usize].ty,
                    global_imports[index as usize].ty
                );
                values.insert(*r, u64::from(index));
            }
            (0, "__wasm_init_tls") if opts.multithreaded() => {
                ensure!(
                    function_signature_is(objects, *r, &[u32::from(pointer_type)])?,
                    "{file}: invalid __wasm_init_tls signature"
                );
                init_tls = true;
            }
            // With cooperative threading, wasm-ld names its stack pointer and
            // TLS base for their initial values.
            (2, name) if let Some(global) = synthetic_global(opts, name) => {
                ensure!(
                    opts.multithreaded() || !matches!(name, "__tls_size" | "__tls_align"),
                    "{name} requires --shared-memory"
                );
                let mutable = o.globals[s.index as usize].ty & 0x100 != 0;
                let constant_base = !opts.pic() && matches!(name, "__memory_base" | "__table_base");
                if opts.multithreaded() && (name.starts_with("__tls_") || name == "__init_tls_base") {
                    ensure!(mutable == (name == opts.tls_base_name()), "{file}: invalid mutability for {name}");
                }
                ensure!(
                    o.globals[s.index as usize].ty == u32::from(pointer_type) | (u32::from(mutable) << 8),
                    "{file}: invalid {name} type: {:#x}",
                    o.globals[s.index as usize].ty
                );
                let next = synthetic_globals.len() as u32;
                let id = *synthetic_global_ids.entry(global).or_insert_with(|| {
                    synthetic_globals.push((global, mutable && !constant_base));
                    next
                });
                ensure!(name != "__stack_pointer" || mutable, "{file}: stack pointer must be mutable");
                ensure!(name != "__init_stack_pointer" || !mutable, "{file}: __init_stack_pointer must be immutable");
                ensure!(
                    constant_base || synthetic_globals[id as usize].1 == mutable,
                    "{file}: global type mismatch for {name}"
                );
                synthetic_refs.push((*r, id));
            }
            // An undefined table is an import the object spells out, whether
            // its symbol name is explicit or taken from the import, as the
            // tool conventions allow (LLD #198509): unlike a function or data
            // reference, no compiler leaves one undefined by mistake.
            (5, _) => {}
            (1, name) if selection.linker_names.contains(name) => {}
            // Dynamic weak data stays loader-supplied unless hidden.
            (1, _)
                if (weak(s)
                    && (!dynamic || (shared.is_none() && (s.flags & 4 != 0 || lazy_data.contains(s.name)))))
                    || (!dynamic && (opts.ignore_undefined() || warn_unresolved || allowed())) =>
            {
                if !allowed() {
                    warn(s, *r);
                }
                if dynamic {
                    hidden_undefined.insert(*r);
                }
                values.insert(*r, 0);
            }
            // wasm-ld imports data the loader supplies only for relocations
            // other than self-relative pointers, which treat it as at 0.
            (1, _)
                if dynamic
                    && !opts.pic()
                    && !absolute
                        .get_or_init(|| reached_absolutely(objects, live_code.iter(), live_data.iter(), resolve))
                        .contains(r) =>
            {
                values.insert(*r, 0);
            }
            (1, _) if dynamic => {
                let stub = || stubs.contains_key(external);
                check_dynamic(s, *r, shared.is_some() || allowed() || stub());
                let key = (GotModule::Mem.name(), s.name);
                let index = *global_import_ids.entry(key).or_insert_with(|| {
                    let index = global_imports.len() as u32;
                    global_imports.push(Import {
                        module: GotModule::Mem.name(),
                        name: external,
                        ty: 0x100 | u32::from(pointer_type),
                    });
                    index
                });
                dynamic_got.insert(*r, index);
                values.insert(*r, 0);
            }
            // As in wasm-ld, only an explicit import name exempts an undefined
            // function; its import module just names where the import comes
            // from. Ignore-all and warned calls still use stubs in PIC output, but for weak
            // functions, which the loader may provide; an explicit import
            // policy or shared provider binds calls to the import instead.
            (0, _)
                if (weak(s) && shared.is_none() && (!opts.pic() || s.flags & 4 != 0))
                    || ((opts.ignore_undefined() || opts.warns_unresolved())
                        && shared.is_none()
                        && !(opts.pic() && weak(s))
                        && !opts.unresolved.import_undefined
                        && !allowed()
                        && !stubs.contains_key(external)
                        && !explicit_name) =>
            {
                // PIC output warns of it with the loader-supplied names.
                warn(s, *r);
                check_dynamic(s, *r, false);
                if dynamic && s.flags & 4 != 0 {
                    hidden_undefined.insert(*r);
                }
                let ty = type_maps[r.0][o.imports[s.index as usize].ty as usize];
                weak_functions.push((*r, ty, weak(s)));
                opts.trace_weak_definition(s.name, weak(s));
                // wasm-ld keeps an unused PIC import while calls bind to the stub.
                if opts.pic() && (opts.ignore_undefined() || opts.warns_unresolved()) && called_directly().contains(r) {
                    let import = import_spelling(opts, spelling(&import_names, s.name, &o.imports[s.index as usize]));
                    import_ids.entry((import.module, import.name, ty)).or_insert_with(|| {
                        imports.push((import, ty));
                        imports.len() as u32 - 1
                    });
                }
            }
            (0, _)
                if dynamic
                    || opts.unresolved.import_undefined
                    || allowed()
                    || stubs.contains_key(external)
                    || explicit_name =>
            {
                check_dynamic(
                    s,
                    *r,
                    shared.is_some()
                        || opts.unresolved.import_undefined
                        || allowed()
                        || stubs.contains_key(external)
                        || explicit_name,
                );
                // A function a shared library on the command line defines
                // is imported, as in wasm-ld, even when only its address
                // (a GOT.func entry) is used.
                if opts.pic()
                    && shared.is_none()
                    && !called_directly().contains(r)
                    && !hidden(s)
                    && !traits(1, s)
                    && !exported_functions.get_or_init(|| exports.values().copied().collect::<HashSet<_>>()).contains(r)
                {
                    address_only.insert(*r);
                    continue;
                }
                let import = &o.imports[s.index as usize];
                let ty = type_maps[r.0][import.ty as usize];
                let index = if let Some((index, old_ty)) = import_symbols.get(s.name, position) {
                    if old_ty != ty {
                        import_mismatches.push(s.name);
                    }
                    index
                } else {
                    let import = import_spelling(opts, spelling(&import_names, s.name, import));
                    let index = *import_ids.entry((import.module, import.name, ty)).or_insert_with(|| {
                        imports.push((import.clone(), ty));
                        imports.len() as u32 - 1
                    });
                    import_symbols.insert(s.name, (index, ty), Some(position));
                    index
                };
                values.insert(*r, u64::from(index));
            }
            // Explicit import names, rather than modules alone, exempt globals and tags.
            (2 | 4, _) if dynamic || allow_undefined_other || allowed() || explicit_name => {
                check_dynamic(s, *r, shared.is_some() || allow_undefined_other || allowed() || explicit_name);
                if !allowed() && !explicit_name {
                    warn(s, *r);
                }
                if s.kind == 2 {
                    let import = &o.globals[s.index as usize];
                    let ty = bald_wasm_value_types::remap_value(import.ty, &type_maps[r.0])?;
                    // As in wasm-ld, the first reference names the import.
                    let index = if let Some(&index) = global_symbols.get(s.name) {
                        ensure!(global_imports[index as usize].ty == ty, clash("global import type"));
                        index
                    } else {
                        let import = import_spelling(opts, spelling(&import_names, s.name, import));
                        let key = (import.module, import.name, ty);
                        let index = *global_symbol_ids.entry(key).or_insert_with(|| {
                            global_imports.push(Import { ty, ..import.clone() });
                            global_imports.len() as u32 - 1
                        });
                        global_symbols.insert(s.name, index);
                        index
                    };
                    values.insert(*r, u64::from(index));
                } else {
                    let import = &o.tag_imports[s.index as usize];
                    let ty = type_maps[r.0][import.ty as usize];
                    let index = if let Some(&index) = tag_symbols.get(s.name) {
                        ensure!(tag_imports[index as usize].1 == ty, clash("tag type"));
                        index
                    } else {
                        let import = import_spelling(opts, spelling(&import_names, s.name, import));
                        let key = (import.module, import.name, ty);
                        let index = *tag_import_ids.entry(key).or_insert_with(|| {
                            tag_imports.push((import.clone(), ty));
                            tag_imports.len() as u32 - 1
                        });
                        tag_symbols.insert(s.name, index);
                        index
                    };
                    values.insert(*r, u64::from(index));
                }
            }
            _ => unresolved_errors.extend(undefined(*r)),
        }
    }
    let aliases = import_symbols.finish();
    signature_conflicts(objects, active, resolve)?;
    if let Some(name) = import_mismatches.first() {
        anyhow::bail!("import signature mismatch for {name}");
    }
    // Such a function has no index of its own; GOT relocations use its
    // GOT.func import.
    if !address_only.is_empty() {
        symbols.retain(|r| !address_only.contains(r));
    }
    let dynamic_errors = !opts.warns_unresolved() && !dynamic_unresolved.is_empty();
    for (at, message) in dynamic_unresolved {
        if !opts.warns_unresolved() {
            unresolved_errors.insert((at, message));
        } else if warned.insert(message.clone()) {
            diagnostics.warn(format_args!("{message}"));
        }
    }
    if !(unresolved_errors.is_empty()) {
        return Err(bald_error::resolution(format!(
            "{}{}",
            diagnostics.apply_error_limit(unresolved_errors.into_iter().map(|(_, m)| m).collect()).join("\n\n"),
            if dynamic_errors {
                "\nnote: --shared and --pie links import undefined symbols only with \
             --unresolved-symbols=import-dynamic"
            } else {
                ""
            }
        )));
    }
    // Without PIC, only a library's symbols, or every undefined one with
    // import-dynamic, get addresses from the loader; the module gives any
    // other imported function a table slot of its own.
    let from_loader = |name: &str| opts.import_dynamic() || shared_definitions.contains_key(output_name(opts, name));
    // As in wasm-ld, neither PIC output nor a symbol whose address the
    // loader supplies admits an absolute table index or memory address in a
    // live chunk, in code or in data.
    if opts.pic() || opts.import_dynamic() || !libraries.is_empty() {
        let imported = |r: (usize, usize)| {
            let s = &objects[r.0].symbols[r.1];
            s.undefined()
                && match s.kind {
                    0 => values.get(&r).is_some() && from_loader(s.name),
                    1 => dynamic_got.contains_key(&r),
                    _ => false,
                }
        };
        // wasm-ld scans each object's functions, then its data segments.
        let mut chunks: Vec<_> = (live_code.iter())
            .map(|(oi, ci)| (oi, &objects[oi].code[ci]))
            .chain(live_data.iter().map(|(oi, di)| (oi, &objects[oi].data[di])))
            .collect();
        chunks.sort_by_key(|&(oi, _)| oi);
        let mut errors = Vec::new();
        for (oi, chunk) in chunks {
            for rel in objects[oi].relocs(chunk) {
                let kind = match rel.kind {
                    1 => "TABLE_INDEX_SLEB",
                    3 => "MEMORY_ADDR_LEB",
                    4 => "MEMORY_ADDR_SLEB",
                    14 => "MEMORY_ADDR_LEB64",
                    15 => "MEMORY_ADDR_SLEB64",
                    18 => "TABLE_INDEX_SLEB64",
                    _ => continue,
                };
                let Some(index) = rel.symbol_index() else { continue };
                if opts.pic() || imported(resolve(symbol_ref(oi, index))) {
                    errors.push(format!(
                        "{}: relocation R_WASM_{kind} cannot be used against symbol `{}`; \
                         recompile with -fPIC",
                        member(&objects[oi].name),
                        display_name(objects[oi].symbols[index.0 as usize].name, opts.diagnostics.demangle)
                    ));
                }
            }
        }
        ensure!(errors.is_empty(), "{}", diagnostics.apply_error_limit(errors).join("\n\n"));
    }
    if opts.pic() {
        // Compilers do not put these in code; wasm-ld would write them
        // without the memory or table base.
        for (oi, ci) in live_code.iter() {
            ensure!(
                !objects[oi].relocs(&objects[oi].code[ci]).iter().any(|r| matches!(r.kind, 2 | 5 | 16 | 19)),
                "PIC output requires position-independent code; compile with -fPIC"
            );
        }
    }
    aliases.publish(resolution_cache);
    let (mut got_order, mut weak) = (Vec::new(), false);
    if opts.pic() {
        let mut imported_addresses = Vec::new();
        let mut seen_addresses = HashSet::new();
        let mut chunks: Vec<_> = live_code
            .iter()
            .map(|(oi, ci)| (oi, false, ci))
            .chain(live_data.iter().map(|(oi, di)| (oi, true, di)))
            .collect();
        chunks.sort_unstable();
        for (oi, is_data, index) in chunks {
            let chunk = if is_data { &objects[oi].data[index] } else { &objects[oi].code[index] };
            for rel in objects[oi].relocs(chunk) {
                // A self-relative pointer (LOCREL) has no runtime relocation.
                let relative = matches!(rel.kind, 23 | 27);
                if !matches!(rel.kind, 2 | 5 | 7 | 13 | 16 | 19) && !relative {
                    continue;
                }
                let Some(index) = rel.symbol_index() else { continue };
                let r = resolve(symbol_ref(oi, index));
                let s = &objects[r.0].symbols[r.1];
                // bald defines these functions itself. As in wasm-ld, the
                // address of __wasm_init_tls is always the module's own:
                // each thread runs every module's. __wasm_call_ctors is
                // like any definition here, which a shared library exports
                // and the loader may preempt.
                let init_tls = s.kind == 0 && s.name == "__wasm_init_tls" && opts.multithreaded() && s.undefined();
                let synthetic = init_tls || (s.kind == 0 && s.name == "__wasm_call_ctors");
                let preempted = matches!(s.kind, 0 | 1)
                    && !s.absolute()
                    && ((s.undefined() && !synthetic && !hidden_undefined.contains(&r) && !hidden(s))
                        || (opts.shared()
                            && !opts.symbolic
                            && !init_tls
                            && !s.local()
                            && s.flags & 4 == 0
                            && !hidden(s)
                            // Without threads a library's TLS is its own
                            // data, which no loader convention resolves
                            // through GOT.mem: use an internal entry.
                            && (s.flags & 0x100 == 0 || opts.multithreaded())));
                // The field moves with __memory_base; null and absolute addresses do not.
                if relative && (preempted || s.undefined() || s.absolute()) {
                    let why = if preempted { "the loader may preempt" } else { "has no address in this module" };
                    bail!("{}: a relative pointer cannot reach {}, which {why}", objects[oi].name, s.name);
                }
                if preempted && !relative && seen_addresses.insert(r) {
                    imported_addresses.push(r);
                }
            }
        }
        let renamed: HashSet<_> = objects
            .iter()
            .enumerate()
            .flat_map(|(oi, object)| object.exports.iter().map(move |&(_, index)| (oi, index)))
            .collect();
        for r in imported_addresses {
            let s = &objects[r.0].symbols[r.1];
            // A name whose first-seen signature variant lost is wasm-ld's
            // stub, which it does not export.
            if !s.undefined()
                && !(s.kind == 0
                    && (renamed.contains(&(r.0, s.index)) || selection.suppressed_exports.contains(s.name)))
            {
                // Explicit export names also govern definitions reached by GOT lookup.
                add_export(exports, output_name(opts, s.name).into(), r)?;
            }
            let module = if s.kind == 0 { GotModule::Func } else { GotModule::Mem }.name();
            let index = *global_import_ids.entry((module, output_name(opts, s.name))).or_insert_with(|| {
                global_imports.push(Import {
                    module,
                    name: output_name(opts, s.name),
                    ty: 0x100 | u32::from(pointer_type),
                });
                global_imports.len() as u32 - 1
            });
            dynamic_got.insert(r, index);
            got_order.push(index);
        }
        weak = opts.shared() && {
            let (globals, tags) = (&mut global_imports, &mut tag_imports);
            bald_wasm_import_names::weak_definitions(opts, objects, &symbols, type_maps, globals, tags)?
        };
    }
    // Static import-dynamic output uses the loader's table indices in code
    // and every initializer, including per-thread TLS initializers.
    if (opts.import_dynamic() || !libraries.is_empty()) && !opts.pic() {
        let code = live_code.iter().map(|(oi, ci)| (oi, false, ci));
        let mut chunks: Vec<_> = code.chain(live_data.iter().map(|(oi, di)| (oi, true, di))).collect();
        chunks.sort_unstable();
        for (oi, is_data, index) in chunks {
            let chunk = if is_data { &objects[oi].data[index] } else { &objects[oi].code[index] };
            for rel in objects[oi].relocs(chunk) {
                if matches!(rel.kind, 5 | 7 | 16)
                    && let Some(i) = rel.symbol_index()
                    && let Some(&index) = dynamic_got.get(&resolve(symbol_ref(oi, i)))
                {
                    got_order.push(index);
                    continue;
                }
                let Some(r) = rel.resolve_got_function(oi, resolve) else { continue };
                let s = &objects[r.0].symbols[r.1];
                if s.kind != 0 || !s.undefined() || values.get(&r).is_none() || hidden(s) || !from_loader(s.name) {
                    continue;
                }
                let index = *global_import_ids
                    .entry((GotModule::Func.name(), output_name(opts, s.name)))
                    .or_insert_with(|| {
                        global_imports.push(Import {
                            module: GotModule::Func.name(),
                            name: output_name(opts, s.name),
                            ty: 0x100 | u32::from(pointer_type),
                        });
                        global_imports.len() as u32 - 1
                    });
                dynamic_got.insert(r, index);
                got_order.push(index);
            }
        }
    }
    // Undefined data entries were discovered with symbols, before the
    // relocation walk. Place all GOT imports in first-reference order,
    // after the others.
    if (weak || !got_order.is_empty())
        && let Some(map) = bald_wasm_import_names::got_order::reorder(&mut global_imports, got_order)
    {
        dynamic_got.values_mut().for_each(|index| *index = map[*index as usize]);
        for &r in &symbols {
            if objects[r.0].symbols[r.1].kind == 2
                && let Some(&old) = values.get(&r)
            {
                values.insert(r, u64::from(map[old as usize]));
            }
        }
    }
    // An export or a stub library can name the non-PIC stack pointer when no
    // code uses it. Without garbage collection wasm-ld keeps it anyway.
    let named = |name| {
        opts.module.entry.as_deref() == Some(name)
            || (opts.exports.iter().chain(&opts.export_if_defined)).any(|n| n == name)
    };
    let runtime = &selection.runtime_exports;
    let exported = |g: SyntheticGlobal| named(g.name()) || runtime.contains(&RuntimeExport::Global(g));
    let stack_pointer = opts.stack_pointer();
    if !opts.pic()
        && !opts.relocatable()
        && (exported(stack_pointer) || opts.export_all || opts.export_dynamic || !opts.module.gc.enabled())
        && !defs.contains_key(stack_pointer.name())
        && !synthetic_global_ids.contains_key(&stack_pointer)
    {
        synthetic_global_ids.insert(stack_pointer, synthetic_globals.len() as u32);
        synthetic_globals.push((stack_pointer, !opts.cooperative_threading()));
    }
    // wasm-ld 23's non-PIC __memory_base and __table_base, which it defines
    // after its stack pointer for --export-all or an export naming them.
    for base in [SyntheticGlobal::MemoryBase, SyntheticGlobal::TableBase] {
        if !opts.pic()
            && !opts.relocatable()
            && (opts.export_all || exported(base))
            && !defs.contains_key(base.name())
            && !synthetic_global_ids.contains_key(&base)
        {
            synthetic_global_ids.insert(base, synthetic_globals.len() as u32);
            synthetic_globals.push((base, false));
        }
    }
    // Without garbage collection wasm-ld keeps a __tls_base an input leaves undefined (if only in debug info).
    let (tls_base, gc) = (SyntheticGlobal::TlsBase, opts.module.gc.enabled());
    let wants = |o: &Object<'_>| o.symbols.iter().any(|s| s.kind == 2 && s.undefined() && s.name == tls_base.name());
    let unswept = || objects.iter().zip(active).any(|(o, &a)| a && wants(o));
    if (opts.export_all || named(tls_base.name()) || !gc && unswept())
        && !opts.relocatable()
        && !opts.multithreaded()
        && !defs.contains_key(tls_base.name())
        && !synthetic_global_ids.contains_key(&tls_base)
    {
        synthetic_global_ids.insert(tls_base, synthetic_globals.len() as u32);
        synthetic_globals.push((tls_base, false));
    }
    // Without shared memory wasm-ld's __tls_base is an immutable constant.
    // PIC TLS lives in the module's own data, though, so there it is
    // __memory_base plus the TLS block's offset, set at startup in a
    // mutable global (see Options::startup_tls_base). wasm-ld 23 leaves out
    // __memory_base (PARITY.md); an --export-all __tls_base that nothing
    // uses stays its constant.
    if !opts.multithreaded() && !opts.relocatable() && !defs.contains_key(tls_base.name()) {
        let startup = opts.pic()
            && (synthetic_refs.iter().any(|&(_, id)| synthetic_globals[id as usize].0 == tls_base)
                || symbols.iter().any(|r| objects[r.0].symbols[r.1].flags & 0x100 != 0)
                || live_data.iter().any(|(oi, di)| objects[oi].data[di].tls));
        let next = synthetic_globals.len() as u32;
        let id = match synthetic_global_ids.get(&tls_base) {
            Some(&id) => Some(id),
            None if startup => {
                synthetic_global_ids.insert(tls_base, next);
                synthetic_globals.push((tls_base, true));
                Some(next)
            }
            None => None,
        };
        if let Some(id) = id {
            synthetic_globals[id as usize].1 = startup;
        }
    }
    // As in wasm-ld, garbage collection drops shared memory's TLS
    // synthetics that nothing uses or exports. wasm-ld still keeps
    // __tls_base for __wasm_init_memory, when there is one, although
    // --print-gc-sections lists it.
    let mut collected_tls = bald_wasm_options::CollectedTls::default();
    if opts.multithreaded() && !opts.relocatable() {
        // Cooperative threading keeps its TLS globals for the embedder.
        let kept = |name| {
            !opts.module.gc.enabled()
                || opts.export_all
                || named(name)
                || opts.module.entry.as_deref() == Some(name)
                || (opts.cooperative_threading() && name != "__wasm_init_tls")
        };
        init_tls |= kept("__wasm_init_tls");
        if !init_tls {
            collected_tls.init_tls = true;
        }
        let init_memory = live_data.iter().any(|(oi, di)| !objects[oi].runtime_data(di))
            || (symbols.iter()).any(|r| objects[r.0].symbols[r.1].common());
        for (global, mutable) in
            [(opts.tls_base(), true), (SyntheticGlobal::TlsSize, false), (SyntheticGlobal::TlsAlign, false)]
        {
            if synthetic_global_ids.contains_key(&global) {
                continue;
            }
            if !kept(global.name()) {
                collected_tls.globals.push(global);
                if !(global == opts.tls_base() && init_memory) {
                    continue;
                }
            }
            synthetic_global_ids.insert(global, synthetic_globals.len() as u32);
            synthetic_globals.push((global, mutable));
        }
    }
    // Synthetic globals follow creation order, regardless of the first
    // input reference. The tiny list is usually already ordered.
    let rank = |global: SyntheticGlobal| match global {
        SyntheticGlobal::StackPointer | SyntheticGlobal::InitStackPointer => 0,
        SyntheticGlobal::TlsBase | SyntheticGlobal::InitTlsBase if opts.multithreaded() => 1,
        SyntheticGlobal::TlsSize => 2,
        SyntheticGlobal::TlsAlign => 3,
        SyntheticGlobal::MemoryBase => 4,
        SyntheticGlobal::TableBase => 5,
        SyntheticGlobal::TlsBase | SyntheticGlobal::InitTlsBase => 6,
    };
    let reordered_globals = !synthetic_globals.is_sorted_by_key(|&(global, _)| rank(global));
    if reordered_globals {
        synthetic_globals.sort_by_key(|&(global, _)| rank(global));
        for (index, (global, _)) in synthetic_globals.iter().enumerate() {
            *synthetic_global_ids.get_mut(global).unwrap() = index as u32;
        }
    }
    for (r, index) in synthetic_refs {
        let index = if reordered_globals {
            let name = objects[r.0].symbols[r.1].name;
            synthetic_global_ids[&SyntheticGlobal::of(name).expect("a synthetic global's name")]
        } else {
            index
        };
        values.insert(r, u64::from(global_imports.len() as u32 + index));
    }
    let bald_wasm_stubs::Stubs { stubs: weak_functions, aliases: stub_aliases } = if weak_functions.is_empty() {
        bald_wasm_stubs::Stubs { stubs: Vec::new(), aliases: Vec::new() }
    } else {
        let initializers =
            !live_globals.is_empty() || objects.iter().zip(active).any(|(o, a)| *a && o.runtime_element_segments);
        let constructor_names = std::cell::OnceCell::<HashSet<&str>>::new();
        let names = || constructors.iter().map(|&(_, c)| objects[c.0].symbols[c.1].name).collect();
        bald_wasm_stubs::order_stubs(
            objects,
            live_code,
            live_data,
            |r| {
                // `__wasm_call_ctors` calls a missing weak constructor's
                // stub, as in wasm-ld.
                let name = objects[r.0].symbols[r.1].name;
                (initializers && called_directly().contains(&r))
                    || constructor_names.get_or_init(names).contains(name)
                    || exported_functions.get_or_init(|| exports.values().copied().collect()).contains(&r)
            },
            weak_functions,
        )
    };
    let imports_before_weak = imports.len();
    if opts.shared() {
        bald_wasm_import_names::weak_calls(
            opts,
            objects,
            &symbols,
            called_directly(),
            type_maps,
            &selection.suppressed_exports,
            &mut imports,
        )?;
    }
    if imports.len() > 1
        && (imports.len() != imports_before_weak || objects.iter().any(|object| !object.symbol_ranks.is_empty()))
        && let Some(map) = bald_wasm_import_names::function_order::reorder(
            opts,
            objects,
            active,
            &import_names,
            &mut imports,
            &symbols,
        )
    {
        values.renumber(symbols.iter().filter(|r| objects[r.0].symbols[r.1].kind == 0), &map);
    }
    if let Some(map) =
        bald_wasm_import_names::type_import_order::reorder_tags(objects, active, &symbols, &mut tag_imports, |r| {
            values.get(&r).copied()
        })
    {
        values.renumber(symbols.iter().filter(|r| objects[r.0].symbols[r.1].kind == 4), &map);
    }
    timer.phase("wasm-imports");
    Ok(Imports {
        collected_tls,
        dynamic_got,
        global_imports,
        imports,
        init_tls,
        symbols,
        synthetic_global_ids,
        synthetic_globals,
        tag_imports,
        values,
        weak_functions,
        stub_aliases,
    })
}
