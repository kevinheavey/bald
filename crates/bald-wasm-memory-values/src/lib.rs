#![forbid(unsafe_code)]
mod range;
pub mod reduced;

use anyhow::{Context, Result};
use bald_ragged_table::RaggedTable;
use bald_wasm_binary::Ref;
use bald_wasm_memory_types::{LaidOut, Memory};
use bald_wasm_object::object::{Object, Symbol};
use bald_wasm_strings::strings::Strings;
use bald_wasm_values::values::{IndexedValues, SymbolValues};

pub fn assign<'ctx, 'a>(laid_out: LaidOut<'ctx, 'a>) -> Result<Memory<'ctx, 'a>> {
    let LaidOut { mut memory, init_tls, opts, objects, section_bounds, data_start, stack_bottom, heap_base } = laid_out;
    let resolved = &mut memory.resolved;
    let reserved_ctors = bald_wasm_memory_types::reserve_ctors(opts);
    let weak_start = resolved.imports.len() as u32 + u32::from(reserved_ctors) + memory.native.chunks().len() as u32;
    for (i, stub) in resolved.weak_functions.iter().enumerate() {
        resolved.values.insert(stub.symbol, u64::from(weak_start + i as u32));
    }
    // A missing function's other references share its one stub.
    if !resolved.weak_functions.is_empty() {
        let stubs: std::collections::HashMap<&str, u64> = resolved
            .weak_functions
            .iter()
            .enumerate()
            .map(|(i, stub)| (objects[stub.symbol.0].symbols[stub.symbol.1].name, u64::from(weak_start + i as u32)))
            .chain(resolved.stub_aliases.iter().map(|&(name, i)| (name, u64::from(weak_start + i))))
            .collect();
        for r in &resolved.symbols {
            let symbol = &objects[r.0].symbols[r.1];
            if symbol.kind == 0
                && symbol.undefined()
                && resolved.values.get(r).is_none()
                && let Some(&value) = stubs.get(symbol.name)
            {
                resolved.values.insert(*r, value);
            }
        }
    }
    let tls_start = weak_start + resolved.weak_functions.len() as u32;
    let tls_id = init_tls.then_some(tls_start);
    let ctors_id = if reserved_ctors { resolved.imports.len() as u32 } else { tls_start + u32::from(init_tls) };
    use bald_wasm_options::LinkerSymbol as L;
    let edges = bald_wasm_memory_types::Edges {
        data_start,
        data_end: bald_wasm_room::published_data_end(memory.data_end, heap_base, opts.reserves_memory_room()),
        stack_bottom,
        stack_top: memory.stack_top,
        heap_base,
        heap_end: memory.memory_type.bytes(),
        first_page_end: memory.memory_type.page().bytes(),
        address_limit: resolved.address_limit,
    };
    let linker_value = |name: &str| edges.of(L::of(name)?);
    let bounds = std::cell::LazyCell::new(|| {
        let named = section_bounds.values().copied().chain([""]);
        let data =
            (memory.data.iter()).map(|&(oi, di)| (objects[oi].data_names[di], objects[oi].data[di].tls, (oi, di)));
        range::ranges(named, data, |(oi, di)| {
            if let Some(pool) = memory.strings.pool((oi, di)) {
                let pool = &memory.strings.pools()[pool];
                let base = pool.base.unwrap();
                (base, base + pool.bytes.len() as u64)
            } else {
                let start = memory.data_addrs[oi][di].expect("missing data address");
                (start, start + objects[oi].data[di].bytes.len() as u64)
            }
        })
    });
    // The numbers of symbols that no object defines at a place.
    let other = |r: Ref, s: &Symbol<'_>| {
        Some(if r.0 == resolved.synthetic_object {
            // As in current wasm-ld, __rodata_start and __rodata_end bound
            // the .rodata segments, or are 0 when there are none.
            let rodata = matches!(L::of(s.name), Some(L::RodataStart | L::RodataEnd));
            let section = section_bounds.get(s.name).copied();
            Some(if rodata || section.is_some() {
                let first = L::of(s.name) == Some(L::RodataStart) || s.name.starts_with("__start_");
                range::bound(bounds[section.unwrap_or_default()], first, if rodata { 0 } else { data_start })
            } else {
                linker_value(s.name).expect("unknown linker-defined symbol")
            })
        } else if s.common() {
            Some(memory.commons[&r].0)
        } else if s.absolute() {
            Some(s.offset)
        } else if s.undefined() {
            match (s.kind, s.name) {
                (0, "__wasm_call_ctors") => Some(u64::from(ctors_id)),
                // image-layout assigns __wasm_apply_data_relocs, whose id
                // depends on the synthetic functions before it.
                (0, "__wasm_init_tls") => tls_id.map(u64::from),
                (1, _) if opts.pic() => None,
                (1, name) => linker_value(name),
                _ => None,
            }
        } else {
            return None;
        })
    };
    number_symbols(
        objects,
        &resolved.symbols,
        memory.native.ids(),
        &memory.data_addrs,
        &memory.strings,
        other,
        &mut resolved.values,
    )?;
    let global_ids = IndexedValues::numbered(
        objects.iter().map(|o| o.defined_globals.len()),
        memory.live_globals.iter().copied(),
        resolved.global_imports.len() as u32 + resolved.synthetic_globals.len() as u32,
    );
    let tag_ids = IndexedValues::numbered(
        objects.iter().map(|o| o.tags.len()),
        resolved.live_tags.iter().copied(),
        resolved.tag_imports.len() as u32,
    );
    if !memory.live_globals.is_empty() {
        number_items(objects, &resolved.symbols, 2, &global_ids, &mut resolved.values);
    }
    if !resolved.live_tags.is_empty() {
        number_items(objects, &resolved.symbols, 4, &tag_ids, &mut resolved.values);
    }
    Ok(Memory { memory, provisional: bald_wasm_memory_types::ProvisionalFunctions { ctors_id, tls_id, weak_start } })
}

/// Give each symbol its number: what `other` says, if anything, or that of what the symbol defines.
#[inline]
fn number_symbols(
    objects: &[Object<'_>],
    symbols: &[Ref],
    function_ids: &RaggedTable<Option<u32>>,
    data_addrs: &RaggedTable<Option<u64>>,
    strings: &Strings,
    other: impl Fn(Ref, &Symbol<'_>) -> Option<Option<u64>>,
    values: &mut SymbolValues,
) -> Result<()> {
    for &r in symbols {
        let o = &objects[r.0];
        let s = &o.symbols[r.1];
        let value = match other(r, s) {
            Some(value) => value,
            None => defined(o, s, r.0, function_ids, data_addrs, strings)?,
        };
        if let Some(value) = value {
            values.insert(r, value);
        }
    }
    Ok(())
}

/// The number of the function, or the address of the data, that symbol `s` of object `o` defines. Others get numbers later.
#[inline]
fn defined(
    o: &Object<'_>,
    s: &Symbol<'_>,
    object: usize,
    function_ids: &RaggedTable<Option<u32>>,
    data_addrs: &RaggedTable<Option<u64>>,
    strings: &Strings,
) -> Result<Option<u64>> {
    let index = s.index as usize;
    Ok(match s.kind {
        0 => Some(u64::from(function_ids[object][index - o.imports.len()].expect("missing function index"))),
        1 => {
            let pool = o.data_strings[index].then_some(strings);
            Some(data_address(object, s, data_addrs[object][index], pool)?)
        }
        _ => None,
    })
}

/// Give each symbol that defines a global (`kind` 2) or a tag (4) its number.
fn number_items(
    objects: &[Object<'_>],
    symbols: &[Ref],
    kind: u8,
    ids: &IndexedValues<u32>,
    values: &mut SymbolValues,
) {
    for &r in symbols {
        let o = &objects[r.0];
        let s = &o.symbols[r.1];
        if s.kind == kind && !s.undefined() {
            let imports = if kind == 2 { o.globals.len() } else { o.tag_imports.len() };
            values.insert(r, u64::from(ids[&(r.0, s.index as usize - imports)]));
        }
    }
}

/// The address of a symbol in a data segment at `base`, or in the pool if the segment has strings that were merged.
#[inline]
fn data_address(object: usize, symbol: &Symbol<'_>, base: Option<u64>, strings: Option<&Strings>) -> Result<u64> {
    let pooled = match strings {
        Some(strings) => strings.symbol_address(object, symbol),
        None => None,
    };
    placed_address(base, symbol.offset, pooled)
}

/// Pooled spellings may move within a segment. The original placement
/// still has to be present and representable even when the pool hits.
#[inline]
fn placed_address(base: Option<u64>, offset: u64, pooled: Option<u64>) -> Result<u64> {
    let ordinary = base.context("missing data address")?.checked_add(offset).context("symbol address overflow")?;
    Ok(pooled.unwrap_or(ordinary))
}

#[test]
fn pooled_addresses_require_a_valid_original_placement() {
    assert_eq!(placed_address(Some(9), 1, Some(3)).unwrap(), 3);
    assert_eq!(placed_address(Some(9), 1, None).unwrap(), 10);
    assert!(placed_address(None, 1, Some(3)).is_err());
    assert_eq!(placed_address(Some(u64::MAX), 1, Some(3)).unwrap_err().to_string(), "symbol address overflow");
}
