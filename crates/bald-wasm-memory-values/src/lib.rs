#![forbid(unsafe_code)]
use anyhow::{Context, Result};
use bald_wasm_memory_types::{LaidOut, Memory};
use bald_wasm_values::values::IndexedValues;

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
    let linker_value = |name: &str| match L::of(name)? {
        L::HeapBase => Some(heap_base & resolved.address_limit),
        L::HeapEnd => {
            Some(memory.memory_type.initial().wrapping_mul(memory.memory_type.page().bytes()) & resolved.address_limit)
        }
        L::DataEnd => {
            let end = bald_wasm_room::published_data_end(memory.data_end, heap_base, opts.reserves_memory_room());
            Some(end & resolved.address_limit)
        }
        L::GlobalBase | L::DsoHandle => Some(data_start),
        L::StackLow => Some(stack_bottom),
        L::StackHigh => Some(memory.stack_top),
        L::FirstPageEnd => Some(memory.memory_type.page().bytes()),
        L::RodataStart | L::RodataEnd => None,
    };
    // The first and last address of each bounded section's live data, and of
    // the .rodata segments under an empty name.
    let bounds = std::cell::LazyCell::new(|| {
        let mut bounds: std::collections::HashMap<&str, Option<(u64, u64)>> =
            section_bounds.values().map(|&section| (section, None)).chain([("", None)]).collect();
        for &(oi, di) in &memory.data {
            // Only a C identifier can have bounds.
            let section = match objects[oi].data_names[di] {
                name if name.starts_with(".rodata") => "",
                name if name.starts_with('.') || name.is_empty() || objects[oi].data[di].tls => continue,
                name => name,
            };
            let Some(bounds) = bounds.get_mut(section) else { continue };
            let (start, end) = if let Some(pool) = memory.strings.pool((oi, di)) {
                let pool = &memory.strings.pools()[pool];
                let base = pool.base.unwrap();
                (base, base + pool.bytes.len() as u64)
            } else {
                let start = memory.data_addrs[oi][di].expect("missing data address");
                (start, start + objects[oi].data[di].bytes.len() as u64)
            };
            *bounds = Some(bounds.map_or((start, end), |(first, last)| (first.min(start), last.max(end))));
        }
        bounds
    });
    for r in &resolved.symbols {
        let o = &objects[r.0];
        let s = &o.symbols[r.1];
        let value = if r.0 == resolved.synthetic_object {
            // As in current wasm-ld, __rodata_start and __rodata_end bound
            // the .rodata segments, or are 0 when there are none.
            let rodata = matches!(L::of(s.name), Some(L::RodataStart | L::RodataEnd));
            let section = section_bounds.get(s.name).copied();
            Some(if rodata || section.is_some() {
                let bounds = bounds[section.unwrap_or_default()];
                let empty = if rodata { 0 } else { data_start };
                if L::of(s.name) == Some(L::RodataStart) || s.name.starts_with("__start_") {
                    bounds.map_or(empty, |(start, _)| start)
                } else {
                    bounds.map_or(empty, |(_, end)| end)
                }
            } else {
                linker_value(s.name).expect("unknown linker-defined symbol")
            })
        } else if s.common() {
            Some(memory.commons[r].0)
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
            match s.kind {
                0 => Some(u64::from(
                    memory.native.ids()[r.0][s.index as usize - o.imports.len()].expect("missing function index"),
                )),
                1 => {
                    let chunk = (r.0, s.index as usize);
                    let pooled = o.data_strings[chunk.1].then(|| memory.strings.symbol_address(chunk.0, s)).flatten();
                    Some(placed_address(memory.data_addrs[chunk.0][chunk.1], s.offset, pooled)?)
                }
                _ => None,
            }
        };
        if let Some(v) = value {
            resolved.values.insert(*r, v);
        }
    }
    let global_ids = IndexedValues::from_entries(
        objects.iter().map(|o| o.defined_globals.len()),
        memory.live_globals.iter().enumerate().map(|(index, &r)| {
            (r, resolved.global_imports.len() as u32 + resolved.synthetic_globals.len() as u32 + index as u32)
        }),
    );
    let tag_ids = IndexedValues::from_entries(
        objects.iter().map(|o| o.tags.len()),
        resolved.live_tags.iter().enumerate().map(|(i, &r)| (r, resolved.tag_imports.len() as u32 + i as u32)),
    );
    for (kind, ids, live) in
        [(2, &global_ids, !memory.live_globals.is_empty()), (4, &tag_ids, !resolved.live_tags.is_empty())]
    {
        if !live {
            continue;
        }
        for &r in &resolved.symbols {
            let object = &objects[r.0];
            let symbol = &object.symbols[r.1];
            if symbol.kind == kind && !symbol.undefined() {
                let imports = if kind == 2 { object.globals.len() } else { object.tag_imports.len() };
                resolved.values.insert(r, u64::from(ids[&(r.0, symbol.index as usize - imports)]));
            }
        }
    }
    Ok(Memory { memory, provisional: bald_wasm_memory_types::ProvisionalFunctions { ctors_id, tls_id, weak_start } })
}

/// Pooled spellings may move within a segment. The original placement
/// still has to be present and representable even when the pool hits.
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
