#![forbid(unsafe_code)]
use anyhow::{Context, Result, ensure};
use bald_ragged_table::RaggedTable;
use bald_wasm_dwarf::dwarf;
use bald_wasm_memory_types::{LaidOut, MemoryInputs, MemoryState};
use bald_wasm_segments::segments;
mod common;
use common::{Collecting, CommonTable};
#[derive(Clone, Copy)]
struct AlignmentPower(u32);
struct ByteAlignment(u64);
impl AlignmentPower {
    fn align(self, address: u64) -> Result<u64> {
        bald_wasm_select::select::align(address, self.0)
    }
    // The segment's maximum exponent was checked before laying out its members.
    fn bytes(self) -> ByteAlignment {
        ByteAlignment(1u64 << self.0)
    }
}

use hashbrown::HashMap;

pub fn layout<'ctx, 'a>(input: MemoryInputs<'ctx, 'a>) -> Result<LaidOut<'ctx, 'a>> {
    let MemoryInputs {
        resolved,
        heap_referenced,
        init_tls,
        live_code,
        live_data,
        live_globals,
        memory64,
        inputs,
        opts,
        section_bounds,
    } = input;
    let objects = inputs.objects();
    let active = inputs.active();
    let bald_wasm_memory_types::ResolvedInputs { defs, resolution_cache, symbols, .. } = &resolved;
    let resolve = |r| resolution_cache.resolve(r, || bald_wasm_resolution::link::resolve(objects, defs, r));
    let mut live_globals: Vec<_> = live_globals.into_iter().collect();
    bald_wasm_global_order::order(objects, &mut live_globals, resolve)?;
    let functions = live_code.into_sorted_positions();
    // No-GC output always retains the constructor dispatcher. Reserve its
    // prefix now so ordinary links do not need a second symbol-value walk.
    let function_start = resolved.imports.len() as u32 + u32::from(bald_wasm_memory_types::reserve_ctors(opts));
    let mut data: Vec<_> = live_data.into_sorted_positions();
    data.retain(|&(oi, di)| !objects[oi].runtime_data(di));
    let retained_dwarf = dwarf::protected_objects(opts, objects, (0..objects.len()).filter(|&i| active[i]), resolve);
    let segment_limits = dwarf::SegmentLimits::new(objects, &functions, &retained_dwarf)?;
    let mut passive_data: Vec<_> = objects
        .iter()
        .enumerate()
        .filter(|(oi, _)| active[*oi])
        .flat_map(|(oi, o)| (0..o.data.len()).filter(|&di| o.runtime_data(di)).map(move |di| (oi, di)))
        .collect();
    dwarf::order_segments(&mut passive_data, |key| segment_limits.data(key));
    let passive_ids: HashMap<_, _> = passive_data.iter().enumerate().map(|(index, &key)| (key, index as u32)).collect();
    let mut passive_elements: Vec<_> = objects
        .iter()
        .enumerate()
        .filter(|(oi, _)| active[*oi])
        .flat_map(|(oi, o)| o.runtime_elements().map(move |(ei, e)| (oi, ei, e)))
        .collect();
    let element_ids = segment_limits.assign_elements(&mut passive_elements);
    // As in current wasm-ld: read-only data, data, other names, TLS, then
    // BSS, each output segment in input order.
    let names = segments::Names::new(opts, objects)?;
    let segment_starts = bald_wasm_data_order::data_order::by_output_segment(&mut data, |(oi, di)| {
        (names.get(objects, (oi, di)), objects[oi].data[di].tls)
    });
    let mut strings = bald_wasm_strings::strings::Strings::new(opts, objects, &data)?;
    let mut data_addrs = RaggedTable::filled(objects.iter().map(|object| object.data.len()), None);
    let synthetic = &symbols[symbols.partition_point(|r| r.0 < resolved.synthetic_object)..];
    // Without section GC every synthetic symbol is kept, but, as in
    // wasm-ld, only a reference or an export defines __heap_base, and
    // nothing does in PIC output.
    let heap_defined = || {
        if opts.module.gc.enabled() {
            synthetic.iter().any(|r| objects[r.0].symbols[r.1].name == "__heap_base")
        } else {
            let mut named = opts.exports.iter().chain(&opts.export_if_defined);
            !opts.pic() && (opts.export_all || named.any(|n| n == "__heap_base"))
        }
    };
    let data_start = bald_wasm_room::data_start(
        opts.module.global_base,
        opts.module.stack_first.then_some(opts.module.stack_size),
        || {
            !data.is_empty()
                || opts.reserves_memory_room()
                || heap_referenced
                || heap_defined()
                || symbols.iter().any(|r| objects[r.0].symbols[r.1].common())
        },
    );
    ensure!(
        !opts.module.stack_first || data_start >= opts.module.stack_size,
        "--global-base cannot be less than stack size when --stack-first is used"
    );
    ensure!(data_start <= resolved.address_limit, "linear memory overflow");
    let mut memory_end = data_start;
    let mut tls_bounds = None;
    for bounds in segment_starts.windows(2) {
        let segment = &data[bounds[0]..bounds[1]];
        // Each output segment starts at its largest alignment.
        let alignment = segment.iter().map(|&(oi, di)| objects[oi].data[di].alignment()).max().unwrap_or(0);
        memory_end = AlignmentPower(alignment).align(memory_end)?;
        let start = memory_end;
        // Ordinary segments depend on lengths and alignments, so body edits
        // preserve their address plan. String pools retain their content proof.
        if segment.iter().all(|&(oi, di)| !objects[oi].data_strings[di] || strings.pool((oi, di)).is_none()) {
            let shape: Vec<_> = segment
                .iter()
                .map(|&(oi, di)| {
                    let d = &objects[oi].data[di];
                    (AlignmentPower(d.alignment()).bytes().0, d.bytes.len() as u64)
                })
                .collect();
            let (end, addresses) =
                bald_layout_sequence::place(opts.replan.as_deref(), b"wasm-data", memory_end, &shape)?;
            for (&(oi, di), address) in segment.iter().zip(addresses) {
                data_addrs[oi][di] = Some(address);
            }
            memory_end = end;
            if segment.first().is_some_and(|&(oi, di)| objects[oi].data[di].tls) {
                tls_bounds = Some((start, memory_end, alignment));
            }
            continue;
        }
        for &(i, di) in segment {
            let d = &objects[i].data[di];
            // Native string pools only admit segments carrying the string flag.
            // Other data needs no sparse-index lookup here or during relocation.
            if objects[i].data_strings[di]
                && let Some(placed) = strings.place((i, di), memory_end)?
            {
                memory_end = placed.end;
                data_addrs[i][di] = Some(placed.address);
                continue;
            }
            memory_end = AlignmentPower(d.alignment()).align(memory_end)?;
            data_addrs[i][di] = Some(memory_end);
            memory_end = memory_end.checked_add(d.bytes.len().try_into()?).context("linear memory overflow")?;
        }
        if segment.first().is_some_and(|&(oi, di)| objects[oi].data[di].tls) {
            tls_bounds = Some((start, memory_end, alignment));
        }
    }
    // Without TLS, __tls_base is the start of the data, as in wasm-ld.
    use bald_wasm_memory_types::TlsLayout;
    let tls = match tls_bounds {
        Some((base, end, alignment_power)) => TlsLayout::Block { base, size: end - base, alignment_power },
        None => TlsLayout::Absent { data_start },
    };
    // Reachable symbols arrive in input-coordinate order. Collect their
    // common allocations in that same order, temporarily storing alignment
    // where their final address will go.
    let mut commons = CommonTable::<Collecting>::default();
    for &r in symbols {
        let symbol = &objects[r.0].symbols[r.1];
        if symbol.common() {
            commons.insert(r, AlignmentPower(symbol.alignment), symbol.size);
        }
    }
    if commons.len() <= 8 {
        // A bounded number of direct scans avoids indexing overhead for
        // small links, including a few live commons among many dead ones.
        for (r, mut allocation) in commons.allocations() {
            let name = objects[r.0].symbols[r.1].name;
            for (_, object) in objects.iter().enumerate().filter(|(i, _)| active[*i]) {
                for s in &object.symbols {
                    if s.common() && s.name == name {
                        allocation.include(AlignmentPower(s.alignment), s.size);
                    }
                }
            }
        }
    } else {
        // Scan inputs once rather than once per live common. Index only
        // retained names so dead commons do not grow temporary storage.
        let mut by_name: HashMap<_, _> =
            commons.allocations().map(|(r, allocation)| (objects[r.0].symbols[r.1].name, allocation)).collect();
        for (_, object) in objects.iter().enumerate().filter(|(i, _)| active[*i]) {
            for s in &object.symbols {
                if s.common()
                    && let Some(allocation) = by_name.get_mut(s.name)
                {
                    allocation.include(AlignmentPower(s.alignment), s.size);
                }
            }
        }
    }
    let commons = commons.place(&mut memory_end)?.into_addresses();
    // As in wasm-ld, shared memory has an initialization flag only when some
    // data needs initializing.
    let init_flag = if opts.shared_memory() && !(data.is_empty() && commons.is_empty()) {
        memory_end = AlignmentPower(2).align(memory_end)?;
        let flag = memory_end;
        memory_end = memory_end.checked_add(4).context("initialization flag overflow")?;
        Some(flag)
    } else {
        None
    };
    let data_end = memory_end;
    let stack = Stack::place(data_end, opts.module.stack_size, opts.module.stack_first, opts.pic())
        .map_err(anyhow::Error::msg)?;
    // An `--incremental` image leaves room after its data for a re-placing
    // patch (`bald_wasm_room::DataExtent`).
    let reserved = if opts.reserves_memory_room() {
        bald_wasm_room::DataExtent::for_image(data_start, data_end, opts.room_limit(memory64))
            .context("linear memory overflow")?
            .reserved()
    } else {
        data_end
    };
    let heap_base = stack
        .heap_base(
            reserved,
            heap_referenced,
            heap_defined,
            // Memory may end at the last address, where its end wraps to 0.
            resolved.address_limit.saturating_add(1),
        )
        .map_err(anyhow::Error::msg)?;
    let memory_type = opts.memory_type(heap_base, memory64)?;
    let stack_top = stack.top & resolved.address_limit;
    Ok(LaidOut {
        memory: MemoryState {
            resolved,
            commons,
            data,
            data_addrs,
            data_end,
            element_ids,
            native: bald_wasm_memory_types::NativeFunctions::new(
                functions,
                objects.iter().map(|object| object.code.len()),
                function_start,
            ),
            init_flag,
            memory_type,
            live_globals,
            passive_data,
            passive_elements,
            passive_ids,
            retained_dwarf,
            stack_top,
            strings,
            tls,
        },
        init_tls,
        opts,
        objects,
        section_bounds,
        data_start,
        stack_bottom: stack.bottom,
        heap_base,
    })
}

// Stack addresses are relative to zero in PIC output, even when the
// command line orders the stack after the static data.
struct Stack {
    bottom: u64,
    top: u64,
}

impl Stack {
    #[inline(always)]
    fn place(data_end: u64, size: u64, first: bool, pic: bool) -> Result<Self, &'static str> {
        let bottom = if first || pic { 0 } else { bald_wasm_select::select::checked_align(data_end, 4)? };
        if !size.is_multiple_of(16) {
            return Err("stack size must be 16-byte aligned");
        }
        let top = bottom.checked_add(size).ok_or("stack size overflow")?;
        Ok(Self { bottom, top })
    }

    // As in wasm-ld, align the heap only when __heap_base is needed.
    #[inline(always)]
    fn heap_base(
        &self,
        reserved: u64,
        referenced: bool,
        defined: impl FnOnce() -> bool,
        limit: u64,
    ) -> Result<u64, &'static str> {
        let end = self.top.max(reserved);
        let base = if referenced || defined() { bald_wasm_select::select::checked_align(end, 4)? } else { end };
        if base > limit {
            return Err("linear memory overflow");
        }
        Ok(base)
    }
}
