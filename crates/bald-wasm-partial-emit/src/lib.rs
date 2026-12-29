use anyhow::{Context, Result, ensure};
use bald_wasm_binary::binary::{Custom, blob, name, section, uint, uint_len};
use bald_wasm_index_sections::{self as sections, Import, Item, dylink};
use bald_wasm_object::object::ComdatKind;
use bald_wasm_object::object::Reloc;
use bald_wasm_partial_patch::Patcher;
use bald_wasm_partial_types::{ImportKind, Plan};
use bald_wasm_reports::reports::{self, Location, MapSymbol};
use bald_wasm_wrap::wrap::output_name;
use hashbrown::HashMap;
use std::borrow::Cow;
use std::collections::BTreeMap;

mod common;

struct Output {
    bytes: Vec<u8>,
    sections: u32,
    relocations: Vec<(u32, String, Vec<Reloc>)>,
}
impl Output {
    fn new() -> Self {
        Self { bytes: b"\0asm\x01\0\0\0".to_vec(), sections: 0, relocations: vec![] }
    }
    fn section(&mut self, id: u8, payload: &[u8]) -> u32 {
        let index = self.sections;
        self.sections += 1;
        section(&mut self.bytes, id, payload);
        index
    }
    fn custom(&mut self, label: &str, payload: &[u8]) -> u32 {
        let mut p = vec![];
        name(&mut p, label);
        p.extend(payload);
        self.section(0, &p)
    }
    fn relocated<const ID: u8>(&mut self, label: &str, payload: &[u8], relocs: Vec<Reloc>) {
        let index = self.section(ID, payload);
        if !relocs.is_empty() {
            self.relocations.push((index, label.to_owned(), relocs));
        }
    }
}
pub fn emit(
    par: &bald_par::Par,
    opts: &bald_wasm_options::Options,
    active: &[bool],
    _roots: &[String],
    plan: Plan<'_, '_>,
) -> Result<Vec<u8>> {
    let Plan {
        numbering,
        memory64,
        need_table,
        table64,
        features,
        refs,
        extra_flags,
        mut tables,
        symbol_ids,
        functions,
        globals,
        tags,
        imports,
        table_import_positions,
        implicit_table_at,
        counts,
        values,
        got,
        function_ids,
        global_ids,
        tag_ids,
        data_layout,
        passive_elements,
        element_ids,
        code_locations,
        resolution,
    } = plan;
    let inputs = numbering.view();
    let objects = inputs.objects();
    let type_maps = inputs.rows();
    let live = inputs.live();
    let resolve = |r| resolution.resolve(objects, r);
    let data_ids = &data_layout.ids;
    let (data_bases, segment_addresses, data_end) = data_layout.addresses(objects)?;
    ensure!(memory64.0 || data_end <= 1 << 32, "relocatable output data exceeds 4 GiB");
    // Relocatable output reserves data and the requested heap, with no stack.
    let limits = opts.memory_type(data_end, memory64.0)?;
    let section_offsets = common::section_offsets(opts, live);
    let mut code_starts = HashMap::new();
    let mut code_cursor = uint_len(functions.len() as u32) as u64;
    for &(oi, ci) in &functions {
        let size = code_locations[&(oi, ci)].address(objects[oi].code[ci].bytes.len() as i64)?;
        code_cursor += uint_len(size.try_into()?) as u64;
        code_starts.insert((oi, ci), code_cursor);
        code_cursor += size;
    }
    let mut table_functions = Vec::new();
    let mut table_seen = vec![false; if need_table { counts[0] as usize + functions.len() } else { 0 }];
    if need_table {
        let mut add_function = |value: u32| -> Result<()> {
            if !std::mem::replace(table_seen.get_mut(value as usize).context("invalid partial table target")?, true) {
                table_functions.push(u64::from(value));
            }
            Ok(())
        };
        for &(oi, object) in live {
            let chunks = object.code.iter().chain(&object.data).chain(&object.defined_globals).chain(
                object.custom.iter().filter(|section| opts.keep_custom(&section.name)).map(|section| &section.chunk),
            );
            for chunk in chunks.filter(|c| !c.discarded) {
                for rel in object.relocs(chunk) {
                    if matches!(rel.kind, 1 | 2 | 12 | 18 | 19 | 24)
                        && let Some(&value) = values.get(&resolve((oi, rel.index())))
                    {
                        add_function(value)?;
                    }
                }
            }
            for (gi, refs) in
                object.global_refs.iter().enumerate().filter(|(gi, _)| !object.defined_globals[*gi].discarded)
            {
                for reference in refs.iter().filter(|r| r.kind == 0) {
                    let symbol = object.global_symbol(gi, reference)?;
                    add_function(*values.get(&resolve((oi, symbol))).context("missing partial function value")?)?;
                }
            }
        }
    }
    let slots = bald_wasm_partial_types::table::FunctionSlots::new(
        &table_functions,
        if need_table { opts.module.table_base } else { 0 },
        table64.0,
    )
    .map_err(anyhow::Error::msg)?;
    if let Some(index) = tables.indirect {
        tables.imports[index as usize].1.minimum = slots.extent().minimum();
    }
    let patcher = Patcher {
        table_slots: &slots,
        code_starts: &code_starts,
        section_offsets: &section_offsets,
        // Hashing a chunk's inputs costs more than relocating the chunk.
        replan: None,
        inputs,
        resolution: &resolution,
        symbol_ids: &symbol_ids,
        got: &got,
        values: &values,
        code_locations: &code_locations,
        segment_addresses: &segment_addresses,
        segment_offsets: &data_layout.offsets,
    };
    let mut out = Output::new();
    let mut p = vec![];
    // As in wasm-ld, -r --shared and -r --unresolved-symbols=import-dynamic
    // output starts with the dynamic-linking metadata: no memory or table
    // yet, at the data's alignment.
    if opts.shared() || opts.import_dynamic() {
        dylink::sizes(&mut p, 0, (data_layout.groups.iter()).map(|g| g.align).max().unwrap_or(0), 0);
        out.custom("dylink.0", &p);
        p.clear();
    }
    // As in wasm-ld, the output defines the memory that holds the data,
    // unless --import-memory or --shared asks for the import.
    let memory_import = opts.memory_interface.import();
    sections::types(&mut p, numbering.groups());
    out.section(1, &p);
    p.clear();
    let mut rows = Vec::with_capacity(imports.len() + usize::from(memory_import.is_some()) + tables.imports.len());
    if let Some((module, name)) = memory_import {
        rows.push(Import { module, name, item: Item::Memory(limits) });
    }
    let mut table_order: Vec<_> = (0..tables.imports.len()).collect();
    table_order.sort_by_key(|&index| table_import_positions[index]);
    let mut table_imports = table_order.into_iter().peekable();
    let table_import = |index: usize| {
        let (import, ty) = &tables.imports[index];
        Import { module: import.module, name: import.name, item: Item::Table(ty) }
    };
    for (i, (kind, import)) in imports.iter().enumerate() {
        while let Some(index) = table_imports.next_if(|&index| table_import_positions[index] <= i) {
            rows.push(table_import(index));
        }
        let item = match kind {
            ImportKind::Function => Item::Function(import.ty),
            ImportKind::Global => Item::Global(import.ty),
            ImportKind::Tag => Item::Tag(import.ty),
        };
        rows.push(Import { module: import.module, name: import.name, item });
    }
    rows.extend(table_imports.map(table_import));
    if !rows.is_empty() {
        sections::imports(&mut p, rows.len() as u32, rows.into_iter());
        out.section(2, &p);
    }
    p.clear();
    let own_types = functions.iter().map(|&(oi, ci)| type_maps[oi][objects[oi].functions[ci] as usize]);
    sections::indices(&mut p, functions.len() as u32, own_types);
    out.section(3, &p);
    if !tables.definitions.is_empty() {
        p.clear();
        sections::tables(&mut p, &tables.definitions);
        out.section(4, &p);
    }
    if memory_import.is_none() {
        p.clear();
        sections::memory(&mut p, limits);
        out.section(5, &p);
    }
    if !tags.is_empty() {
        p.clear();
        let rows = tags.iter().map(|&(oi, ti)| type_maps[oi][objects[oi].tags[ti] as usize]);
        sections::tags(&mut p, tags.len() as u32, rows);
        out.section(13, &p);
    }
    if !globals.is_empty() {
        p.clear();
        uint(&mut p, globals.len() as u32);
        let mut rels = vec![];
        for &(oi, gi) in &globals {
            let ty = bald_wasm_value_types::remap_value(objects[oi].global_types[gi], &type_maps[oi])?;
            let (bytes, mut relocs) = patcher.global(oi, gi)?;
            sections::global(&mut p, ty, &bytes);
            for r in &mut relocs {
                r.offset += p.len() - bytes.len();
            }
            rels.extend(relocs);
        }
        out.relocated::<6>("GLOBAL", &p, rels);
    }
    let mut exports = BTreeMap::new();
    for &(oi, object) in live {
        // Small export lists keep the allocation-free scan. Large lists
        // index the first symbol for each function once instead of scanning
        // the whole symbol table separately for every export.
        let export_symbols = (object.exports.len() > 8).then(|| {
            let mut symbols = vec![None; object.imports.len() + object.functions.len()];
            for (si, symbol) in object.symbols.iter().enumerate().filter(|(_, s)| s.kind == 0) {
                if let Some(slot) = symbols.get_mut(symbol.index as usize) {
                    slot.get_or_insert(si);
                }
            }
            symbols
        });
        for (label, index) in &object.exports {
            let si = if let Some(symbols) = &export_symbols {
                symbols.get(*index as usize).copied().flatten()
            } else {
                object.symbols.iter().position(|s| s.kind == 0 && s.index == *index)
            }
            .context("export missing symbol")?;
            // Object exports keep their original body and external spelling
            // under --wrap, as in a direct final link.
            let symbol = &object.symbols[si];
            let original = symbol
                .name
                .strip_prefix("__wrap_")
                .filter(|name| opts.wrap.contains(name))
                .and_then(|name| resolution.canonical.get(format!("__real_{name}").as_str()).copied())
                .filter(|&r| r.0 == oi && objects[r.0].symbols[r.1].index == symbol.index);
            let target = original.unwrap_or_else(|| resolve((oi, si)));
            // A partial link drops an export attached to a losing definition;
            // it must not donate that name to the prevailing body elsewhere.
            if original.is_none() && !symbol.undefined() && target != (oi, si) {
                continue;
            }
            let value = values[&target];
            // LLVM copies `export_name` onto the local `.L<f>_bitcast*`
            // wrapper it makes when f is called with another signature, so
            // an LTO object can name two bodies. As in a final link, a body
            // only a local symbol names yields the name to a global one.
            let local = objects[target.0].symbols[target.1].local();
            match exports.entry(Cow::Borrowed(label.as_str())) {
                std::collections::btree_map::Entry::Vacant(entry) => {
                    entry.insert((value, local));
                }
                std::collections::btree_map::Entry::Occupied(mut entry) => {
                    let (old, old_local) = *entry.get();
                    if old_local && !local {
                        entry.insert((value, local));
                    } else {
                        ensure!(old == value || (local && !old_local), "conflicting export {}", entry.key());
                    }
                }
            }
        }
    }
    if !exports.is_empty() {
        p.clear();
        let rows = exports.iter().map(|(label, &(index, _))| (label.as_ref(), 0, index));
        sections::exports(&mut p, exports.len() as u32, rows);
        out.section(7, &p);
    }
    // Declare every function so ref.func initializers remain valid after remapping.
    let declare_functions = live.iter().any(|(_, o)| o.declares_functions());
    let declaration = declare_functions && counts[0] + functions.len() as u32 != 0;
    if declaration || !table_functions.is_empty() || !passive_elements.is_empty() {
        p.clear();
        uint(&mut p, passive_elements.len() as u32 + u32::from(!table_functions.is_empty()) + u32::from(declaration));
        for &(oi, _, element) in &passive_elements {
            element.write(&mut p, &type_maps[oi], |si| {
                Ok(*values.get(&resolve((oi, si as usize))).context("passive element references a discarded symbol")?)
            })?;
        }
        if !table_functions.is_empty() {
            let mut offset = Vec::new();
            table64.element_offset(&mut offset, slots.extent().base())?;
            let functions = table_functions.iter().map(|&f| u32::try_from(f)).collect::<Result<Vec<_>, _>>()?;
            sections::table_functions(&mut p, 0, &offset, functions.len().try_into()?, functions.into_iter());
        }
        if declaration {
            sections::declared_functions(&mut p, counts[0] + functions.len() as u32);
        }
        out.section(9, &p);
    }
    if data_layout.groups.iter().any(|g| g.passive) {
        p.clear();
        uint(&mut p, data_layout.groups.len() as u32);
        out.section(12, &p);
    }
    p.clear();
    uint(&mut p, functions.len() as u32);
    let mut rels = vec![];
    for &(oi, ci) in &functions {
        let (bytes, mut relocs) = patcher.code(oi, ci)?;
        let (bytes, location) = bald_wasm_segments::segments::rewrite_code::<false>(
            &objects[oi],
            ci,
            &bytes,
            |di| data_ids[&(oi, di)],
            |ei| element_ids[&(oi, ei)],
        )?;
        uint(&mut p, bytes.len().try_into()?);
        for r in &mut relocs {
            r.offset = usize::try_from(location.address(r.offset.try_into()?)?)? + p.len();
        }
        rels.extend(relocs);
        p.extend_from_slice(&bytes);
    }
    out.relocated::<10>("CODE", &p, rels);
    if !data_layout.groups.is_empty() {
        p.clear();
        uint(&mut p, data_layout.groups.len() as u32);
        let mut rels = vec![];
        for (group, &base) in data_layout.groups.iter().zip(&data_bases) {
            p.push(u8::from(group.passive));
            if !group.passive {
                memory64.data_offset(&mut p, base)?;
            }
            uint(&mut p, group.size.try_into()?);
            let base = p.len();
            p.resize(base + group.size, 0);
            for &(oi, di) in &group.inputs {
                let start = base + data_layout.offsets[&(oi, di)];
                let (bytes, mut relocs) = patcher.data(oi, di, segment_addresses[&(oi, di)])?;
                p[start..start + bytes.len()].copy_from_slice(&bytes);
                for r in &mut relocs {
                    r.offset += start;
                }
                rels.extend(relocs);
            }
        }
        // Data can be most of the output: grow by its size only, and do not
        // keep this copy while the custom sections are built.
        out.bytes.reserve_exact(p.len() + 16);
        out.relocated::<11>("DATA", &std::mem::take(&mut p), rels);
    }
    // Like wasm-ld, concatenate same-named custom sections in input order,
    // so DWARF consumers see one .debug_info. Section-relative relocations
    // then add the input section's offset within its output section.
    let mut customs: Vec<(Custom<'_>, Vec<Reloc>)> = vec![];
    let mut custom_slots = HashMap::new();
    let mut custom_bases = HashMap::new();
    for source in patcher.custom_objects() {
        let (oi, object) = source.source();
        let comdat_sections = common::custom_comdats(object);
        for contribution in source.sections() {
            let custom = contribution.section();
            if custom.chunk.discarded || !opts.keep_custom(&custom.name) {
                continue;
            }
            let (bytes, mut relocs) = contribution.patch()?;
            // A COMDAT section must remain independently discardable after -r.
            let key = (custom.name.as_str(), comdat_sections.contains(&custom.section).then_some((oi, custom.section)));
            let slot = *custom_slots.entry(key).or_insert_with(|| {
                customs.push((Custom::named(custom.name.as_str()), vec![]));
                customs.len() - 1
            });
            let (payload, rels) = &mut customs[slot];
            let mut size = u32::try_from(payload.size())?;
            let start = bald_wasm_customs::parts::place(&custom.name, &mut size, bytes.len())
                .context("custom section overflow")?;
            custom_bases.insert((oi, custom.section), (slot, start as usize));
            for r in &mut relocs {
                r.offset += start as usize;
            }
            bald_wasm_customs::parts::join(payload, start, bytes);
            rels.extend(relocs);
        }
    }
    let mut slot_ids = vec![];
    Custom::reserve(&mut out.bytes, customs.iter().map(|(custom, _)| custom));
    for (custom, relocs) in customs {
        let label = custom.name;
        let index = out.sections;
        out.sections += 1;
        custom.write(&mut out.bytes);
        slot_ids.push(index);
        if !relocs.is_empty() {
            out.relocations.push((index, label.to_owned(), relocs));
        }
    }
    let custom_ids: HashMap<_, _> = custom_bases.into_iter().map(|(key, (slot, _))| (key, slot_ids[slot])).collect();
    let mut linking = vec![];
    uint(&mut linking, 2);
    // Like wasm-ld, write segment info only when there are segments.
    if !data_layout.groups.is_empty() {
        p.clear();
        uint(&mut p, data_layout.groups.len() as u32);
        for group in &data_layout.groups {
            name(&mut p, &group.name);
            uint(&mut p, group.align);
            uint(&mut p, group.flags);
        }
        linking.push(5);
        blob(&mut linking, &p);
    }
    let mut ctors = vec![];
    for &(oi, object) in live {
        for &(priority, si) in &object.constructors {
            // A global constructor in a discarded COMDAT is the kept copy, also
            // if only the discarded one is listed. A local one has no other copy.
            let r = resolve((oi, si));
            if !objects[r.0].discarded(&objects[r.0].symbols[r.1]) {
                ctors.push((priority, symbol_ids[&r]));
            }
        }
    }
    if !ctors.is_empty() {
        p.clear();
        uint(&mut p, ctors.len() as u32);
        for (priority, symbol) in ctors {
            uint(&mut p, priority);
            uint(&mut p, symbol);
        }
        linking.push(6);
        blob(&mut linking, &p);
    }
    let mut groups = BTreeMap::new();
    for &(oi, object) in live {
        for group in &object.comdats {
            if groups.contains_key(group.name) {
                continue;
            }
            let mut entries = vec![];
            for &(kind, index) in &group.entries {
                let new = match kind {
                    ComdatKind::Data => data_ids.get(&(oi, index as usize)),
                    ComdatKind::Function => function_ids.get(&(oi, index as usize - object.imports.len())),
                    ComdatKind::Global => global_ids.get(&(oi, index as usize - object.globals.len())),
                    ComdatKind::Tag => tag_ids.get(&(oi, index as usize - object.tag_imports.len())),
                    ComdatKind::Custom => custom_ids.get(&(oi, index as usize)),
                };
                if let Some(&new) = new {
                    entries.push((kind, new));
                }
            }
            if !entries.is_empty() {
                groups.insert(group.name, entries);
            }
        }
    }
    if !groups.is_empty() {
        p.clear();
        uint(&mut p, groups.len() as u32);
        for (label, entries) in groups {
            name(&mut p, label);
            uint(&mut p, 0);
            uint(&mut p, entries.len() as u32);
            for (kind, index) in entries {
                p.push(kind as u8);
                uint(&mut p, index);
            }
        }
        linking.push(7);
        blob(&mut linking, &p);
    }
    // As in wasm-ld, the output names the indirect table even when only
    // legacy inputs, which have no table symbols, use it.
    let implicit_table = implicit_table_at.zip(tables.indirect);
    let write_implicit_table = |p: &mut Vec<u8>, index| {
        p.push(5);
        uint(p, 0x90); // Undefined, no-strip: legacy calls have no table relocation.
        uint(p, index);
    };
    p.clear();
    uint(&mut p, refs.len() as u32 + u32::from(implicit_table.is_some()));
    // Ordinary objects never need a common-size index. Build it lazily
    // once, instead of rescanning all live symbols for each output symbol.
    let common_sizes = std::cell::OnceCell::new();
    for (i, &r) in refs.iter().enumerate() {
        if let Some((at, index)) = implicit_table
            && at == i
        {
            write_implicit_table(&mut p, index);
        }
        let s = &objects[r.0].symbols[r.1];
        let mut flags = s.flags | extra_flags[&r];
        // wasm-ld's trap stub for a mismatched call is local, not hidden.
        if s.kind == 0 && s.local() && s.name.starts_with("signature_mismatch:") {
            flags &= !4;
        }
        if opts.undefined.iter().any(|name| name == s.name) {
            flags |= 0x80;
        }
        p.push(s.kind);
        uint(&mut p, flags);
        match s.kind {
            0 | 2 | 4 | 5 => {
                uint(&mut p, values[&r]);
                if !s.undefined() || flags & 0x40 != 0 {
                    name(&mut p, output_name(opts, s.name));
                }
            }
            1 => {
                name(&mut p, output_name(opts, s.name));
                if !s.undefined() {
                    let mut size = s.size;
                    let mut alignment = s.alignment;
                    if s.common() {
                        if let Some(sizes) = common_sizes.get_or_init(|| common::sizes(objects, live, &refs)) {
                            (size, alignment) = sizes[s.name];
                        } else {
                            for &(_, object) in live {
                                for other in &object.symbols {
                                    if other.common() && other.name == s.name {
                                        size = size.max(other.size);
                                        alignment = alignment.max(other.alignment);
                                    }
                                }
                            }
                        }
                    } else {
                        uint(&mut p, if s.absolute() { 0 } else { values[&r] });
                        bald_binary_write::write_uleb128(
                            &mut p,
                            s.offset
                                + if s.absolute() { 0 } else { data_layout.offsets[&(r.0, s.index as usize)] as u64 },
                        );
                    }
                    bald_binary_write::write_uleb128(&mut p, size);
                    if s.common() {
                        p.push(alignment as u8);
                    }
                }
            }
            3 => uint(
                &mut p,
                *custom_ids.get(&(r.0, s.index as usize)).context("section symbol targets unsupported section")?,
            ),
            _ => unreachable!(),
        }
    }
    if let Some((at, index)) = implicit_table
        && at >= refs.len()
    {
        write_implicit_table(&mut p, index);
    }
    // LLVM validates constructor symbol indices while reading the subsection.
    // Put the symbol table before constructors and COMDAT metadata.
    let mut metadata = vec![2, 8];
    blob(&mut metadata, &p);
    metadata.extend_from_slice(&linking[1..]);
    out.custom("linking", &metadata);
    for (index, label, mut relocs) in std::mem::take(&mut out.relocations) {
        relocs.sort_by_key(|r| r.offset);
        p = bald_wasm_reloc_sections::payload(index, &relocs)?;
        out.custom(&format!("reloc.{label}"), &p);
    }
    if opts.keep_metadata("name") {
        let mut literal = hashbrown::HashSet::new();
        let mut function_names = vec![None; counts[0] as usize + functions.len()];
        let mut global_names = vec![None; counts[2] as usize + globals.len()];
        for &r in &refs {
            let s = &objects[r.0].symbols[r.1];
            let (map, kind) = match s.kind {
                0 => (&mut function_names, 1),
                2 => (&mut global_names, 7),
                _ => continue,
            };
            // As in a final link, wasm-ld names a --wrap'ed body after the
            // wrapped symbol, not its `__real_` alias.
            let name = if s.kind == 0 { output_name(opts, s.name) } else { s.name };
            map[values[&r] as usize].get_or_insert(name);
            if let Some(debug) = objects[r.0].debug_names.get(&(kind, s.index)) {
                map[values[&r] as usize] = Some(*debug);
                if opts.diagnostics.demangle {
                    literal.insert((kind, values[&r]));
                }
            }
        }
        // A body no output symbol names (a weak copy another one's
        // definition won) keeps its own object's name, as in wasm-ld.
        let (mut named, mut own_names) = (usize::MAX, vec![]);
        for (position, &(oi, ci)) in functions.iter().enumerate() {
            let slot = &mut function_names[counts[0] as usize + position];
            if slot.is_none() {
                let object = &objects[oi];
                // Every object can hold thousands of such copies.
                if std::mem::replace(&mut named, oi) != oi {
                    own_names.clear();
                    own_names.resize(object.code.len(), None);
                    for s in object.symbols.iter().filter(|s| s.kind == 0 && !s.undefined()) {
                        let own = (s.index as usize).checked_sub(object.imports.len());
                        if let Some(own) = own.and_then(|own| own_names.get_mut(own)) {
                            own.get_or_insert(s.name);
                        }
                    }
                }
                *slot = own_names[ci];
            }
        }
        for (&r, &index) in &got {
            global_names[index as usize].get_or_insert(objects[r.0].symbols[r.1].name);
        }
        let data_names = data_layout.groups.iter().map(|g| Some(g.name.as_str())).collect();
        bald_wasm_metadata::metadata::names(
            par,
            &mut out.bytes,
            opts,
            &[
                // wasm-ld names no tables.
                (1, function_names),
                (7, global_names),
                (9, data_names),
            ],
            &literal,
            None,
        );
    }
    bald_wasm_metadata::metadata::append(&mut out.bytes, objects, active, features, opts);
    if opts.print_map || opts.map.is_some() {
        let named: hashbrown::HashSet<(usize, usize)> = (refs.iter())
            .map(|r| (r.0, &objects[r.0].symbols[r.1]))
            .filter(|(_, s)| s.kind == 1 && !s.undefined())
            .map(|(oi, s)| (oi, s.index as usize))
            .collect();
        let unnamed = (objects.iter().enumerate())
            .flat_map(|(oi, object)| (0..object.data.len()).map(move |di| (oi, di)))
            .filter(|segment| !named.contains(segment))
            .filter_map(|segment| data_ids.get(&segment).map(|&group| (segment, group)));
        let rows = refs
            .iter()
            .filter(|r| {
                let symbol = &objects[r.0].symbols[r.1];
                symbol.kind != 1 || !symbol.undefined()
            })
            .map(|&r| {
                let s = &objects[r.0].symbols[r.1];
                let location = if s.kind == 0 {
                    Location::Function(values[&r])
                } else if s.kind == 1 {
                    let offset =
                        s.offset + data_layout.offsets.get(&(r.0, s.index as usize)).copied().unwrap_or(0) as u64;
                    // Like wasm-ld, -r output places its segments in memory,
                    // so the map shows each symbol's address there.
                    let address = segment_addresses
                        .get(&(r.0, s.index as usize))
                        .filter(|_| !s.undefined() && !s.common() && !s.absolute())
                        .map_or(offset, |&address| address + s.offset);
                    Location::Data { segment: values.get(&r).copied(), offset, address }
                } else {
                    Location::Index(u64::from(values.get(&r).copied().unwrap_or(0)))
                };
                MapSymbol::new(&objects[r.0], r.1, location, || {
                    values.get(&r).and_then(|&i| data_layout.groups.get(i as usize)).map_or(".bss", |g| g.name.as_str())
                })
            })
            .chain(unnamed.map(|((oi, di), group)| {
                let offset = data_layout.offsets.get(&(oi, di)).copied().unwrap_or(0) as u64;
                let address = segment_addresses.get(&(oi, di)).copied().unwrap_or(offset);
                let location = Location::Data { segment: Some(group), offset, address };
                MapSymbol::segment(&objects[oi], di, location, &data_layout.groups[group as usize].name)
            }))
            .collect();
        reports::map(par, opts, &out.bytes, counts[0], counts[2], rows)?;
    }
    Ok(out.bytes)
}
