//! Emit prelaid-out code and retained relocations. Final layout and runtime
//! code remain in the linker; partial links share the relocation encoder.

use anyhow::{Context, Result, bail, ensure};
use bald_wasm_binary::Ref;
use bald_wasm_binary::binary::{Custom, Reader, blob, name, uint, uint_len};
use bald_wasm_object::object::Reloc;
use bald_wasm_options::AbiSymbol;
use bald_wasm_options::Options;
use bald_wasm_segments::segments;
use bald_wasm_strings::strings::Strings;
use bald_wasm_values::values;
use bald_wasm_wrap::wrap;
use hashbrown::HashMap;
use std::collections::BTreeMap;

pub struct Final<'a, 'b> {
    pub opts: &'a Options,
    pub inputs: bald_wasm_object::numbering::FinalInputs<'a, 'b>,
    pub resolve: &'a (dyn Fn(Ref) -> Ref + Sync),
    pub symbols: &'a [Ref],
    pub values: &'a values::SymbolValues,
    pub functions: &'a [(usize, usize)],
    /// Final indices include every synthetic or interleaved function body.
    pub function_ids: &'a bald_ragged_table::RaggedTable<Option<u32>>,
    pub globals: &'a [(usize, usize)],
    pub synthetic_globals: usize,
    pub synthetic_global_indices: &'a HashMap<String, u64>,
    pub tags: &'a std::collections::BTreeSet<(usize, usize)>,
    pub data: &'a [(usize, usize)],
    pub passive_data: &'a [(usize, usize)],
    pub data_addrs: &'a bald_ragged_table::RaggedTable<Option<u64>>,
    pub code_offsets: &'a bald_wasm_compress::compress::locations::Locations,
    pub custom_offsets: &'a HashMap<(usize, usize), u32>,
    pub custom_strings: &'a bald_wasm_strings::strings::CustomStrings,
    pub strings: &'a Strings,
    pub segments: &'a [segments::Output<'a>],
    pub imported: [usize; 6],
    /// The GOT import of each symbol reached through one.
    pub dynamic_got: &'a BTreeMap<Ref, u32>,
    /// The indirect function table's index, when the output has one.
    pub indirect_table: Option<u32>,
    /// The functions whose exports call them through a command wrapper.
    pub wrapper_ids: &'a HashMap<Ref, u32>,
    /// Defined ABI helper indices, in pre-input symbol insertion order.
    pub abi_exports: u8,
    pub ctors_id: Option<u32>,
    pub tls_id: Option<u32>,
    /// The constructors by priority, as `__wasm_call_ctors` calls them.
    pub constructors: &'a [(u32, Ref)],
}
impl<'a> Final<'a, '_> {
    pub fn append(&self, par: &bald_par::Par, pool: Option<&rayon::ThreadPool>, output: &mut Vec<u8>) -> Result<()> {
        let objects = self.inputs.objects();
        // The ABI definitions precede every input, whether their first use is
        // an input relocation or an explicitly requested export.
        let early = AbiSymbol::ALL.map(|abi| abi.present(self.opts).then(|| abi.name(self.opts)));
        let mut reader = Reader::new(output);
        reader.take(8)?;
        let mut sections = HashMap::new();
        let mut custom_sections = BTreeMap::new();
        let mut data_offsets = Vec::new();
        let mut global_fields = Vec::new();
        let mut index = 0u32;
        while !reader.done() {
            let id = reader.byte()?;
            let mut body = Reader::new(reader.blob()?);
            if id == 0 {
                // Only input custom sections get section symbols, as in
                // wasm-ld; dylink.0 is the linker's own.
                let label = body.name()?;
                if label != "dylink.0" {
                    custom_sections.insert(label, index);
                }
            } else {
                sections.insert(id, index);
            }
            if id == 6 && self.globals.iter().any(|&(oi, gi)| !objects[oi].defined_globals[gi].relocs.is_empty()) {
                for gi in 0..body.u32()? as usize {
                    bald_wasm_value_types::read_global(&mut body)?;
                    let start = body.pos;
                    let refs = bald_wasm_const_expr::global::read(&mut body)?;
                    if gi >= self.synthetic_globals && gi - self.synthetic_globals < self.globals.len() {
                        global_fields.push((start, refs));
                    }
                }
            }
            if id == 11 {
                for _ in 0..body.u32()? {
                    let bytes = body.data_segment()?;
                    data_offsets.push(body.pos - bytes.len());
                }
            }
            index += 1;
        }
        let combined = self.opts.pic() && !self.opts.shared_memory();
        let segment_index = segments::AddressIndex::new(self.segments);
        let data_location = |value: u64| -> Option<(u32, u64)> {
            // Cooperative threading's TLS templates stay segments of their
            // own in PIC output.
            let template = (self.opts.cooperative_threading())
                .then(|| segment_index.containing_or_end(value))
                .flatten()
                .map(|index| &self.segments[index])
                .filter(|s| s.runtime.tls);
            if let Some(s) = template {
                return s.runtime.index.map(|i| (i, value - s.runtime.address));
            }
            if combined {
                return (data_offsets.len() > self.passive_data.len())
                    .then_some((self.passive_data.len() as u32, value));
            }
            segment_index
                .containing_or_end(value)
                .map(|index| &self.segments[index])
                .and_then(|s| s.runtime.index.map(|i| (i, value - s.runtime.address)))
        };
        let linker = |oi: usize| objects[oi].name.starts_with("<linker-");
        // As in wasm-ld, the global symbols come first, in the order their
        // names first appear in the inputs, then each input's local ones.
        let first_seen = || {
            let mut first_seen = HashMap::new();
            for (oi, object) in (objects.iter().enumerate()).filter(|&(oi, _)| self.inputs.active()[oi] && !linker(oi))
            {
                // A mismatch stub's reference places its name: wasm-ld's definition takes its slot.
                for (si, s) in object.symbols.iter().enumerate() {
                    let stub = s.name.strip_prefix("signature_mismatch:").filter(|_| s.kind == 0 && s.local());
                    let Some(name) = stub.or((!s.local()).then_some(s.name)) else { continue };
                    let (rank, entry) =
                        (object.symbol_rank(oi, si), first_seen.entry(wrap::output_name(self.opts, name)));
                    entry.and_modify(|old| *old = std::cmp::min(*old, rank)).or_insert(rank);
                }
                // Legacy objects synthesize the ABI table while being read,
                // before symbols from the next input are inserted.
                if object.tables.iter().any(|t| t.name == "__indirect_function_table")
                    && !object.symbols.iter().any(|s| s.kind == 5)
                {
                    first_seen.entry("__indirect_function_table").or_insert_with(|| object.implicit_table_rank(oi));
                }
            }
            first_seen
        };
        // Each of these reads every input symbol.
        let (retained, first_seen) = match pool {
            Some(pool) => par.install_in(pool, |par| par.join(|_| self.retained_values(), |_| first_seen())),
            None => (self.retained_values(), first_seen()),
        };
        let symbols = &retained.symbols;
        let mut symbol_ids = values::IndexedValues::new(objects.iter().map(|o| o.symbols.len()));
        let mut symtab = vec![];
        // Each input keeps its own undefined symbol for a name the link
        // supplies (__stack_pointer, an import); like wasm-ld, list it once.
        let mut undefined_ids = HashMap::new();
        let mut count = 0;
        let mut abi_used = [false; 6];
        // ABI definitions depend on live references. Alias-only retention
        // supplies extra values locally, so require the original live value.
        for &(oi, si) in symbols {
            let symbol = &objects[oi].symbols[si];
            // output_name only strips __real_; an ABI spelling and any
            // alias that can produce it therefore already begin with __.
            if !symbol.name.starts_with("__") || !self.inputs.active()[oi] || linker(oi) || symbol.local() {
                continue;
            }
            let output_name = wrap::output_name(self.opts, symbol.name);
            if output_name.starts_with("__")
                && let Some(i) = early.iter().position(|abi| *abi == Some(output_name))
            {
                abi_used[i] |= self.values.get(&(oi, si)).is_some();
            }
        }
        const TABLE: &str = "__indirect_function_table";
        for (i, abi) in early.iter().enumerate() {
            let Some(abi) = abi else { continue };
            if self.abi_exports & AbiSymbol::ALL[i].bit() == 0 && !abi_used[i] {
                continue;
            }
            let (kind, value) = match AbiSymbol::ALL[i] {
                AbiSymbol::CallCtors => (0, self.ctors_id.map(u64::from)),
                AbiSymbol::InitTls => (0, self.tls_id.map(u64::from)),
                AbiSymbol::StackPointer | AbiSymbol::TlsBase | AbiSymbol::TlsSize | AbiSymbol::TlsAlign => {
                    (2, self.synthetic_global_indices.get(*abi).copied())
                }
            };
            let Some(value) = value else { continue };
            undefined_ids.insert((kind, *abi, value), count);
            count += 1;
            symtab.push(kind);
            // An explicit entry is visible, while other ABI definitions
            // retain their visibility independently of ordinary exports.
            let visible =
                AbiSymbol::ALL[i] == AbiSymbol::StackPointer || self.opts.module.entry.as_deref() == Some(*abi);
            uint(&mut symtab, if visible { 0 } else { 4 });
            uint(&mut symtab, value.try_into()?);
            name(&mut symtab, abi);
        }
        // PIC bases exist independently of input references. Their symbol
        // indices precede the inputs, just like the imported ABI globals.
        if self.opts.pic() {
            let named = || symbols.iter().map(|r| (r, &objects[r.0].symbols[r.1]));
            // The __stack_pointer import is created just before them; it is
            // listed where an input uses it.
            let stack_pointer = (named().find(|(_, s)| s.name == "__stack_pointer"))
                .filter(|(_, s)| s.kind == 2 && s.undefined() && !self.opts.cooperative_threading())
                .and_then(|(r, _)| retained.get(r).map(|&value| ("__stack_pointer", value)));
            let bases = ["__memory_base", "__table_base", "__table_base32"].into_iter();
            let bases = bases.filter_map(|base| self.synthetic_global_indices.get(base).map(|&value| (base, value)));
            // With cooperative threading, the TLS base functions follow:
            // the first function imports, where no input defines them.
            let tls_imports = (["__wasm_set_tls_base", "__wasm_get_tls_base"].into_iter())
                .filter(|&n| self.opts.cooperative_threading() && !named().any(|(_, s)| s.name == n && !s.undefined()));
            let globals = stack_pointer.into_iter().chain(bases).map(|(name, value)| (2, name, value));
            for (kind, name, value) in globals.chain(tls_imports.zip(0..).map(|(name, value)| (0, name, value))) {
                undefined_ids.insert((kind, name, value), count);
                count += 1;
                symtab.push(kind);
                uint(&mut symtab, 0x10);
                uint(&mut symtab, value.try_into()?);
            }
        }
        let rank = |r: &Ref| {
            let s = &objects[r.0].symbols[r.1];
            let name = wrap::output_name(self.opts, s.name);
            if let Some(i) = early.iter().position(|early| *early == Some(name)) {
                (0, i, 0)
            } else {
                let (oi, si) = first_seen.get(name).copied().unwrap_or_else(|| objects[r.0].symbol_rank(r.0, r.1));
                (1, oi, si)
            }
        };
        // As in wasm-ld, the linker's own symbols are listed when an input
        // refers to them.
        #[derive(Clone, Copy)]
        enum SymbolSource<'n> {
            Input(Ref),
            IndirectTable(u32),
            // A weak function stub that an input lists again among its
            // locals, standing for the global symbol `Ref`.
            WeakStubCopy(Ref, Ref, &'n str, u64),
        }
        let mut globals: Vec<SymbolSource> = (symbols.iter())
            .filter(|r| !objects[r.0].symbols[r.1].local())
            .filter(|r| {
                !linker(r.0) || first_seen.contains_key(wrap::output_name(self.opts, objects[r.0].symbols[r.1].name))
            })
            .map(|&r| SymbolSource::Input(r))
            .collect();
        // The linker's indirect function table, where an input names it, or
        // after the inputs' symbols.
        if let Some(index) = self.indirect_table.filter(|_| {
            first_seen.contains_key(TABLE)
                && !(symbols.iter()).any(|r| {
                    let s = &objects[r.0].symbols[r.1];
                    s.kind == 5 && s.name == TABLE
                })
        }) {
            globals.push(SymbolSource::IndirectTable(index));
        }
        let (oi, si) = first_seen.get(TABLE).copied().unwrap_or((usize::MAX, 0));
        let table_rank = (1, oi, si);
        // Ranking resolves input names; compute it once per retained global.
        globals.sort_by_cached_key(|r| match r {
            SymbolSource::Input(r) => rank(r),
            SymbolSource::IndirectTable(_) | SymbolSource::WeakStubCopy(..) => table_rank,
        });
        // wasm-ld turns a missing weak function into a local stub symbol,
        // which every input that names it lists again among its locals; its
        // relocations take the last of those entries (Writer::assignSymtab).
        let stub_value = |r: &Ref| {
            let s = &objects[r.0].symbols[r.1];
            (s.kind == 0 && s.undefined() && s.weak() && !s.local())
                .then(|| retained.get(r).copied())
                .flatten()
                .filter(|&value| value >= self.imported[0] as u64)
        };
        let weak_stubs: HashMap<&str, (Ref, u64)> = (globals.iter())
            .filter_map(|source| match *source {
                SymbolSource::Input(r) => stub_value(&r).map(|value| (objects[r.0].symbols[r.1].name, (r, value))),
                SymbolSource::IndirectTable(_) | SymbolSource::WeakStubCopy(..) => None,
            })
            .collect();
        let mut locals: Vec<(Ref, SymbolSource<'_>)> = (symbols.iter())
            .filter(|r| objects[r.0].symbols[r.1].local())
            .map(|&r| (r, SymbolSource::Input(r)))
            .collect();
        if !weak_stubs.is_empty() {
            for (oi, object) in objects.iter().enumerate().filter(|&(oi, _)| self.inputs.active()[oi] && !linker(oi)) {
                for (si, s) in object.symbols.iter().enumerate() {
                    if s.kind == 0
                        && s.undefined()
                        && !s.local()
                        && let Some(&(target, value)) = weak_stubs.get(s.name)
                    {
                        locals.push(((oi, si), SymbolSource::WeakStubCopy((oi, si), target, s.name, value)));
                    }
                }
            }
            locals.sort_by_key(|&(r, _)| r);
        }
        let mut stub_copies = Vec::new();
        let ordered = globals.into_iter().chain(locals.into_iter().map(|(_, source)| source));
        for r in ordered {
            let r = match r {
                SymbolSource::Input(r) => r,
                SymbolSource::WeakStubCopy(copy, target, name, value) => {
                    stub_copies.push((copy, target, count));
                    count += 1;
                    symtab.push(0);
                    uint(&mut symtab, 6);
                    uint(&mut symtab, value.try_into()?);
                    bald_wasm_binary::binary::name(
                        &mut symtab,
                        &stub_name("undefined_weak:", name, self.opts.diagnostics.demangle),
                    );
                    continue;
                }
                SymbolSource::IndirectTable(index) => {
                    count += 1;
                    symtab.push(5);
                    if (index as usize) < self.imported[5] {
                        uint(&mut symtab, 0x90);
                        uint(&mut symtab, index);
                    } else {
                        // As in wasm-ld, --export-table (but not
                        // --export-all) makes the table visible.
                        uint(&mut symtab, if self.opts.table.exported(false) { 0 } else { 4 });
                        uint(&mut symtab, index);
                        name(&mut symtab, TABLE);
                    }
                    continue;
                }
            };
            let s = &objects[r.0].symbols[r.1];
            // A weak undefined function taken only by address has no index:
            // it gets no symbol, and `add` drops relocations against it.
            let Some(&value) = retained.get(&r) else {
                continue;
            };
            if s.undefined() {
                if let Some(&id) = undefined_ids.get(&(s.kind, s.name, value)) {
                    symbol_ids.insert(r, id);
                    continue;
                }
                undefined_ids.insert((s.kind, s.name, value), count);
            }
            symbol_ids.insert(r, count);
            count += 1;
            let mut flags = s.flags;
            if s.common() {
                flags &= !3;
            }
            if matches!(s.kind, 0 | 2 | 4 | 5) {
                if value >= self.imported[s.kind as usize] as u64 {
                    flags &= !0x10;
                } else if wrap::output_name(self.opts, s.name) != s.name {
                    flags |= 0x40;
                }
            }
            if s.kind == 2
                && flags & 0x10 == 0
                && s.name != self.opts.stack_pointer_name()
                && self.synthetic_global_indices.get(s.name) == Some(&value)
            {
                flags |= 4;
            }
            // wasm-ld defines the indirect function table hidden, but for
            // --export-table, whether or not an input names it.
            if s.kind == 5 && s.name == TABLE && flags & 0x10 == 0 {
                flags = if self.opts.table.exported(false) { 0 } else { 4 };
            }
            // wasm-ld makes the entry symbol visible, as it exports it,
            // unless a command wrapper takes over its exports: then the
            // wrapped function is hidden and no longer exported.
            if self.wrapper_ids.contains_key(&r) {
                flags = (flags | 4) & !0x20;
            } else if !s.local() && !s.undefined() && self.opts.module.entry.as_deref() == Some(s.name) {
                flags &= !4;
            }
            let mut weak_stub = (s.kind == 0 && s.undefined() && s.weak() && value >= self.imported[0] as u64)
                .then(|| stub_name("undefined_weak:", s.name, self.opts.diagnostics.demangle));
            if weak_stub.is_some() {
                flags = 6;
            } else if let Some(symbol) = s.name.strip_prefix("signature_mismatch:").filter(|_| s.kind == 0 && s.local())
            {
                // wasm-ld's trap stub for a mismatched call is local, not hidden.
                weak_stub = Some(stub_name("signature_mismatch:", symbol, self.opts.diagnostics.demangle));
                flags = 2;
            }
            // As in wasm-ld, an import's name is its symbol's unless the
            // symbol names it explicitly.
            let named = flags & 0x10 == 0 || flags & 0x40 != 0;
            let location =
                if s.kind == 1 && !s.undefined() && !s.absolute() && !objects[r.0].name.starts_with("<linker-") {
                    data_location(value)
                } else {
                    None
                };
            if s.kind == 1 && !s.undefined() && location.is_none() {
                flags |= 0x200;
            }
            symtab.push(s.kind);
            uint(&mut symtab, flags);
            match s.kind {
                0 | 2 | 4 | 5 => {
                    uint(&mut symtab, value.try_into()?);
                    if named {
                        name(&mut symtab, weak_stub.as_deref().unwrap_or_else(|| wrap::output_name(self.opts, s.name)));
                    }
                }
                1 => {
                    name(&mut symtab, wrap::output_name(self.opts, s.name));
                    if !s.undefined() {
                        let (segment, offset) = location.unwrap_or((0, value));
                        uint(&mut symtab, segment);
                        bald_binary_write::write_uleb128(&mut symtab, offset);
                        bald_binary_write::write_uleb128(&mut symtab, s.size);
                    }
                }
                _ => bail!("unsupported retained symbol kind {}", s.kind),
            }
        }
        // Every reference to a weak stub takes its last entry.
        let last_copies: HashMap<Ref, usize> = stub_copies.iter().map(|&(_, target, id)| (target, id)).collect();
        for (copy, target, _) in stub_copies {
            symbol_ids.insert(copy, last_copies[&target]);
            symbol_ids.insert(target, last_copies[&target]);
        }
        // A function taken only by address has no index; its GOT relocations
        // name the GOT.func import, an undefined global under its name.
        let got_only: Vec<(Ref, u32)> = self
            .dynamic_got
            .iter()
            .filter(|&(r, _)| {
                let s = &objects[r.0].symbols[r.1];
                s.kind == 0 && s.undefined() && symbol_ids.get(r).is_none()
            })
            .map(|(&r, &index)| (r, index))
            .collect();
        for (r, index) in got_only {
            let s = &objects[r.0].symbols[r.1];
            if let Some(&id) = undefined_ids.get(&(2, s.name, u64::from(index))) {
                symbol_ids.insert(r, id);
                continue;
            }
            undefined_ids.insert((2, s.name, u64::from(index)), count);
            symbol_ids.insert(r, count);
            count += 1;
            symtab.push(2);
            // LLVM refuses a weak undefined global: the import info carries it.
            uint(&mut symtab, 0x10 | 0x40);
            uint(&mut symtab, index);
            name(&mut symtab, wrap::output_name(self.opts, s.name));
        }
        let mut section_symbols = HashMap::new();
        // As in wasm-ld, in the order of the sections themselves.
        let mut in_order: Vec<_> = custom_sections.iter().collect();
        in_order.sort_by_key(|(_, section)| **section);
        for (i, (label, &section)) in in_order.into_iter().enumerate() {
            section_symbols.insert(label.as_str(), count + i);
            symtab.push(3);
            uint(&mut symtab, 2);
            uint(&mut symtab, section);
        }
        // Ranking and undefined coalescing are finished. Release their maps
        // before allocating the encoded linking section and relocations.
        drop(first_seen);
        drop(undefined_ids);
        let count: u32 = (count + custom_sections.len()).try_into()?;
        let mut linking = vec![2, 8];
        uint(&mut linking, (uint_len(count) + symtab.len()).try_into()?);
        uint(&mut linking, count);
        linking.extend_from_slice(&symtab);
        drop(symtab);
        let mut info = vec![];
        uint(&mut info, data_offsets.len().try_into()?);
        for &(oi, di) in self.passive_data {
            name(&mut info, objects[oi].data_names[di]);
            uint(&mut info, objects[oi].data[di].alignment());
            uint(&mut info, u32::from(objects[oi].data[di].retain) << 2);
        }
        let mut alignments = vec![0; data_offsets.len()];
        for &(oi, di) in self.data {
            if let Some((index, _)) = self.data_addrs[oi][di].and_then(data_location) {
                alignments[index as usize] = alignments[index as usize].max(objects[oi].data[di].alignment());
            }
        }
        if combined && data_offsets.len() > self.passive_data.len() {
            // The one segment at __memory_base is as aligned as its data;
            // cooperative threading's TLS templates follow it.
            name(&mut info, segments::combined_name(self.segments, self.opts.cooperative_threading()));
            uint(&mut info, alignments[self.passive_data.len()]);
            uint(&mut info, 0);
            for segment in (self.segments.iter()).filter(|s| self.opts.cooperative_threading() && s.runtime.tls) {
                if let Some(index) = segment.runtime.index {
                    name(&mut info, &segment.name);
                    uint(&mut info, alignments[index as usize]);
                    uint(&mut info, 2);
                }
            }
        } else {
            for segment in self.segments.iter().filter(|s| s.runtime.index.is_some()) {
                name(&mut info, &segment.name);
                uint(&mut info, alignments[segment.runtime.index.unwrap() as usize]);
                uint(&mut info, u32::from(segment.runtime.tls) << 1);
            }
        }
        // As in wasm-ld, a module without data segments has no segment
        // info, and the init functions follow it.
        if !data_offsets.is_empty() {
            linking.push(5);
            blob(&mut linking, &info);
        }
        let init: Vec<_> = (self.constructors.iter())
            .filter_map(|&(priority, r)| symbol_ids.get(&r).map(|&id| (priority, id)))
            .collect();
        if !init.is_empty() {
            info.clear();
            uint(&mut info, init.len().try_into()?);
            for (priority, id) in init {
                uint(&mut info, priority);
                uint(&mut info, id.try_into()?);
            }
            linking.push(6);
            blob(&mut linking, &info);
        }
        self.append_comdats(&mut linking, &data_location)?;
        let mut added = Custom::named("linking");
        added.push(linking.into());
        drop(info);
        let add = |relocs: &mut Vec<Reloc>, oi: usize, rel: &Reloc, offset: usize| -> Result<()> {
            let mut new = rel.clone();
            new.offset = offset;
            if let Some(index) = rel.type_index() {
                new.index = self.inputs.rows()[oi][index.0 as usize];
            } else if rel.kind == 9 {
                let input_section = objects[oi].symbols[rel.index()].index as usize;
                let input = objects[oi].custom_at(input_section).context("missing relocation section")?;
                let input = &objects[oi].custom[input];
                if !self.custom_offsets.contains_key(&(oi, input_section)) {
                    return Ok(());
                }
                new.index = section_symbols
                    .get(input.name.as_str())
                    .copied()
                    .context("missing output section symbol")?
                    .try_into()?;
                new.addend = u64::try_from(rel.addend)
                    .ok()
                    .and_then(|offset| self.custom_strings.address((oi, input_section), offset))
                    .map_or_else(
                        || {
                            // A losing COMDAT section has no output offset.
                            self.custom_offsets
                                .get(&(oi, input_section))
                                .map(|&offset| i128::from(offset) + i128::from(rel.addend))
                                .context("relocation to discarded custom section")
                        },
                        |address| Ok(i128::from(address)),
                    )?
                    .try_into()?;
            } else {
                let target = (self.resolve)((oi, rel.index()));
                // A GOT-only function has no function index. Its data
                // address is installed by __wasm_apply_data_relocs, and
                // debug function references are tombstoned. Only actual GOT
                // global-index references can name its retained global.
                if objects[target.0].symbols[target.1].kind == 0
                    && self.dynamic_got.contains_key(&target)
                    && retained.get(&target).is_none()
                    && !matches!(rel.kind, 7 | 13)
                {
                    return Ok(());
                }
                let Some(&id) = symbol_ids.get(&target) else {
                    // Debug references to discarded chunks are already tombstoned.
                    return Ok(());
                };
                new.index = id.try_into()?;
                let s = &objects[target.0].symbols[target.1];
                if s.kind == 1
                    && !s.undefined()
                    && !s.absolute()
                    && !s.common()
                    && let Some(address) = self.strings.symbol_address(target.0, s)
                {
                    new.addend = (i128::from(address) + i128::from(rel.addend)
                        - i128::from(*retained.get(&target).expect("retained relocation target")))
                    .try_into()?;
                }
                if matches!(rel.kind, 8 | 22) && !s.undefined() && rel.addend >= 0 {
                    let ci = s.index as usize - objects[target.0].imports.len();
                    if let Some(location) = self.code_offsets.get((target.0, ci)) {
                        // Relocation addends are signed, including references
                        // immediately before the function's first byte.
                        new.addend =
                            (i128::from(location.address(rel.addend)?) - i128::from(location.start)).try_into()?;
                    }
                }
            }
            relocs.push(new);
            Ok(())
        };
        /// Whose relocations a thread translates.
        enum Job<'j> {
            Functions(&'j [Ref]),
            Globals,
            Data(&'j [Ref]),
            Custom(usize, &'j bald_wasm_object::object::Custom<'j>, u32),
        }
        let mut jobs = Vec::new();
        let relocated = |list: &[Ref], any: &dyn Fn(Ref) -> bool| list.iter().any(|&r| any(r));
        if let Some(&code) = sections.get(&10) {
            jobs.extend(self.functions.chunks(256).map(|run| ((code, "CODE"), Job::Functions(run))));
        }
        if !global_fields.is_empty() {
            jobs.push(((sections[&6], "GLOBAL"), Job::Globals));
        }
        for run in self.data.chunks(256) {
            if relocated(run, &|(oi, di)| !objects[oi].data[di].relocs.is_empty()) {
                jobs.push(((sections[&11], "DATA"), Job::Data(run)));
            }
        }
        for (oi, object) in objects.iter().enumerate().filter(|(i, _)| self.inputs.active()[*i]) {
            for input in &object.custom {
                if let Some(&base) = self.custom_offsets.get(&(oi, input.section))
                    && !input.chunk.relocs.is_empty()
                {
                    jobs.push(((custom_sections[&input.name], &input.name), Job::Custom(oi, input, base)));
                }
            }
        }
        let translate = |job: Job<'_>, relocs: &mut Vec<Reloc>| -> Result<()> {
            match job {
                Job::Functions(functions) => {
                    for &(oi, ci) in functions {
                        let location = self.code_offsets.get((oi, ci)).expect("missing code offset");
                        relocs.reserve(objects[oi].code[ci].relocs.len());
                        for rel in objects[oi].relocs(&objects[oi].code[ci]) {
                            add(relocs, oi, &rel, location.address(rel.offset.try_into()?)?.try_into()?)?;
                        }
                    }
                }
                Job::Globals => {
                    for (&(oi, gi), (base, output_refs)) in self.globals.iter().zip(&global_fields) {
                        let object = &objects[oi];
                        let input_refs = &object.global_refs[gi];
                        ensure!(input_refs.len() == output_refs.len(), "global initializer operands changed");
                        for rel in object.relocs(&object.defined_globals[gi]) {
                            let shift: isize = (input_refs.iter().zip(output_refs))
                                .filter(|(input, _)| input.end <= rel.offset)
                                .map(|(input, output)| {
                                    (output.end - output.start) as isize - (input.end - input.start) as isize
                                })
                                .sum();
                            let offset =
                                rel.offset.checked_add_signed(shift).context("global relocation offset overflow")?;
                            add(relocs, oi, &rel, base + offset)?;
                        }
                    }
                }
                Job::Data(data) => {
                    for &(oi, di) in data {
                        if objects[oi].data[di].relocs.is_empty() {
                            continue;
                        }
                        let (segment, offset) = data_location(self.data_addrs[oi][di].expect("missing data address"))
                            .context("missing relocated data segment")?;
                        let base = data_offsets[segment as usize] + usize::try_from(offset)?;
                        for rel in objects[oi].relocs(&objects[oi].data[di]) {
                            add(relocs, oi, &rel, base + rel.offset)?;
                        }
                    }
                }
                Job::Custom(oi, input, base) => {
                    relocs.reserve(input.chunk.relocs.len());
                    for rel in objects[oi].relocs(&input.chunk) {
                        add(relocs, oi, &rel, base as usize + rel.offset)?;
                    }
                }
            }
            Ok(())
        };
        let relocations = match pool {
            Some(pool) => par.install_in(pool, |par| bald_wasm_reloc_sections::sections(Some(par), jobs, translate)),
            None => bald_wasm_reloc_sections::sections(None, jobs, translate),
        }?;
        let names: Vec<String> = relocations.iter().map(|((_, label), _)| format!("reloc.{label}")).collect();
        let mut added = vec![added];
        for (name, (_, pieces)) in names.iter().zip(relocations) {
            let mut section = Custom::named(name);
            pieces.into_iter().for_each(|piece| section.push(piece.into()));
            added.push(section);
        }
        bald_wasm_customs::append(par, pool, output, added, 0);
        Ok(())
    }
}

/// wasm-ld names a trap stub after its symbol as it prints it: demangled
/// unless `--no-demangle`, and C's `main(argc, argv)` (`__main_argc_argv`)
/// as `main` either way.
fn stub_name(prefix: &str, symbol: &str, demangle: bool) -> String {
    use bald_wasm_metadata::metadata::{MAIN_ARGC_ARGV, display_name};
    if symbol == MAIN_ARGC_ARGV {
        return format!("{prefix}main");
    }
    display_name(&format!("{prefix}{symbol}"), demangle).into_owned()
}
