use crate::names::{DebugNameKind, Names};
use crate::object::{Chunk, Comdat, ComdatKind, Custom, Import, Object, Symbol};
use anyhow::{Context, Result, bail, ensure};
use bald_input_archive::display_name as member;
use bald_wasm_binary::binary::Reader;
pub fn parse<'a>(name: String, bytes: &'a [u8]) -> Result<Object<'a>> {
    parse_checked(name.clone(), bytes, false).with_context(|| member(&name).into_owned())
}
pub fn parse_for_link<'a>(opts: &crate::Options, name: String, bytes: &'a [u8]) -> Result<Object<'a>> {
    parse_checked(name.clone(), bytes, opts.sections.strips_debug()).with_context(|| member(&name).into_owned())
}
/// Check that a function body starts with a well-formed vector of local
/// declarations, which an assembler-written body without `.functype` lacks
/// (LLD #63811). Its instructions are left to the engine's validation.
fn check_body(body: &[u8]) -> Result<()> {
    let mut r = Reader::new(body);
    for _ in 0..r.u32()? {
        r.u32()?;
        bald_wasm_value_types::read_value(&mut r)?;
    }
    Ok(())
}
/// Validate a memory type, returning whether it is 64-bit.
fn memory_limits(s: &mut Reader<'_>, unsupported: &str) -> Result<bool> {
    let flags = s.u32()?;
    ensure!(flags & !13 == 0, "{unsupported}");
    let memory64 = flags & 4 != 0;
    let minimum = s.address(memory64)?;
    let maximum = if flags & 1 != 0 { Some(s.address(memory64)?) } else { None };
    let page_bits = if flags & 8 != 0 {
        let bits = s.u32()?;
        ensure!(bits < 32, "invalid input memory page size");
        bits
    } else {
        16
    };
    ensure!(maximum.is_none_or(|max| minimum <= max), "memory minimum exceeds maximum");
    let address_bits = if memory64 { 64 } else { 32 };
    let max_pages = 1u128 << (address_bits - page_bits);
    ensure!(
        u128::from(minimum) <= max_pages && maximum.is_none_or(|max| u128::from(max) <= max_pages),
        "input memory limits exceed the address width"
    );
    Ok(memory64)
}
const FINAL_MODULE: &str = "missing linking metadata: final modules are not object files";
/// Whether a `linking` section follows.
#[cold]
fn has_linking(mut rest: Reader<'_>) -> Result<bool> {
    while !rest.done() {
        let custom = rest.byte()? == 0;
        let section = rest.blob()?;
        if custom && Reader::new(section).name_ref()? == "linking" {
            return Ok(true);
        }
    }
    Ok(false)
}
// Keep optional export checks out of the main parser's hot loops.
#[inline(never)]
fn validate_exports(exports: &[(String, u32)], function_count: usize) -> Result<()> {
    for (_, index) in exports {
        ensure!((*index as usize) < function_count, "invalid exported function index");
    }
    // Names may repeat, as in wasm-ld (libObject does not check them): LLVM
    // copies `export_name` onto the local `.L<f>_bitcast*` wrapper it makes
    // when f is called with another signature, so an LTO object can name
    // two bodies f_x. Export selection decides which body gets the name.
    Ok(())
}

// Keep the decoder's loops unchanged; validate the borrowed section framing
// and optional exports once the object has been decoded.
fn parse_checked<'a>(name: String, bytes: &'a [u8], strip_debug: bool) -> Result<Object<'a>> {
    let object = parse_inner(name, bytes, strip_debug)?;
    let mut r = Reader::new(&bytes[8..]);
    let mut order = bald_wasm_section_rank::Order::default();
    while !r.done() {
        let id = r.byte()?;
        let body = r.blob()?;
        if id != 0 {
            ensure!(bald_wasm_section_rank::section_rank(id).is_some(), "unknown section {id}");
            ensure!(order.known(id), "section {id} is out of order");
        } else {
            let name = Reader::new(body).name_ref()?;
            ensure!(order.custom(name), "section {name} is out of order");
        }
    }
    if !object.exports.is_empty() {
        validate_exports(&object.exports, object.imports.len() + object.functions.len())?;
    }
    Ok(object)
}

fn parse_inner<'a>(name: String, bytes: &'a [u8], strip_debug: bool) -> Result<Object<'a>> {
    let mut r = Reader::new(bytes);
    ensure!(bytes.starts_with(b"\0asm\x01\0\0\0"), "expected a WebAssembly relocatable object");
    r.pos = 8;
    let mut debug_names = None;
    let mut table_symbols = 0;
    let mut o = Object { name, file: bytes, ..Default::default() };
    let mut elements = Vec::new();
    let mut sections = Vec::new();
    let mut linking = None;
    let mut data_count = None;
    let mut has_memory = false;
    let mut relocations = Vec::new();
    let mut seen = [false; 14];
    while !r.done() {
        let id = r.byte()?;
        let bytes = r.blob()?;
        sections.push(id);
        let mut s = Reader::new(bytes);
        ensure!((id as usize) < seen.len(), "unsupported section {id}");
        if id != 0 {
            ensure!(!seen[id as usize], "duplicate section {id}");
            seen[id as usize] = true;
        }
        match id {
            0 => {
                let name = s.name()?;
                match name.as_str() {
                    "linking" => {
                        ensure!(linking.is_none(), "duplicate linking metadata");
                        linking = Some(&bytes[s.pos..]);
                    }
                    "target_features" => {
                        for _ in 0..s.u32()? {
                            // Current wasm-ld knows only used (+) and
                            // disallowed (-) features, not LLVM 18's
                            // required (=) prefix.
                            let policy = crate::object::FeaturePolicy::from_prefix(s.byte()?)
                                .ok_or_else(|| anyhow::anyhow!("unknown feature policy prefix"))?;
                            // As in wasm-ld, a feature only marks what the
                            // compiler may use: `+multimemory` objects
                            // (`-mcpu=bleeding-edge`) still have one memory,
                            // and a second one is refused where it is read.
                            let feature = s.name()?;
                            ensure!(
                                o.features.iter().all(|(_, seen)| *seen != feature),
                                "target features section contains repeated feature \"{feature}\""
                            );
                            if feature == "memory64" && policy == crate::object::FeaturePolicy::Used {
                                o.memory64 = true;
                            }
                            o.features.push((policy, feature));
                        }
                        s.finish()?;
                    }
                    // As in LLVM, relocations apply to an earlier section.
                    x if x.starts_with("reloc.") => {
                        let target = Reader::new(&bytes[s.pos..]).u32()? as usize;
                        ensure!(target + 1 < sections.len(), "invalid relocation section index: {target}");
                        relocations.push(&bytes[s.pos..])
                    }
                    "name" => {
                        while !s.done() {
                            let kind = s.byte()?;
                            let mut sub = Reader::new(s.blob()?);
                            if let Some(kind) = DebugNameKind::from_byte(kind) {
                                let count = sub.u32()? as usize;
                                // Each entry needs an index and a name-length byte.
                                // Bound the reservation by actual input, not its count.
                                let debug_names = debug_names.get_or_insert_with(Names::default);
                                debug_names.reserve(count.min((sub.bytes.len() - sub.pos) / 2));
                                for _ in 0..count {
                                    let index = sub.u32()?;
                                    let name = sub.name_ref()?;
                                    if let Some(previous) = debug_names.insert(kind, index, name) {
                                        let what = match kind {
                                            DebugNameKind::Function => "function",
                                            DebugNameKind::Global => "global",
                                            DebugNameKind::Data => "data segment",
                                        };
                                        bail!(
                                            "duplicate debug name index: {what} {index} is named both \"{previous}\" and \"{name}\""
                                        );
                                    }
                                }
                                sub.finish()?;
                            }
                        }
                    }
                    "producers" => {
                        let mut fields = 0u8;
                        for _ in 0..s.u32()? {
                            let field = s.name_ref()?;
                            let bit = match field {
                                "language" => 1,
                                "processed-by" => 2,
                                "sdk" => 4,
                                _ => {
                                    bail!("producers section field is not named one of language, processed-by, or sdk")
                                }
                            };
                            ensure!(fields & bit == 0, "producers section contains repeated field");
                            fields |= bit;
                            let count = s.u32()?;
                            let mut tools = hashbrown::HashSet::new();
                            for _ in 0..count {
                                let tool = s.name_ref()?;
                                ensure!(
                                    count <= 1 || tools.insert(tool),
                                    "producers section contains repeated producer"
                                );
                                o.producers.push((field.to_owned(), tool.to_owned(), s.name()?));
                            }
                        }
                        s.finish()?;
                    }
                    "dylink" | "dylink.0" => bail!("dynamic linking is not supported"),
                    _ => o.custom.push(Custom {
                        name,
                        section: sections.len() - 1,
                        chunk: Chunk::new(&bytes[s.pos..], 0),
                    }),
                }
            }
            1 => {
                o.type_info.read(bytes)?;
            }
            2 => {
                for _ in 0..s.u32()? {
                    let module = s.name_ref()?;
                    let name = s.name_ref()?;
                    match s.byte()? {
                        0 => {
                            let ty = s.u32()?;
                            o.imports.push(Import { module, name, ty });
                        }
                        1 => {
                            let ty = bald_wasm_types::table_type::TableType::read(&mut s)?;
                            o.tables.push(Import { module, name, ty: u32::from(ty.wide) << 2 });
                            o.table_types.push(ty);
                        }
                        2 => {
                            ensure!(!has_memory, "multiple input memories are unsupported");
                            has_memory = true;
                            o.memory64 = memory_limits(&mut s, "unsupported input memory limits")?;
                        }
                        3 => {
                            let ty = bald_wasm_value_types::read_global(&mut s)?;
                            o.globals.push(Import { module, name, ty });
                        }
                        4 => {
                            ensure!(s.byte()? == 0, "invalid exception tag attribute");
                            let ty = s.u32()?;
                            o.tag_imports.push(Import { module, name, ty });
                        }
                        k => bail!("unsupported import kind {k}"),
                    }
                }
                s.finish()?;
            }
            4 => {
                for _ in 0..s.u32()? {
                    o.table_types.push(bald_wasm_types::table_type::TableType::read(&mut s)?);
                }
                s.finish()?;
            }
            5 => {
                ensure!(!has_memory, "multiple input memories are unsupported");
                has_memory = true;
                ensure!(s.u32()? == 1, "partial objects must have one memory");
                o.memory64 = memory_limits(&mut s, "unsupported partial object memory limits")?;
                s.finish()?;
            }
            3 => {
                let count = s.u32()? as usize;
                o.functions.reserve(count.min(s.bytes.len() - s.pos));
                for _ in 0..count {
                    o.functions.push(s.u32()?);
                }
                s.finish()?;
            }
            13 => {
                for _ in 0..s.u32()? {
                    ensure!(s.byte()? == 0, "invalid exception tag attribute");
                    o.tags.push(s.u32()?);
                    o.discarded_tags.push(false);
                }
                s.finish()?;
            }
            6 => {
                for _ in 0..s.u32()? {
                    let ty = bald_wasm_value_types::read_global(&mut s)?;
                    let start = s.pos;
                    let references = bald_wasm_const_expr::global::read(&mut s)?;
                    o.global_types.push(ty);
                    o.global_refs.push(references);
                    o.defined_globals.push(Chunk::new(&bytes[start..s.pos], start as u32));
                }
                s.finish()?;
            }
            7 => {
                for _ in 0..s.u32()? {
                    let name = s.name()?;
                    if s.byte()? != 0 {
                        // A linked module exports its memory: say what the file is.
                        ensure!(linking.is_some() || has_linking(Reader { bytes: r.bytes, pos: r.pos })?, FINAL_MODULE);
                        bail!("only function exports in objects are supported");
                    }
                    o.exports.push((name, s.u32()?));
                }
                s.finish()?;
            }
            9 => {
                for _ in 0..s.u32()? {
                    let mut element = crate::elements::Element { ty: 0x70, values: vec![] };
                    let flags = s.u32()?;
                    ensure!(flags <= 7, "invalid element segment flags");
                    let active = flags & 1 == 0;
                    let table = if active && flags & 2 != 0 { s.u32()? } else { 0 };
                    ensure!(!active || (table as usize) < o.table_types.len(), "invalid element table index");
                    if active {
                        // LLVM uses elements to describe input pointer slots;
                        // output slots are rebuilt from symbolic relocations.
                        match s.byte()? {
                            0x41 => {
                                s.i32()?;
                            }
                            0x42 => {
                                s.i64()?;
                            }
                            _ => bail!("unsupported element offset"),
                        }
                        ensure!(s.byte()? == 0x0b, "invalid element offset");
                    }
                    if flags & 3 != 0 {
                        let ty = if flags & 4 == 0 {
                            u32::from(s.byte()?)
                        } else {
                            bald_wasm_value_types::read_value(&mut s)?
                        };
                        ensure!(
                            if flags & 4 == 0 { ty == 0 } else { !matches!(ty, 0x7b..=0x7f) },
                            "invalid element type"
                        );
                        if flags & 4 != 0 {
                            element.ty = ty;
                        }
                    }
                    for _ in 0..s.u32()? {
                        let value = if flags & 4 == 0 {
                            let index = s.u32()?;
                            ensure!(
                                (index as usize) < o.imports.len() + o.functions.len(),
                                "invalid element function index"
                            );
                            // Active and declarative entries describe LLVM
                            // pointer metadata; only passive segments retain
                            // expressions. Validate every index without
                            // allocating expressions that are discarded below.
                            if flags != 1 {
                                continue;
                            }
                            crate::elements::Expression::function(index)
                        } else {
                            let expression = crate::elements::Expression::read(&mut s, flags == 1 || flags == 5)?;
                            expression.validate_indices(
                                o.type_info.len(),
                                o.imports.len() + o.functions.len(),
                                o.globals.len() + o.defined_globals.len(),
                            )?;
                            expression
                        };
                        element.values.push(value);
                    }
                    elements.push((flags == 1 || flags == 5).then_some(element));
                }
                s.finish()?;
            }
            10 => {
                let count = s.u32()? as usize;
                o.code.reserve(count.min(s.bytes.len() - s.pos));
                for index in 0..count {
                    let size = s.u32()?;
                    let start = s.pos;
                    let bytes = s.take(size as usize)?;
                    check_body(bytes).with_context(|| format!("malformed body of function {index}"))?;
                    o.code.push(Chunk::new(bytes, start as u32));
                }
                s.finish()?;
            }
            12 => {
                data_count = Some(s.u32()?);
                s.finish()?;
            }
            11 => {
                let count = s.u32()? as usize;
                // Even an empty passive segment has a flag and length.
                let capacity = count.min((s.bytes.len() - s.pos) / 2);
                o.data.reserve(capacity);
                o.data_names.reserve(capacity);
                o.data_passive.reserve(capacity);
                o.data_strings.reserve(capacity);
                for _ in 0..count {
                    let flags = s.u32()?;
                    ensure!(flags <= 2, "invalid data segment flags");
                    if flags == 2 {
                        ensure!(s.u32()? == 0, "invalid data memory index");
                    }
                    if flags != 1 {
                        let opcode = s.byte()?;
                        ensure!(opcode == if o.memory64 { 0x42 } else { 0x41 }, "unsupported data offset");
                        if o.memory64 {
                            s.i64()?;
                        } else {
                            s.i32()?;
                        }
                        ensure!(s.byte()? == 0x0b, "invalid data offset");
                    }
                    let size = s.u32()?;
                    let start = s.pos;
                    let bytes = s.take(size as usize)?;
                    o.data_names.push("");
                    o.data_passive.push(flags == 1);
                    o.data_strings.push(false);
                    o.data.push(Chunk::new(bytes, start as u32));
                }
                s.finish()?;
            }
            _ => bail!("unsupported WebAssembly section {id}"),
        }
    }
    ensure!(data_count.is_none_or(|n| n as usize == o.data.len()), "data count mismatch");
    ensure!(o.code.len() == o.functions.len(), "function/code count mismatch");
    for &ty in o.functions.iter().chain(o.imports.iter().map(|i| &i.ty)) {
        ensure!((ty as usize) < o.type_info.len(), "invalid function type index");
        o.type_info.function(ty)?;
    }
    for ty in o
        .globals
        .iter()
        .map(|g| g.ty)
        .chain(o.global_types.iter().copied())
        .chain(o.table_types.iter().map(|t| t.element))
    {
        bald_wasm_value_types::validate_value(ty, o.type_info.len())?;
    }
    for reference in o.global_refs.iter().flatten().filter(|r| r.kind == 6) {
        ensure!((reference.index as usize) < o.type_info.len(), "invalid global initializer type index");
    }
    if let Some(debug_names) = debug_names {
        o.debug_names = debug_names.finish(&o)?;
    }
    let mut s = Reader::new(linking.context(FINAL_MODULE)?);
    ensure!(s.u32()? == 2, "unsupported linking metadata version");
    let mut seen = [false; 256];
    while !s.done() {
        let id = s.byte()?;
        ensure!(!std::mem::replace(&mut seen[id as usize], true), "duplicate linking subsection {id}");
        let mut sub = Reader::new(s.blob()?);
        match id {
            5 => {
                ensure!(sub.u32()? as usize == o.data.len(), "segment metadata count mismatch");
                for (di, d) in o.data.iter_mut().enumerate() {
                    o.data_names[di] = sub.name_ref()?;
                    let alignment = sub.u32()?;
                    d.alignment_and_flags = bald_wasm_object::object::ChunkMeta::aligned(alignment, o.memory64)?;
                    let flags = sub.u32()?;
                    o.data_strings[di] = flags & 1 != 0;
                    // Like wasm-ld, imply TLS from the segment name: LLVM
                    // 13 objects and LLD partial links omit the flag.
                    let name = o.data_names[di];
                    d.tls = flags & 2 != 0 || name.starts_with(".tdata") || name.starts_with(".tbss");
                    d.retain = flags & 4 != 0;
                }
            }
            6 => {
                for _ in 0..sub.u32()? {
                    o.constructors.push((sub.u32()?, sub.u32()? as usize));
                }
            }
            7 => {
                for _ in 0..sub.u32()? {
                    let name = sub.name_ref()?;
                    ensure!(sub.u32()? == 0, "invalid COMDAT flags");
                    let mut entries = Vec::new();
                    for _ in 0..sub.u32()? {
                        let kind = sub.byte()?;
                        let index = sub.u32()?;
                        let i = index as usize;
                        let kind = match kind {
                            0 if i < o.data.len() => ComdatKind::Data,
                            1 if (o.imports.len()..o.imports.len() + o.code.len()).contains(&i) => ComdatKind::Function,
                            2 if (o.globals.len()..o.globals.len() + o.defined_globals.len()).contains(&i) => {
                                ComdatKind::Global
                            }
                            3 if (o.tag_imports.len()..o.tag_imports.len() + o.tags.len()).contains(&i) => {
                                ComdatKind::Tag
                            }
                            5 if sections.get(i) == Some(&0) => ComdatKind::Custom,
                            _ => bail!("unsupported or invalid COMDAT member kind {kind}"),
                        };
                        entries.push((kind, index));
                    }
                    o.comdats.push(Comdat { name, entries, discarded: false });
                }
            }
            8 => {
                let count = sub.u32()? as usize;
                // Every symbol needs at least kind, flags and index/name
                // length. Never reserve from an untrusted count alone.
                o.symbols.reserve(count.min((sub.bytes.len() - sub.pos) / 3));
                // Two symbols named by one import are one name twice, which
                // LLVM refuses: the output would call through either type.
                let bases = [0, o.imports.len(), o.imports.len() + o.globals.len()];
                let mut named = vec![false; bases[2] + o.tag_imports.len() + o.tables.len()];
                for _ in 0..count {
                    let kind = sub.byte()?;
                    let flags = sub.u32()?;
                    ensure!(
                        (flags & 3 != 3 || (kind == 1 && flags & 0x10 == 0)) && (flags & 0x200 == 0 || kind == 1),
                        "invalid common/absolute symbol flags"
                    );
                    ensure!(kind != 1 || flags & 0x300 != 0x300, "TLS data symbol cannot be absolute");
                    let undefined = flags & 0x10 != 0;
                    let mut offset = 0;
                    let mut size = 0;
                    let mut alignment = 0;
                    let (index, name) = match kind {
                        0 | 2 | 4 | 5 => {
                            let index = sub.u32()?;
                            let imports = match kind {
                                0 => &o.imports,
                                2 => &o.globals,
                                4 => &o.tag_imports,
                                _ => {
                                    table_symbols += 1;
                                    &o.tables
                                }
                            };
                            if undefined {
                                ensure!((index as usize) < imports.len(), "invalid imported symbol index");
                            } else {
                                ensure!(
                                    (index as usize) >= imports.len()
                                        && (index as usize)
                                            < imports.len()
                                                + match kind {
                                                    0 => o.functions.len(),
                                                    2 => o.defined_globals.len(),
                                                    4 => o.tags.len(),
                                                    _ => o.table_types.len() - o.tables.len(),
                                                },
                                    "invalid defined symbol index"
                                );
                            }
                            if undefined && (flags & 0x40 != 0 || imports[index as usize].module != "env") {
                                o.import_constraints.push(o.symbols.len());
                            }
                            let name = if !undefined || flags & 0x40 != 0 {
                                sub.name_ref()?
                            } else {
                                let name = imports[index as usize].name;
                                let slot = match kind {
                                    0 => index as usize,
                                    2 => bases[1] + index as usize,
                                    4 => bases[2] + index as usize,
                                    _ => bases[2] + o.tag_imports.len() + index as usize,
                                };
                                ensure!(!std::mem::replace(&mut named[slot], true), "duplicate symbol name {name}");
                                name
                            };
                            (index, name)
                        }
                        1 => {
                            let name = sub.name_ref()?;
                            let common = flags & 3 == 3;
                            let absolute = flags & 0x200 != 0;
                            let index = if undefined || common { 0 } else { sub.u32()? };
                            if !undefined {
                                if !common {
                                    offset = sub.address(o.memory64)?;
                                }
                                size = sub.address(o.memory64)?;
                                if common {
                                    alignment = u32::from(sub.byte()?);
                                    ensure!(alignment < if o.memory64 { 64 } else { 32 }, "invalid common alignment");
                                } else if !absolute {
                                    let d = o.data.get(index as usize).context("invalid data symbol segment")?;
                                    // Like LLVM's reader, bound only the offset:
                                    // assembly may give a symbol a larger size.
                                    ensure!(offset <= d.bytes.len() as u64, "data symbol out of bounds");
                                }
                            }
                            (index, name)
                        }
                        3 => {
                            let index = sub.u32()?;
                            ensure!((index as usize) < sections.len(), "invalid section symbol");
                            (index, "")
                        }
                        _ => bail!("unsupported symbol kind {kind}"),
                    };
                    ensure!(!(undefined && flags & 3 == 2), "undefined local symbol");
                    // Only a function or an address can be null.
                    ensure!(
                        !(undefined && flags & 3 == 1 && matches!(kind, 2 | 4 | 5)),
                        "undefined weak global, tag or table symbol"
                    );
                    o.symbols.push(Symbol { kind, flags, index, offset, size, alignment, name });
                }
            }
            _ => continue,
        }
        sub.finish()?;
    }
    // LLVM omits the function table's symbol from LTO code whose module has
    // file-scope assembly, which it parses without the module's features.
    if table_symbols != 0 && table_symbols + 1 == o.table_types.len() {
        let named = |table: usize| o.symbols.iter().any(|s| s.kind == 5 && s.index as usize == table);
        let name = bald_wasm_types::table_type::INDIRECT;
        if let Some(index) = (0..o.tables.len()).find(|&i| o.tables[i].name == name && !named(i)) {
            let flags = 0x90; // undefined, no strip: as LLVM otherwise writes
            o.symbols.push(Symbol { kind: 5, flags, index: index as u32, offset: 0, size: 0, alignment: 0, name });
            table_symbols += 1;
        }
    }
    ensure!(
        table_symbols == o.table_types.len() || (table_symbols == 0 && o.table_types.len() <= 1),
        "expected one symbol table entry for each of the {} table(s) present, but got {} symbol(s) instead",
        o.table_types.len(),
        table_symbols
    );
    if table_symbols == 0 {
        for import in &o.tables {
            ensure!(
                import.name == bald_wasm_types::table_type::INDIRECT,
                "table import {} is missing a symbol table entry.",
                import.name
            );
        }
    }
    for &ty in o.tags.iter().chain(o.tag_imports.iter().map(|i| &i.ty)) {
        ensure!((ty as usize) < o.type_info.len(), "invalid exception tag type index");
        ensure!(o.type_info.function(ty)?.results().is_empty(), "exception tag type has results");
    }
    crate::input_relocs::parse_relocations(&mut o, &sections, relocations, strip_debug)?;
    for &(_, sym) in &o.constructors {
        ensure!(o.symbols.get(sym).is_some_and(|s| s.kind == 0), "invalid constructor symbol");
    }
    // LLVM uses passive segments for addressable data in relocatable PIC
    // objects too. Keep those on the ordinary memory-layout path, while
    // literal runtime segments do not require GC feature declarations.
    let modern = o.modern_types();
    let mut addressable = vec![false; o.data.len()];
    let any_tls = o.data.iter().any(|d| d.tls);
    for s in &mut o.symbols {
        if s.kind == 1 && !s.undefined() && !s.absolute() && !s.common() {
            addressable[s.index as usize] = true;
            // LLVM leaves the TLS flag off an alias of a thread-local
            // variable. As in wasm-ld, its segment decides.
            if any_tls && o.data[s.index as usize].tls {
                s.flags |= 0x100;
            }
        }
    }
    o.runtime_data_segments =
        o.data_passive.iter().enumerate().map(|(di, &passive)| passive && (modern || !addressable[di])).collect();
    // `data.drop` or `memory.init` of an active segment cannot be relinked:
    // its index has no relocation, and wasm-ld writes a module that does not
    // validate (LLD #54363). Scan code that may hold one, to reject it.
    let data_instructions = || data_count.is_some() && o.code.iter().any(|c| may_use_data(c.bytes));
    let passive = elements.iter().any(Option::is_some);
    let mut element_symbols = hashbrown::HashMap::new();
    if passive {
        for (si, s) in o.symbols.iter().enumerate().filter(|(_, s)| matches!(s.kind, 0 | 2)) {
            element_symbols.entry((s.kind, s.index)).or_insert(si as u32);
        }
    }
    o.elements = elements
        .into_iter()
        .map(|row| row.map(|element| element.bind(&element_symbols, o.type_info.len())).transpose())
        .collect::<Result<Vec<_>>>()?;
    if modern || o.code_ref_funcs || o.runtime_data_segments.contains(&true) || passive || data_instructions() {
        crate::code_relocs::check_code_relocations(&mut o)?;
        // Ordinary LLVM element sections can also be pointer metadata,
        // regardless of their encoding. Runtime instructions disambiguate
        // those from application-owned passive element segments.
        o.runtime_element_segments = modern || o.code_element_refs.iter().any(|refs| !refs.is_empty());
        ensure!(
            data_count.is_some() || o.code_data_refs.iter().all(Vec::is_empty),
            "runtime data instructions require a data count section"
        );
        for (di, data) in o.data.iter().enumerate().filter(|(di, _)| o.runtime_data(*di)) {
            ensure!(
                data.relocs.is_empty()
                    && !data.tls
                    && !o.data_strings[di]
                    && !o.symbols.iter().any(|s| s.kind == 1
                        && !s.undefined()
                        && !s.absolute()
                        && !s.common()
                        && s.index as usize == di)
                    && !o.comdats.iter().any(|g| g.entries.contains(&(ComdatKind::Data, di as u32))),
                "runtime passive data must be literal, non-TLS, non-COMDAT segments without address symbols"
            );
        }
    }
    Ok(o)
}

// The original fc 08 / fc 09 trigger also checks unrelated relocations
// in the object. Preserve it even for a match inside an immediate. Padded
// subopcodes can occur in relocation fields, so confirm those additional
// candidates in their own body before checking the whole object.
fn may_use_data(body: &[u8]) -> bool {
    let mut padded = false;
    for at in memchr::memchr_iter(0xfc, body) {
        match &body[at + 1..] {
            [8 | 9, ..] => return true,
            tail @ [0x88 | 0x89, ..] => padded |= matches!(Reader::new(tail).u32(), Ok(8 | 9)),
            _ => {}
        }
    }
    if !padded {
        return false;
    }
    let mut data = false;
    let scanned = bald_wasm_instructions::scan(body, |operand| {
        data |= operand.kind == bald_wasm_instructions::Kind::Data;
        Ok(())
    });
    // Let the full check report any decoding error in its usual order.
    data || scanned.is_err()
}
