use crate::names::{DebugNameKind, Names};
use crate::object::{Chunk, Comdat, ComdatKind, Custom, FeaturePolicy, Object, Symbol};
use crate::symbols::Symbols;
use anyhow::{Context, Result, bail, ensure};
use bald_input_archive::display_name as member;
use bald_wasm_binary::binary::Reader;
use bald_wasm_binary::debug_names::DebugNames;
use bald_wasm_object_sections as sections;
use bald_wasm_types::types::InputTypes;
pub fn parse<'a>(name: String, bytes: &'a [u8]) -> Result<Object<'a>> {
    parse_checked(name.clone(), bytes, false).with_context(|| member(&name).into_owned())
}
pub fn parse_for_link<'a>(opts: &crate::Options, name: String, bytes: &'a [u8]) -> Result<Object<'a>> {
    parse_checked(name.clone(), bytes, opts.sections.strips_debug()).with_context(|| member(&name).into_owned())
}
const FINAL_MODULE: &str = "missing linking metadata: final modules are not object files";
#[cold]
fn has_linking(frames: &sections::Frames<'_>) -> Result<bool> {
    for (_, section) in frames.custom() {
        if Reader::new(section).name_ref()? == "linking" {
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

/// What the custom sections hold that `Object` has no place for.
struct Customs<'a> {
    linking: Option<&'a [u8]>,
    relocations: Vec<&'a [u8]>,
    debug_names: Option<Names<'a>>,
}

fn customs<'a>(frames: &sections::Frames<'a>, o: &mut Object<'a>) -> Result<Customs<'a>> {
    let mut found = Customs { linking: None, relocations: Vec::new(), debug_names: None };
    for section in 0..frames.ids.len() {
        if frames.ids[section] == 0 {
            custom(section, frames.bodies[section], &mut found, o)?;
        }
    }
    Ok(found)
}

fn custom<'a>(section: usize, bytes: &'a [u8], found: &mut Customs<'a>, o: &mut Object<'a>) -> Result<()> {
    let mut s = Reader::new(bytes);
    let name = s.name_ref()?;
    let rest = &bytes[s.pos..];
    match name {
        "linking" => {
            ensure!(found.linking.is_none(), "duplicate linking metadata");
            found.linking = Some(rest);
        }
        "target_features" => features(rest, &mut o.features, &mut o.memory64)?,
        // As in LLVM, relocations apply to an earlier section.
        x if x.starts_with("reloc.") => {
            let target = Reader::new(rest).u32()? as usize;
            ensure!(target < section, "invalid relocation section index: {target}");
            found.relocations.push(rest)
        }
        "name" => names(rest, &mut found.debug_names)?,
        "producers" => producers(rest, &mut o.producers)?,
        "dylink" | "dylink.0" => bail!("dynamic linking is not supported"),
        _ => o.custom.push(Custom { name: name.to_owned(), section, chunk: Chunk::new(rest, 0) }),
    }
    Ok(())
}

fn features(bytes: &[u8], features: &mut Vec<(FeaturePolicy, String)>, memory64: &mut bool) -> Result<()> {
    let mut s = Reader::new(bytes);
    for _ in 0..s.u32()? {
        // Current wasm-ld knows only used (+) and
        // disallowed (-) features, not LLVM 18's
        // required (=) prefix.
        let policy =
            FeaturePolicy::from_prefix(s.byte()?).ok_or_else(|| anyhow::anyhow!("unknown feature policy prefix"))?;
        // As in wasm-ld, a feature only marks what the
        // compiler may use: `+multimemory` objects
        // (`-mcpu=bleeding-edge`) still have one memory,
        // and a second one is refused where it is read.
        let feature = s.name()?;
        ensure!(
            features.iter().all(|(_, seen)| *seen != feature),
            "target features section contains repeated feature \"{feature}\""
        );
        if feature == "memory64" && policy == FeaturePolicy::Used {
            *memory64 = true;
        }
        features.push((policy, feature));
    }
    s.finish()?;
    Ok(())
}

fn names<'a>(bytes: &'a [u8], debug_names: &mut Option<Names<'a>>) -> Result<()> {
    let mut s = Reader::new(bytes);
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
                    bail!("duplicate debug name index: {what} {index} is named both \"{previous}\" and \"{name}\"");
                }
            }
            sub.finish()?;
        }
    }
    Ok(())
}

fn producers(bytes: &[u8], producers: &mut Vec<(String, String, String)>) -> Result<()> {
    let mut s = Reader::new(bytes);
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
            ensure!(count <= 1 || tools.insert(tool), "producers section contains repeated producer");
            producers.push((field.to_owned(), tool.to_owned(), s.name()?));
        }
    }
    s.finish()?;
    Ok(())
}

fn types(frames: &sections::Frames<'_>) -> Result<InputTypes> {
    let mut types = InputTypes::default();
    if let Some(body) = frames.known(1) {
        types.read(body)?;
    }
    Ok(types)
}

fn exports(frames: &sections::Frames<'_>) -> Result<Vec<(String, u32)>> {
    let Some(bytes) = frames.known(7) else { return Ok(Vec::new()) };
    let mut s = Reader::new(bytes);
    let mut found = Vec::new();
    for _ in 0..s.u32()? {
        let name = s.name()?;
        if s.byte()? != 0 {
            // A linked module exports its memory: say what the file is.
            ensure!(has_linking(frames)?, FINAL_MODULE);
            bail!("only function exports in objects are supported");
        }
        found.push((name, s.u32()?));
    }
    s.finish()?;
    Ok(found)
}

/// An element segment before its indices are symbols.
type UnboundElement = crate::elements::Element<crate::elements::Expression>;
type BoundElement = crate::elements::Element<crate::elements::BoundExpression>;

fn element_segments(frames: &sections::Frames<'_>, o: &Object<'_>) -> Result<Vec<Option<UnboundElement>>> {
    let Some(bytes) = frames.known(9) else { return Ok(Vec::new()) };
    let mut s = Reader::new(bytes);
    let mut elements = Vec::new();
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
            let ty = if flags & 4 == 0 { u32::from(s.byte()?) } else { bald_wasm_value_types::read_value(&mut s)? };
            ensure!(if flags & 4 == 0 { ty == 0 } else { !matches!(ty, 0x7b..=0x7f) }, "invalid element type");
            if flags & 4 != 0 {
                element.ty = ty;
            }
        }
        for _ in 0..s.u32()? {
            let value = if flags & 4 == 0 {
                let index = s.u32()?;
                ensure!((index as usize) < o.imports.len() + o.functions.len(), "invalid element function index");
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
    Ok(elements)
}

fn parse_checked<'a>(name: String, bytes: &'a [u8], strip_debug: bool) -> Result<Object<'a>> {
    ensure!(bytes.starts_with(b"\0asm\x01\0\0\0"), "expected a WebAssembly relocatable object");
    let frames = sections::frames(&bytes[8..])?;
    let object = parse_inner(name, bytes, &frames, strip_debug)?;
    // Later problems of the file are reported before these.
    check_order(&frames)?;
    if !object.exports.is_empty() {
        validate_exports(&object.exports, object.imports.len() + object.functions.len())?;
    }
    Ok(object)
}

fn check_order(frames: &sections::Frames<'_>) -> Result<()> {
    let mut order = bald_wasm_section_rank::Order::default();
    for (&id, &body) in frames.ids.iter().zip(&frames.bodies) {
        if id != 0 {
            ensure!(bald_wasm_section_rank::section_rank(id).is_some(), "unknown section {id}");
            ensure!(order.known(id), "section {id} is out of order");
        } else {
            let name = Reader::new(body).name_ref()?;
            ensure!(order.custom(name), "section {name} is out of order");
        }
    }
    Ok(())
}

fn named<'a>(names: Option<Names<'a>>, o: &Object<'_>) -> Result<DebugNames<'a>> {
    names.map_or_else(|| Ok(DebugNames::default()), |names| names.finish(o))
}

fn check_types(o: &Object<'_>) -> Result<()> {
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
    Ok(())
}

/// What `linking` says about an object, but for the names of its segments.
struct Linking<'a> {
    constructors: Vec<(u32, usize)>,
    comdats: Vec<Comdat<'a>>,
    symbols: Symbols<'a>,
}

/// The linking section, from its version on. `ids` are those of the file's
/// sections.
fn linking_section<'a>(bytes: &'a [u8], ids: &[u8], o: &mut Object<'a>) -> Result<Linking<'a>> {
    let mut s = Reader::new(bytes);
    ensure!(s.u32()? == 2, "unsupported linking metadata version");
    let parts = sections::subsections(&bytes[s.pos..])?;
    let constructors = parts.section(6, sections::constructors)?.unwrap_or_default();
    let members = sections::Members {
        data: o.data.len(),
        functions: sections::Defined { imports: o.imports.len(), count: o.code.len() },
        globals: sections::Defined { imports: o.globals.len(), count: o.defined_globals.len() },
        tags: sections::Defined { imports: o.tag_imports.len(), count: o.tags.len() },
        sections: ids,
    };
    let comdats = parts.section(7, |s| sections::comdats(s, &members))?.unwrap_or_default();
    let symbols = parts.section(8, |s| crate::symbols::read(s, o, ids.len()))?.unwrap_or_default();
    if let Some(body) = parts.known(5) {
        let mut s = Reader::new(body);
        (o.data_names, o.data_strings) = sections::segment_info(&mut s, &mut o.data, o.memory64)?;
        s.finish()?;
    }
    Ok(Linking { constructors, comdats, symbols })
}

/// Each table has a symbol, if any has.
fn check_tables(o: &mut Object<'_>, mut table_symbols: usize) -> Result<()> {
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
        table_symbols != 0 || o.table_types.len() == o.tables.len(),
        "unexpected table definition(s) without corresponding symbol-table entries."
    );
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
    Ok(())
}

fn parse_inner<'a>(
    name: String,
    bytes: &'a [u8],
    frames: &sections::Frames<'a>,
    strip_debug: bool,
) -> Result<Object<'a>> {
    let module = sections::module(frames)?;
    let mut o = Object {
        name,
        file: bytes,
        memory64: module.memory64,
        imports: module.imports.functions,
        globals: module.imports.globals,
        tag_imports: module.imports.tags,
        tables: module.imports.tables,
        table_types: module.imports.table_types,
        functions: module.functions,
        discarded_tags: vec![false; module.tags.len()],
        tags: module.tags,
        global_types: module.globals.types,
        global_refs: module.globals.references,
        defined_globals: module.globals.chunks,
        code: module.code,
        data: module.data.chunks,
        data_names: module.data.names,
        data_strings: module.data.strings,
        data_passive: module.data.passive,
        ..Default::default()
    };
    o.type_info = types(frames)?;
    o.table_types.extend(module.tables);
    o.exports = exports(frames)?;
    let elements = element_segments(frames, &o)?;
    let has_count = frames.known(12).is_some();
    let Customs { linking, relocations, debug_names } = customs(frames, &mut o)?;
    check_types(&o)?;
    o.debug_names = named(debug_names, &o)?;
    link(linking.context(FINAL_MODULE)?, &frames.ids, &mut o)?;
    check_tags(&o)?;
    crate::input_relocs::parse_relocations(&mut o, &frames.ids, relocations, strip_debug)?;
    check_constructors(&o)?;
    // LLVM uses passive segments for addressable data in relocatable PIC
    // objects too. Keep those on the ordinary memory-layout path, while
    // literal runtime segments do not require GC feature declarations.
    let modern = o.modern_types();
    let addressable = addressable(&mut o.symbols, &o.data);
    o.runtime_data_segments = runtime_data(&o.data_passive, modern, &addressable);
    let passive = elements.iter().any(|e| e.is_some());
    o.elements = bind_elements(elements, passive, &o)?;
    let scan = modern || passive || runs_segments(&o, has_count);
    if scan {
        (o.code_data_refs, o.code_element_refs) = crate::code_relocs::code_references(&o)?;
        // Ordinary LLVM element sections can also be pointer metadata,
        // regardless of their encoding. Runtime instructions disambiguate
        // those from application-owned passive element segments.
        o.runtime_element_segments = modern || o.code_element_refs.iter().any(|refs| !refs.is_empty());
        check_runtime_data(&o, has_count)?;
    }
    Ok(o)
}

/// The symbols of the linking section, and all else that it says.
fn link<'a>(bytes: &'a [u8], ids: &[u8], o: &mut Object<'a>) -> Result<()> {
    let read = linking_section(bytes, ids, o)?;
    o.constructors = read.constructors;
    o.comdats = read.comdats;
    o.symbols = read.symbols.rows;
    o.import_constraints = read.symbols.import_constraints;
    check_tables(o, read.symbols.tables)
}

fn check_tags(o: &Object<'_>) -> Result<()> {
    for &ty in o.tags.iter().chain(o.tag_imports.iter().map(|i| &i.ty)) {
        ensure!((ty as usize) < o.type_info.len(), "invalid exception tag type index");
        ensure!(o.type_info.function(ty)?.results().is_empty(), "exception tag type has results");
    }
    Ok(())
}

fn check_constructors(o: &Object<'_>) -> Result<()> {
    for &(_, sym) in &o.constructors {
        ensure!(o.symbols.get(sym).is_some_and(|s| s.kind == 0), "invalid constructor symbol");
    }
    Ok(())
}

/// Which segments have variables. LLVM leaves the TLS flag off an alias of a
/// thread-local variable. As in wasm-ld, its segment decides.
fn addressable(symbols: &mut [Symbol<'_>], data: &[Chunk<'_>]) -> Vec<bool> {
    let mut addressable = vec![false; data.len()];
    if data.is_empty() {
        return addressable;
    }
    let any_tls = data.iter().any(|d| d.tls);
    for s in symbols {
        if s.kind == 1 && !s.undefined() && !s.absolute() && !s.common() {
            addressable[s.index as usize] = true;
            if any_tls && data[s.index as usize].tls {
                s.flags |= 0x100;
            }
        }
    }
    addressable
}

fn runtime_data(passive: &[bool], modern: bool, addressable: &[bool]) -> Vec<bool> {
    passive.iter().enumerate().map(|(di, &passive)| passive && (modern || !addressable[di])).collect()
}

fn bind_elements(
    elements: Vec<Option<UnboundElement>>,
    passive: bool,
    o: &Object<'_>,
) -> Result<Vec<Option<BoundElement>>> {
    if elements.is_empty() {
        return Ok(Vec::new());
    }
    let mut symbols = hashbrown::HashMap::new();
    if passive {
        for (si, s) in o.symbols.iter().enumerate().filter(|(_, s)| matches!(s.kind, 0 | 2)) {
            symbols.entry((s.kind, s.index)).or_insert(si as u32);
        }
    }
    elements.into_iter().map(|row| row.map(|element| element.bind(&symbols, o.type_info.len())).transpose()).collect()
}

/// Whether code may use segments by number.
fn runs_segments(o: &Object<'_>, has_count: bool) -> bool {
    // `data.drop` or `memory.init` of an active segment cannot be relinked:
    // its index has no relocation, and wasm-ld writes a module that does not
    // validate (LLD #54363). Scan code that may hold one, to reject it.
    o.code_ref_funcs
        || o.runtime_data_segments.contains(&true)
        || has_count && o.code.iter().any(|c| may_use_data(c.bytes))
}

fn check_runtime_data(o: &Object<'_>, has_count: bool) -> Result<()> {
    ensure!(
        has_count || o.code_data_refs.iter().all(Vec::is_empty),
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
    Ok(())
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
