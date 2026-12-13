//! Treat the name table as a proposed bijection. The caller still checks
//! every signature, export, body and edge against the input graph.
use crate::{Module, Runtime, parse_error, valid};
use std::collections::{BTreeMap, BTreeSet};
use wasmparser::{ExternalKind, KnownCustom, Name, Operator, Parser, Payload, ValType};

pub struct Image<'a> {
    pub module: Module<'a>,
    pub functions: BTreeMap<&'a str, usize>,
}

pub fn read<'a>(
    bytes: &'a [u8],
    export: &str,
    gc: bool,
    runtime: Runtime,
    memory64: bool,
    array: Option<&[u8]>,
) -> Result<Image<'a>, String> {
    valid(bytes)?;
    let mut module = Module::default();
    let mut functions = BTreeMap::new();
    let mut indices = BTreeSet::new();
    let mut memory = None;
    let mut stack = None;
    let mut globals = false;
    let mut named = false;
    let mut data = None;
    let mut names = false;
    let mut entry = None;
    let mut exported_memory = false;
    let mut custom = BTreeSet::new();
    for payload in Parser::new(0).parse_all(bytes) {
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "reject every section outside this profile, including future parser extensions"
        )]
        match payload.map_err(parse_error)? {
            Payload::Version { .. } | Payload::End(_) | Payload::CodeSectionStart { .. } => {}
            Payload::TypeSection(types) => module.types(types)?,
            Payload::FunctionSection(rows) => {
                for idx in rows {
                    module.funcs.push(idx.map_err(parse_error)?);
                }
            }
            Payload::CodeSectionEntry(body) => module.code.push(body),
            Payload::ExportSection(rows) => {
                for row in rows {
                    let e = row.map_err(parse_error)?;
                    match e.kind {
                        ExternalKind::Func if e.name == export => entry = Some(e.index as usize),
                        ExternalKind::Memory if e.name == "memory" && e.index == 0 => exported_memory = true,
                        ExternalKind::Func
                        | ExternalKind::Table
                        | ExternalKind::Memory
                        | ExternalKind::Global
                        | ExternalKind::Tag
                        | ExternalKind::FuncExact => return Err(format!("unexpected export {:?}", e.name)),
                    }
                }
            }
            Payload::MemorySection(rows) => {
                for row in rows {
                    let ty = row.map_err(parse_error)?;
                    if ty.memory64 != memory64
                        || ty.shared
                        || ty.maximum.is_some()
                        || ty.page_size_log2.is_some()
                        || memory.replace(ty.initial).is_some()
                    {
                        return Err("wrong memory limits".into());
                    }
                }
            }
            Payload::GlobalSection(rows) => {
                for row in rows {
                    let global = row.map_err(parse_error)?;
                    let mut ops = global.init_expr.get_operators_reader();
                    let ty = if memory64 { ValType::I64 } else { ValType::I32 };
                    let value = match (memory64, ops.read().map_err(parse_error)?) {
                        (false, Operator::I32Const { value }) => i64::from(value),
                        (true, Operator::I64Const { value }) => value,
                        _ => return Err("wrong stack-pointer initializer".into()),
                    };
                    if !matches!(ops.read().map_err(parse_error)?, Operator::End)
                        || !ops.eof()
                        || global.ty.content_type != ty
                        || !global.ty.mutable
                        || global.ty.shared
                        || stack.replace(value).is_some()
                    {
                        return Err("unexpected global".into());
                    }
                }
            }
            Payload::CustomSection(c) if c.name() == "bald.room" && runtime == Runtime::BaldIncremental => {}
            Payload::DataSection(d) if d.count() == 0 && runtime == Runtime::BaldIncremental => {}
            Payload::DataSection(d) if array.is_some() => {
                data = Some(crate::data::contents(d, crate::data::base(runtime))?);
            }
            Payload::CustomSection(c) => {
                if !custom.insert(c.name()) {
                    return Err("duplicate custom section".into());
                }
                match c.name() {
                    "name" => {
                        let KnownCustom::Name(parts) = c.as_known() else {
                            return Err("malformed name section".into());
                        };
                        for part in parts {
                            match part.map_err(parse_error)? {
                                Name::Module { .. } => {}
                                Name::Function(rows) if !names => {
                                    names = true;
                                    for row in rows {
                                        let e = row.map_err(parse_error)?;
                                        if !indices.insert(e.index)
                                            || functions.insert(e.name, e.index as usize).is_some()
                                        {
                                            return Err("duplicate function name or index".into());
                                        }
                                    }
                                }
                                Name::Global(rows) if !globals => {
                                    globals = true;
                                    if rows.count() != 1 {
                                        return Err("wrong global names".into());
                                    }
                                    for row in rows {
                                        let e = row.map_err(parse_error)?;
                                        if e.index != 0 || e.name != "__stack_pointer" {
                                            return Err("wrong stack name".into());
                                        }
                                    }
                                }
                                Name::Data(rows) if !named => {
                                    named = true;
                                    let row = crate::data::one(rows)?;
                                    if row.index != 0 || row.name != ".rodata" {
                                        return Err("wrong array name".into());
                                    }
                                }
                                Name::Function(_)
                                | Name::Local(_)
                                | Name::Label(_)
                                | Name::Type(_)
                                | Name::Table(_)
                                | Name::Memory(_)
                                | Name::Global(_)
                                | Name::Element(_)
                                | Name::Data(_)
                                | Name::Field(_)
                                | Name::Tag(_)
                                | Name::Unknown { .. } => return Err("unexpected name subsection".into()),
                            }
                        }
                    }
                    "producers" | "target_features" => {}
                    _ => return Err(format!("unexpected custom section {:?}", c.name())),
                }
            }
            _ => return Err("unexpected output section".into()),
        }
    }
    if named != array.is_some() || data != array {
        return Err("wrong initialized array".into());
    }
    let more = u64::from(array.is_some());
    let aligned = array.map_or(0, |v| v.len().next_multiple_of(16)) as i64;
    let (pages, pointer) = match runtime {
        Runtime::BaldIncremental => (2 + more, (!gc).then_some(65536)),
        Runtime::Bald => (1 + more, (!gc).then_some(65536)),
        Runtime::Lld => (2, Some(66560 + aligned)),
    };
    if memory != Some(pages) || !exported_memory || stack != pointer || globals != pointer.is_some() {
        return Err("wrong linear memory or stack".into());
    }
    if functions.len() != module.code.len() || !indices.iter().copied().eq(0..module.code.len() as u32) {
        return Err("missing or out-of-range function name".into());
    }
    if entry.is_none() || entry != functions.get(export).copied() {
        return Err("wrong entry export".into());
    }
    let used = module.funcs.iter().copied().collect::<BTreeSet<_>>();
    if used.len() != module.types.len() || module.types.iter().collect::<BTreeSet<_>>().len() != used.len() {
        return Err("unused or repeated output type".into());
    }
    if !gc {
        let &idx = functions.get("__wasm_call_ctors").ok_or("missing empty constructor")?;
        let sig = module.signature(idx)?;
        if !sig.params().is_empty() || !sig.results().is_empty() || module.code[idx].as_bytes() != [0, 0x0b] {
            return Err("wrong empty constructor".into());
        }
    }
    Ok(Image { module, functions })
}
