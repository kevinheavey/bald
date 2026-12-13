//! Input-only inventory. Match every direct call with exactly one
//! relocation at its immediate, including calls inside dead functions.
use crate::{Module, parse_error, valid};
use std::collections::{BTreeMap, BTreeSet};
use wasmparser::{
    BlockType, KnownCustom, Linking, Operator, Parser, Payload, RelocationType, SymbolFlags, SymbolInfo, TypeRef,
    ValType,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Target<'a> {
    Call(&'a str),
    Address(&'a str),
}

pub struct Object<'a> {
    pub array: Option<(&'a str, &'a [u8])>,
    pub module: Module<'a>,
    pub names: Vec<&'a str>,
    pub fields: Vec<BTreeMap<usize, Target<'a>>>,
    pub imports: usize,
}

fn ordinary(op: &Operator<'_>) -> bool {
    use wasmparser::Operator as Op;
    matches!(
        op,
        Op::Nop
            | Op::Unreachable
            | Op::End
            | Op::Return
            | Op::LocalGet { .. }
            | Op::LocalSet { .. }
            | Op::LocalTee { .. }
            | Op::Drop
            | Op::Select
            | Op::I32Const { .. }
            // Both modules have one accepted memory at index 0.
            // No memory-address relocations are accepted.
            | Op::I32Load8U { .. }
            | Op::I64Load8U { .. }
            | Op::I32Add
            | Op::I32Sub
            | Op::I32Mul
            | Op::I32DivS
            | Op::I32DivU
            | Op::I32RemS
            | Op::I32RemU
            | Op::I32And
            | Op::I32Or
            | Op::I32Xor
            | Op::I32Shl
            | Op::I32ShrS
            | Op::I32ShrU
            | Op::I32Rotl
            | Op::I32Rotr
            | Op::I32Clz
            | Op::I32Ctz
            | Op::I32Popcnt
            | Op::I32Eqz
            | Op::I32Eq
            | Op::I32Ne
            | Op::I32LtS
            | Op::I32LtU
            | Op::I32GtS
            | Op::I32GtU
            | Op::I32LeS
            | Op::I32LeU
            | Op::I32GeS
            | Op::I32GeU
            | Op::I64Const { .. }
            | Op::I32WrapI64
            | Op::I64ExtendI32S
            | Op::I64ExtendI32U
            | Op::I64Add
            | Op::I64Sub
            | Op::I64Mul
            | Op::I64DivS
            | Op::I64DivU
            | Op::I64RemS
            | Op::I64RemU
            | Op::I64And
            | Op::I64Or
            | Op::I64Xor
            | Op::I64Shl
            | Op::I64ShrS
            | Op::I64ShrU
            | Op::I64Rotl
            | Op::I64Rotr
            | Op::I64Clz
            | Op::I64Ctz
            | Op::I64Popcnt
            | Op::I64Eqz
            | Op::I64Eq
            | Op::I64Ne
            | Op::I64LtS
            | Op::I64LtU
            | Op::I64GtS
            | Op::I64GtU
            | Op::I64LeS
            | Op::I64LeU
            | Op::I64GeS
            | Op::I64GeU
            | Op::Br { .. }
            | Op::BrIf { .. }
            | Op::Else
            | Op::BrTable { .. }
            | Op::Block { blockty: BlockType::Empty | BlockType::Type(ValType::I32 | ValType::I64) }
            | Op::Loop { blockty: BlockType::Empty | BlockType::Type(ValType::I32 | ValType::I64) }
            | Op::If { blockty: BlockType::Empty | BlockType::Type(ValType::I32 | ValType::I64) }
    )
}

pub fn read(bytes: &[u8], memory64: bool) -> Result<Object<'_>, String> {
    valid(bytes)?;
    let mut module = Module::default();
    let mut imports = Vec::new();
    let mut memory = None;
    let mut data = None;
    let mut segments = None;
    let mut count = false;
    let mut symbols = None;
    let mut relocs = None;
    let mut code = None;
    let mut ordinal = 0u32;
    for payload in Parser::new(0).parse_all(bytes) {
        let section = payload.map_err(parse_error)?;
        let index = ordinal;
        if section.as_section().is_some() {
            ordinal = ordinal.checked_add(1).ok_or("too many sections")?;
        }
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "reject every section outside this profile, including future parser extensions"
        )]
        match section {
            Payload::Version { .. } | Payload::End(_) => {}
            Payload::TypeSection(types) => module.types(types)?,
            Payload::ImportSection(list) => {
                for entry in list.into_imports() {
                    let item = entry.map_err(parse_error)?;
                    if item.module != "env" {
                        return Err("non-env import".into());
                    }
                    match item.ty {
                        TypeRef::Func(idx) => {
                            module.funcs.push(idx);
                            imports.push(item.name);
                        }
                        TypeRef::Memory(ty)
                            if memory.is_none()
                                && item.name == "__linear_memory"
                                && ty.memory64 == memory64
                                && !ty.shared
                                && ty.initial <= 1
                                && ty.maximum.is_none()
                                && ty.page_size_log2.is_none() =>
                        {
                            memory = Some(ty.initial)
                        }
                        TypeRef::Global(_)
                        | TypeRef::Tag(_)
                        | TypeRef::Table(_)
                        | TypeRef::Memory(_)
                        | TypeRef::FuncExact(_) => return Err("unsupported import".into()),
                    }
                }
            }
            Payload::FunctionSection(list) => {
                for idx in list {
                    module.funcs.push(idx.map_err(parse_error)?);
                }
            }
            Payload::DataCountSection { count: 1, .. } if !memory64 => count = true,
            Payload::DataSection(d) if !memory64 => data = Some(d),
            Payload::CodeSectionStart { range, .. } => code = Some((index, range.start)),
            Payload::CodeSectionEntry(body) => module.code.push(body),
            Payload::CustomSection(c) => match c.name() {
                "linking" if symbols.is_none() => {
                    let KnownCustom::Linking(link) = c.as_known() else {
                        return Err("invalid linking section".into());
                    };
                    let mut parts = link.subsections();
                    let Some(Ok(Linking::SymbolTable(rows))) = parts.next() else {
                        return Err("expected linking symbol table".into());
                    };
                    if let Some(part) = parts.next() {
                        let Linking::SegmentInfo(info) = part.map_err(parse_error)? else {
                            return Err("additional linking metadata".into());
                        };
                        segments = Some(info);
                    }
                    if link.version() != 2 || parts.next().is_some() {
                        return Err("additional linking metadata".into());
                    }
                    symbols = Some(rows);
                }
                "reloc.CODE" if relocs.is_none() => {
                    let KnownCustom::Reloc(rows) = c.as_known() else {
                        return Err("invalid relocation section".into());
                    };
                    relocs = Some(rows);
                }
                "producers" | "target_features" => {}
                name => return Err(format!("object custom section {name:?}")),
            },
            _ => return Err("unsupported object section".into()),
        }
    }
    let symbols = symbols.ok_or("missing linking section")?;
    if let Some(reader) = data {
        if !count
            || memory != Some(1)
            || code.is_some()
            || !module.funcs.is_empty()
            || !module.types.is_empty()
            || relocs.is_some()
        {
            return Err("expected separate array object".into());
        }
        let array = crate::data::definition(symbols, segments.ok_or("missing segment info")?, reader)?;
        return Ok(Object { array: Some(array), module, names: Vec::new(), fields: Vec::new(), imports: 0 });
    }
    if count || segments.is_some() || memory == Some(1) {
        return Err("unexpected array metadata".into());
    }
    if memory64 && memory.is_none() {
        return Err("missing memory64 import".into());
    }
    let mut ids = Vec::new();
    let mut names = vec![None; module.funcs.len()];
    let mut unique = BTreeSet::new();
    let mut pending_array = false;
    for row in symbols {
        let row = row.map_err(parse_error)?;
        if let SymbolInfo::Data { flags, name, symbol: None } = row
            && flags == SymbolFlags::UNDEFINED
            && !pending_array
            && !memory64
            && memory.is_some()
        {
            ids.push(Target::Address(name));
            pending_array = true;
            continue;
        }
        let SymbolInfo::Func { flags, index, name } = row else {
            return Err("non-function symbol".into());
        };
        let id = index as usize;
        let name = match (imports.get(id), name) {
            (Some(&name), None) if flags == SymbolFlags::UNDEFINED => name,
            (None, Some(name)) if flags.is_empty() || flags == SymbolFlags::VISIBILITY_HIDDEN => name,
            _ => return Err("unsupported function binding".into()),
        };
        if name.is_empty()
            || name == "__wasm_call_ctors"
            || !unique.insert(name)
            || names.get_mut(id).ok_or("bad symbol index")?.replace(name).is_some()
        {
            return Err("duplicate or reserved symbol".into());
        }
        ids.push(Target::Call(name));
    }
    let names = names.into_iter().collect::<Option<Vec<_>>>().ok_or("unnamed input function")?;
    let (ordinal, start) = code.ok_or("missing object code")?;
    let mut targets = BTreeMap::new();
    if let Some(relocs) = relocs {
        if relocs.section_index() != ordinal {
            return Err("wrong relocation section index".into());
        }
        for row in relocs.entries() {
            let r = row.map_err(parse_error)?;
            let target = *ids.get(r.index as usize).ok_or("relocation outside symbol table")?;
            if !matches!(
                (r.ty, target),
                (RelocationType::FunctionIndexLeb, Target::Call(_))
                    | (RelocationType::MemoryAddrSleb, Target::Address(_))
            ) || r.addend != 0
                || targets.insert(start + u64::from(r.offset), target).is_some()
            {
                return Err("unsupported or duplicate relocation".into());
            }
        }
    }
    let mut bodies = Vec::new();
    for body in &module.code {
        for local in body.get_locals_reader().map_err(parse_error)? {
            if !matches!(local.map_err(parse_error)?.1, ValType::I32 | ValType::I64) {
                return Err("non-integer local".into());
            }
        }
        let mut fields = BTreeMap::new();
        let mut ops = body.get_operators_reader().map_err(parse_error)?;
        while !ops.eof() {
            let at = ops.original_position();
            let op = ops.read().map_err(parse_error)?;
            if let Operator::Call { function_index } = op {
                let target = Target::Call(names[function_index as usize]);
                if ops.original_position() != at + 6 || targets.remove(&(at + 1)) != Some(target) {
                    return Err("missing or inconsistent call relocation".into());
                }
                fields.insert((at + 1 - body.range().start) as usize, target);
            } else if let Some(target) = targets.remove(&(at + 1)) {
                if !matches!(op, Operator::I32Const { value: 0 })
                    || ops.original_position() != at + 6
                    || !matches!(target, Target::Address(_))
                {
                    return Err("inconsistent address relocation".into());
                }
                pending_array = false;
                fields.insert((at + 1 - body.range().start) as usize, target);
            } else if !ordinary(&op) {
                return Err("unsupported object instruction".into());
            }
        }
        bodies.push(fields);
    }
    if !targets.is_empty() || pending_array {
        return Err("unmatched relocation or array reference".into());
    }
    Ok(Object { array: None, module, names, fields: bodies, imports: imports.len() })
}
