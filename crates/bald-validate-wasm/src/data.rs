//! One live wasm32 byte array, defined by a separate read-only object.
//! Establish placement from the ABI before inspecting the final address.
use crate::{
    Error, Runtime,
    object::{Object, Target},
    parse_error,
};
use std::collections::BTreeSet;
use wasmparser::{
    BinaryReaderError, DataKind, DataSectionReader, Operator, SegmentMap, SymbolFlags, SymbolInfo, SymbolInfoMap,
};

pub fn base(runtime: Runtime) -> i32 {
    if runtime == Runtime::Lld { 1024 } else { 65536 }
}

pub fn one<T>(reader: impl IntoIterator<Item = Result<T, BinaryReaderError>>) -> Result<T, String> {
    let mut rows = reader.into_iter();
    let row = rows.next().ok_or("missing array record")?.map_err(parse_error)?;
    if rows.next().is_some() {
        return Err("extra array record".into());
    }
    Ok(row)
}

pub fn contents(reader: DataSectionReader<'_>, base: i32) -> Result<&[u8], String> {
    let d = one(reader)?;
    let DataKind::Active { memory_index: 0, offset_expr } = d.kind else { return Err("inactive array".into()) };
    let mut ops = offset_expr.get_operators_reader();
    if !matches!(ops.read().map_err(parse_error)?, Operator::I32Const { value } if value == base)
        || !matches!(ops.read().map_err(parse_error)?, Operator::End)
        || !ops.eof()
    {
        return Err("wrong array base".into());
    }
    Ok(d.data)
}

pub fn definition<'a>(
    symbols: SymbolInfoMap<'a>,
    segments: SegmentMap<'a>,
    reader: DataSectionReader<'a>,
) -> Result<(&'a str, &'a [u8]), String> {
    let bytes = contents(reader, 0)?;
    let segment = one(segments)?;
    let SymbolInfo::Data { flags, name, symbol: Some(d) } = one(symbols)? else {
        return Err("expected array symbol".into());
    };
    // This bound keeps both supported stack layouts within two pages
    // before incremental headroom. Both bases are 1024-byte aligned.
    if !(1..=32768).contains(&bytes.len())
        || name.is_empty()
        || name == "__wasm_call_ctors"
        || !(flags.is_empty() || flags == SymbolFlags::VISIBILITY_HIDDEN)
        || d.index != 0
        || d.offset != 0
        || d.size as usize != bytes.len()
        || segment.name.strip_prefix(".rodata.") != Some(name)
        || segment.alignment > 10
        || !segment.flags.is_empty()
    {
        return Err("unsupported read-only array".into());
    }
    Ok((name, bytes))
}

pub fn resolve<'a>(files: &[Object<'a>], live: &BTreeSet<&str>) -> Result<Option<&'a [u8]>, Error> {
    let mut definition = None;
    let mut reference = None;
    for file in files {
        if let Some(array) = file.array
            && definition.replace(array).is_some()
        {
            return Err(Error::Unsupported("multiple arrays".into()));
        }
        for (i, fields) in file.fields.iter().enumerate() {
            for field in fields.values() {
                if let Target::Address(name) = field
                    && (!live.contains(file.names[file.imports + i]) || reference.replace(*name).is_some())
                {
                    return Err(Error::Unsupported("dead or repeated array reference".into()));
                }
            }
        }
    }
    match (definition, reference) {
        (None, None) => Ok(None),
        (Some((name, bytes)), Some(target)) if name == target && !files.iter().any(|f| f.names.contains(&name)) => {
            Ok(Some(bytes))
        }
        _ => Err(Error::Unsupported("unresolved or conflicting array".into())),
    }
}
